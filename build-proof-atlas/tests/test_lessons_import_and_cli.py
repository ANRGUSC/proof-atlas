"""Tests for v0.12.0 lessons: import/inventory (#1-#6), prose lint (#19), handoff (#12), and release-check (#15)."""
import hashlib
import io
import json
import os
from pathlib import Path
import stat
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
import atlas
import import_arxiv


def _write(root: Path, rel: str, data) -> dict:
    path = root / rel
    path.parent.mkdir(parents=True, exist_ok=True)
    raw = data.encode("utf-8") if isinstance(data, str) else data
    path.write_bytes(raw)
    return {"path": rel, "sha256": hashlib.sha256(raw).hexdigest()}


class LessonsImportInventoryAndCliTests(unittest.TestCase):
    def test_parse_newtheorems_nested_braces_and_wrappers(self):
        tex = r"""
\newtheorem{thm}{\textbf{Theorem}}
\newtheorem{coro}[thm]{\textnormal{\emph{Corollary}}}
\newtheorem*{prop}{\textrm{Proposition}}
\newtheorem{lem}{{\bfseries Lemma}}[section]
\newtheorem{rem}{\textbf{Remark}}
"""
        parsed = import_arxiv.parse_newtheorems(tex)
        by_env = {env: (printed, canon) for env, printed, canon in parsed}
        self.assertEqual(by_env["thm"], ("Theorem", "theorem"))
        self.assertEqual(by_env["coro"], ("Corollary", "corollary"))
        self.assertEqual(by_env["prop"], ("Proposition", "proposition"))
        self.assertEqual(by_env["lem"], ("Lemma", "lemma"))
        self.assertNotIn("rem", by_env)

    def test_headline_kinds_aliases_and_environment_kinds(self):
        for env in ("theorem", "thm", "corollary", "cor", "coro", "proposition", "prop", "main"):
            self.assertEqual(atlas.claim_tier({"id": "c1", "kind": env}), "headline")
        self.assertEqual(atlas.claim_tier({"id": "c2", "kind": "lemma"}), "supporting")
        # Explicit environment_kinds overrides custom env name.
        self.assertEqual(
            atlas.claim_tier({"id": "c3", "kind": "mybig"}, env_kinds={"mybig": "theorem"}),
            "headline",
        )
        self.assertEqual(
            atlas.claim_tier({"id": "c4", "kind": "myconj"}, env_kinds={"myconj": "conjecture"}),
            "conjecture",
        )

    def test_atlas_init_in_existing_repo_and_atomic_umask(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            tex_body = (
                "\\documentclass{IEEEtran}\n"
                "\\newtheorem{thm}{\\textbf{Theorem}}\n"
                "\\begin{document}\n"
                "\\begin{thm}[Main Bound]\\label{thm:main}\n"
                "Delay is bounded.\n"
                "\\end{thm}\n"
                "Brief commentary paragraph explaining the constants.\n"
                "\\begin{proof} (Theorem \\ref{thm:main})\n"
                "Follows immediately.\n"
                "\\end{proof}\n"
                "\\end{document}\n"
            )
            _write(root, "paper/main.tex", tex_body)
            _write(root, "paper/paper.pdf", b"%PDF-1.4\n%%EOF\n")
            _write(root, "references/companion.tex", "Line 1\nCompanion proof line 2\nCompanion proof line 3\n")

            with patch.object(import_arxiv, "pdf_pages", return_value=[]):
                res = atlas.init_project(
                    root,
                    tex_paths=["paper/main.tex"],
                    pdf_path="paper/paper.pdf",
                    title="LIFO Delay Study",
                    edition="arXiv:1008.4895v2",
                    publication="https://arxiv.org/abs/1008.4895v2",
                    authors=["Alice Smith", "Bob Jones"],
                    citation_details="2010",
                )
            self.assertEqual(res["claims"], 1)
            self.assertEqual(res["environment_kinds"].get("thm"), "theorem")
            proj = json.loads((root / "project.json").read_text(encoding="utf-8"))
            self.assertEqual(proj["tex"][0]["path"], "paper/main.tex")
            self.assertEqual(proj["pdf"]["path"], "paper/paper.pdf")
            self.assertEqual(proj["environment_kinds"]["thm"], "theorem")

            # #4: Inventory captured proof across brief commentary paragraph referencing \ref{thm:main}.
            inv = json.loads((root / "dist/inventory.json").read_text(encoding="utf-8"))
            self.assertTrue(inv[0]["adjacent_proof"])
            self.assertIn("\\begin{proof}", inv[0]["excerpt"])

            # #6: atomic() respects umask rather than leaving 0600.
            mode = stat.S_IMODE((root / "dist/progress.html").stat().st_mode)
            self.assertEqual(mode, atlas._default_file_mode())
            self.assertNotEqual(mode, 0o600)

            # Refuses to overwrite existing project.json without --force.
            with self.assertRaisesRegex(ValueError, "project.json already exists"):
                atlas.init_project(
                    root, tex_paths=["paper/main.tex"], pdf_path="paper/paper.pdf", title="Again"
                )

            # #4: Detached proof via reader.json proof_source appears in build payload and review-inputs.
            reader = json.loads((root / "reader.json").read_text(encoding="utf-8"))
            reader["claims"]["thm:main"] = {
                "reference": "Theorem 1",
                "summary": "Queue delay is bounded by delta_max and V^{log V}.",
                "proof_source": {"path": "references/companion.tex", "lines": [2, 3]},
            }
            (root / "reader.json").write_text(json.dumps(reader, indent=2), encoding="utf-8")

            out_buf = io.StringIO()
            with patch.object(sys, "stdout", out_buf):
                atlas.build(root)
            printed = out_buf.getvalue()
            # #19: Warns about missing sketch and raw ASCII math in summary.
            self.assertIn("no 'sketch'", printed)
            self.assertIn("raw ASCII math" if "raw ASCII math" in printed else "unescaped ASCII math", printed)
            self.assertIn("delta_max", printed)

            rw = atlas.review_work(root)
            kinds = {w["kind"] for w in rw.get("reader_warnings", [])}
            self.assertEqual(kinds, {"missing_sketch", "raw_ascii_math"})

            # Check detached proof embedded in explorer payload.
            explorer_html = (root / "dist/proofs/index.html").read_text(encoding="utf-8")
            self.assertIn("Companion proof line 2", explorer_html)
            self.assertIn("references/companion.tex L2–3", explorer_html)

            # #12: handoff generates HANDOFF.md and copy-paste resume prompt.
            h_res = atlas.generate_handoff(root, write=True)
            self.assertTrue((root / "HANDOFF.md").is_file())
            self.assertIn("DO NOT edit `Statements/`", h_res["resume_prompt"])
            self.assertIn("Theorem 1", h_res["markdown"])

            # #15: release-check flags missing front-door files, then passes once added.
            rc_fail = atlas.release_check(root)
            self.assertFalse(rc_fail["ready"])
            self.assertIn("readme_exists", rc_fail["missing_required"])
            self.assertIn("license_file", rc_fail["missing_required"])
            self.assertIn("citation_cff", rc_fail["missing_required"])

            _write(root, "README.md", (
                "# LIFO Delay\n\n"
                "Reproduce with `lake build`.\n"
                "AI-assisted formalization disclosure: built with LLM assistance.\n"
            ))
            _write(root, "LICENSE", "MIT License\n")
            _write(root, "CITATION.cff", "cff-version: 1.2.0\ntitle: LIFO Delay\n")
            rc_ok = atlas.release_check(root)
            self.assertTrue(rc_ok["ready"])
            self.assertEqual(rc_ok["missing_required"], [])

    def test_source_mappings_and_extra_claims(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            tex_body = (
                "\\documentclass{IEEEtran}\n"
                "\\newtheorem{lemma}{Lemma}\n"
                "\\newtheorem{theorem}{Theorem}\n"
                "\\begin{document}\n"
                "\\begin{lemma}\\label{lem:base}\n"
                "Base lemma.\n"
                "\\begin{proof}\n"
                "See reference.\n"
                "\\end{proof}\n"
                "\\end{lemma}\n"
                "Prose claim line 1.\n"
                "Prose claim line 2.\n"
                "\\begin{theorem}\n"
                "Unlabeled theorem statement.\n"
                "\\begin{proof}\n"
                "Detailed balance holds.\n"
                "\\end{proof}\n"
                "\\end{theorem}\n"
                "\\end{document}\n"
            )
            _write(root, "manuscript/main.tex", tex_body)
            _write(root, "manuscript/paper.pdf", b"%PDF-1.4\n%%EOF\n")

            # Fails closed when unlabeled theorem has no source mapping.
            with self.assertRaisesRegex(ValueError, "manuscript/main.tex:13: assign a stable source mapping"):
                atlas.init_project(
                    root,
                    tex_paths=["manuscript/main.tex"],
                    pdf_path="manuscript/paper.pdf",
                    title="Unlabeled Test",
                )

            # Succeeds with source_mappings and extra_claims.
            with patch.object(import_arxiv, "pdf_pages", return_value=[]):
                res = atlas.init_project(
                    root,
                    tex_paths=["manuscript/main.tex"],
                    pdf_path="manuscript/paper.pdf",
                    title="Unlabeled Test",
                    source_mappings={"manuscript/main.tex:13": {"id": "thm:unlabeled", "title": "Stationary Distribution"}},
                    extra_claims=[
                        {
                            "id": "claim:prose",
                            "kind": "proposition",
                            "title": "Prose Claim",
                            "file": "manuscript/main.tex",
                            "start_line": 11,
                            "end_line": 12,
                            "adjacent_proof": False,
                        }
                    ],
                )
            self.assertEqual(res["claims"], 3)
            inv = json.loads((root / "dist/inventory.json").read_text(encoding="utf-8"))
            by_id = {c["id"]: c for c in inv}
            self.assertEqual(by_id["thm:unlabeled"]["title"], "Stationary Distribution")
            self.assertTrue(by_id["thm:unlabeled"]["adjacent_proof"])
            self.assertTrue(by_id["lem:base"]["adjacent_proof"])
            self.assertEqual(by_id["claim:prose"]["excerpt"], "Prose claim line 1.\nProse claim line 2.")

            # Fails closed on unmatched source_mappings key.
            proj = json.loads((root / "project.json").read_text(encoding="utf-8"))
            proj["source_mappings"]["manuscript/main.tex:999"] = "thm:ghost"
            with self.assertRaisesRegex(ValueError, "unmatched key"):
                atlas.manuscript_claims(root, proj)

            # Fails closed on extra_claims referencing unbound file or out-of-range lines.
            proj = json.loads((root / "project.json").read_text(encoding="utf-8"))
            proj["extra_claims"][0]["file"] = "manuscript/other.tex"
            with self.assertRaisesRegex(ValueError, "not in bound tex sources"):
                atlas.manuscript_claims(root, proj)

            proj = json.loads((root / "project.json").read_text(encoding="utf-8"))
            proj["extra_claims"][0]["end_line"] = 999
            with self.assertRaisesRegex(ValueError, "invalid line range"):
                atlas.manuscript_claims(root, proj)

    def test_pdf_pages_warns_when_extractors_absent(self):
        with tempfile.TemporaryDirectory() as tmp:
            pdf = Path(tmp) / "p.pdf"
            pdf.write_bytes(b"%PDF-1.4\n")
            err = io.StringIO()
            with patch.object(import_arxiv.shutil, "which", return_value=None), \
                 patch.dict(sys.modules, {"fitz": None}), \
                 patch.object(sys, "stderr", err):
                pages = import_arxiv.pdf_pages(pdf)
            self.assertEqual(pages, [])
            self.assertIn("poppler-utils", err.getvalue())
            self.assertIn("python3-fitz", err.getvalue())

    def test_unlabeled_claim_hint_and_algorithm_scan(self):
        tex = (
            "\\begin{theorem}\n"
            "  \\begin{align}\\label{eqn:stat_dist}\n"
            "    \\pi(s) = 1/Z\n"
            "  \\end{align}\n"
            "\\end{theorem}\n"
            "% \\begin{algorithm}\n"
            "% \\caption{Commented Draft}\n"
            "% \\end{algorithm}\n"
            "\\begin{algorithm}\n"
            "\\caption{\\textbf{Throughput Calculation} $(G, p, T)$}\n"
            "\\label{alg:throughput}\n"
            "\\State Compute matrix\n"
            "\\end{algorithm}\n"
        )
        with self.assertRaisesRegex(
            ValueError,
            r"paper\.tex:1: assign a stable source mapping.*--source-map paper\.tex:1=eqn:stat_dist",
        ):
            list(atlas.inventory(tex, "paper.tex", ["theorem"]))

        tex_no_inner = "\\begin{lemma}\nNo inner label at all.\n\\end{lemma}\n"
        with self.assertRaisesRegex(
            ValueError,
            r"paper\.tex:1: assign a stable source mapping.*--source-map paper\.tex:1=lemma_line1",
        ):
            list(atlas.inventory(tex_no_inner, "paper.tex", ["lemma"]))

        algos = import_arxiv.scan_algorithm_candidates(tex, "paper.tex")
        self.assertEqual(len(algos), 1)
        self.assertEqual(algos[0]["id"], "alg:throughput")
        self.assertEqual(algos[0]["title"], "Throughput Calculation $(G, p, T)$")
        self.assertEqual((algos[0]["start_line"], algos[0]["end_line"]), (9, 13))

    def test_identify_untitled_ieeetran_and_section_numbered_headings(self):
        claims = [
            {
                "id": "lemma:markov",
                "kind": "lemma",
                "title": "lemma:markov",
                "excerpt": "\\begin{lemma}\\label{lemma:markov}\nLet $X_0, U_1$ be independent discrete random variables.\n\\end{lemma}",
                "adjacent_proof": False,
            },
            {
                "id": "thm:stat_dist",
                "kind": "theorem",
                "title": "thm:stat_dist",
                "excerpt": "\\begin{theorem}\nFor $T=2$, the stationary distribution is given by product form.\n\\end{theorem}",
                "adjacent_proof": False,
            },
            {
                "id": "prop:sec_num",
                "kind": "proposition",
                "title": "prop:sec_num",
                "excerpt": "\\begin{proposition}\\label{prop:sec_num}\nEvery finite irreducible aperiodic chain converges exponentially fast.\n\\end{proposition}",
                "adjacent_proof": False,
            },
        ]
        pages = [
            "Introduction text mentioning Lemma 1 that we prove later.",
            "Section V.\nLemma 1. Let X0, U1 be independent discrete random variables.\n"
            "From Lemma 1 we deduce Markovity.\n"
            "Theorem 1. For T = 2, the stationary distribution is given by product form.\n",
            "Section VI.\nProposition 6.2: Every finite irreducible aperiodic chain converges exponentially fast.\n",
        ]
        names = {"lemma": "Lemma", "theorem": "Theorem", "proposition": "Proposition"}
        notes, _ = import_arxiv.identify(claims, pages, names)
        self.assertEqual(notes["lemma:markov"], {"reference": "Lemma 1", "page": 2})
        self.assertEqual(notes["thm:stat_dist"], {"reference": "Theorem 1", "page": 2})
        self.assertEqual(notes["prop:sec_num"], {"reference": "Proposition 6.2", "page": 3})

    def test_add_edit_cli_verbatim_tex_verification_and_lessons_check(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            tex_body = (
                "\\begin{theorem}\\label{thm:alg}\n"
                "\\If{$tx_i = 1$}\n"
                "  \\State $\\text{succMat}[s_t, i] \\gets \\text{succMat}[s_t, i] + succP$\n"
                "\\EndIf\n"
                "\\end{theorem}\n"
            )
            _write(root, "paper/main.tex", tex_body)
            _write(root, "paper/paper.pdf", b"%PDF-1.4\n%%EOF\n")
            with patch.object(import_arxiv, "pdf_pages", return_value=[]):
                atlas.init_project(
                    root,
                    tex_paths=["paper/main.tex"],
                    pdf_path="paper/paper.pdf",
                    title="Verbatim Edit Test",
                    edition="arXiv:2503.09869v1",
                )

            script = Path(__file__).resolve().parents[1] / "scripts" / "atlas.py"
            # Fails closed when shell-expanded / mangled quote is not in TeX.
            bad = subprocess.run(
                [
                    sys.executable, str(script), "add-edit", str(root),
                    "--key", "alg-guard", "--edit-claim", "thm:alg",
                    "--edit-location", "L2",
                    "--edit-original", "\\If{ = 1$}",
                    "--edit-replacement", "\\If{$tx_i = 1$ and silent}",
                    "--edit-reason", "Missing guard",
                ],
                capture_output=True, text=True,
            )
            self.assertNotEqual(bad.returncode, 0)
            self.assertIn("not found verbatim", bad.stderr)

            # Succeeds when verbatim quote is passed via file (no shell expansion risk).
            orig_file = root / "orig.tex"
            repl_file = root / "repl.tex"
            orig_file.write_text("\\If{$tx_i = 1$}", encoding="utf-8")
            repl_file.write_text("\\If{$tx_i = 1$ and $tx_j = 0$}", encoding="utf-8")
            ok = subprocess.run(
                [
                    sys.executable, str(script), "add-edit", str(root),
                    "--key", "alg-guard", "--edit-claim", "thm:alg",
                    "--edit-location", "L2",
                    "--edit-original-file", str(orig_file),
                    "--edit-replacement-file", str(repl_file),
                    "--edit-reason", "Missing neighbor silence guard",
                ],
                capture_output=True, text=True, check=True,
            )
            payload = json.loads(ok.stdout)
            self.assertTrue(payload["updated"])
            self.assertEqual(payload["entry"]["original"], "\\If{$tx_i = 1$}")
            edits_doc = json.loads((root / "manuscript-edits.json").read_text(encoding="utf-8"))
            self.assertIn("alg-guard", edits_doc["edits"])

            # Optional --no-verify-original allows non-TeX/PDF-only notes.
            subprocess.run(
                [
                    sys.executable, str(script), "add-edit", str(root),
                    "--key", "pdf-fig-note", "--edit-claim", "thm:alg",
                    "--edit-location", "Fig. 1",
                    "--edit-original", "Figure caption typo only in PDF",
                    "--edit-replacement", "Corrected caption",
                    "--edit-reason", "PDF check",
                    "--no-verify-original",
                ],
                capture_output=True, text=True, check=True,
            )

            # release_check surfaces optional lessons_learned check without blocking ready=True.
            _write(root, "README.md", "# Demo\nRun `lake build`.\nAI-assisted formalization.\n")
            _write(root, "LICENSE", "MIT\n")
            _write(root, "CITATION.cff", "cff-version: 1.2.0\n")
            atlas.manifest(root, write=True)
            rc1 = atlas.release_check(root)
            self.assertTrue(rc1["ready"])
            by_check = {c["check"]: c for c in rc1["checks"]}
            self.assertFalse(by_check["lessons_learned"]["ok"])
            self.assertFalse(by_check["lessons_learned"]["required"])
            _write(root, "lessons-learned.md", "# Lessons Learned\n")
            rc2 = atlas.release_check(root)
            by_check2 = {c["check"]: c for c in rc2["checks"]}
            self.assertTrue(by_check2["lessons_learned"]["ok"])


if __name__ == "__main__":
    unittest.main()
