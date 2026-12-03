import hashlib
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
import hosting


class IncrementalRelease(unittest.TestCase):
    def test_publishes_the_commit_while_a_different_proof_is_in_progress(self):
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder).resolve()
            def git(*args):
                return subprocess.check_output(["git", *args], cwd=root).decode().strip()

            git("init", "-q", "-b", "main")
            source = root / "Proof.lean"
            source.write_bytes(b"theorem demo : True := True.intro\n")
            choice = {"repository": "https://github.com/example/atlas", "visibility": "public"}
            project = {"hosting": choice, "work": {"demo": {"status": "closed", "checked_inputs": {
                source.name: hashlib.sha256(source.read_bytes()).hexdigest()}}}}
            (root / "project.json").write_text(json.dumps(project), encoding="utf-8")
            git("add", "--", source.name, "project.json")
            git("-c", "user.name=Test", "-c", "user.email=test@example.org", "commit", "-qm", "proof")
            head = git("rev-parse", "HEAD")
            source.write_text("-- next draft\n", encoding="utf-8")
            (root / "Unrelated.lean").write_text("-- in progress\n", encoding="utf-8")
            real_command = hosting.command
            pushes = []

            def local_only(args, cwd, check=True):
                if args[0] == "gh":
                    return subprocess.CompletedProcess(args, 0, "public\n", "")
                if args[:2] == ["git", "push"]:
                    pushes.append(args)
                    return subprocess.CompletedProcess(args, 0, "", "")
                return real_command(args, cwd, check)

            with patch.object(hosting, "command", side_effect=local_only):
                hosting.publish(root, choice)
                self.assertEqual(pushes, [["git", "push", "origin", head + ":refs/heads/main"]])
                with self.assertRaisesRegex(ValueError, "hosting destination"):
                    hosting.publish(root, {**choice, "repository": "https://github.com/example/other"})
                git("add", "--", source.name)
                git("-c", "user.name=Test", "-c", "user.email=test@example.org", "commit", "-qm", "changed")
                with self.assertRaisesRegex(ValueError, "changed committed proof inputs"):
                    hosting.publish(root, choice)
                self.assertEqual(len(pushes), 1)

    def test_publish_skips_redundant_workflow_dispatch_when_push_run_exists(self):
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder).resolve()
            def git(*args):
                return subprocess.check_output(["git", *args], cwd=root).decode().strip()

            git("init", "-q", "-b", "main")
            (root / ".github/workflows").mkdir(parents=True)
            (root / ".github/workflows/pages.yml").write_text("name: Publish Proof Atlas\n", encoding="utf-8")
            choice = {
                "repository": "https://github.com/example/atlas",
                "visibility": "public",
                "site": "https://example.github.io/atlas/",
            }
            (root / "project.json").write_text(json.dumps({"hosting": choice, "work": {}}), encoding="utf-8")
            git("add", "--", ".github/workflows/pages.yml", "project.json")
            git("-c", "user.name=Test", "-c", "user.email=test@example.org", "commit", "-qm", "pages")
            real_command = hosting.command

            for active_runs, expect_dispatch in (("1\n", False), ("0\n", True)):
                dispatches = []

                def fake_cmd(args, cwd, check=True):
                    if args[0] == "gh":
                        if args[1] == "workflow":
                            dispatches.append(args)
                            return subprocess.CompletedProcess(args, 0, "", "")
                        if args[1] == "api" and "workflows/pages.yml/runs" in args[2]:
                            return subprocess.CompletedProcess(args, 0, active_runs, "")
                        if args[1] == "api" and args[2].endswith("/pages"):
                            return subprocess.CompletedProcess(args, 0, "workflow\n", "")
                        return subprocess.CompletedProcess(args, 0, "public\n", "")
                    if args[:2] == ["git", "push"]:
                        return subprocess.CompletedProcess(args, 0, "", "")
                    return real_command(args, cwd, check)

                with patch.object(hosting, "command", side_effect=fake_cmd):
                    hosting.publish(root, choice)
                self.assertEqual(bool(dispatches), expect_dispatch)

    def test_workflow_templates_use_node24_action_majors(self):
        refs = Path(__file__).resolve().parents[1] / "references"
        pages_yml = (refs / "github-pages.yml").read_text(encoding="utf-8")
        verify_yml = (refs / "verify-lean.yml").read_text(encoding="utf-8")
        self.assertIn("actions/checkout@v7", pages_yml)
        self.assertIn("actions/upload-pages-artifact@v5", pages_yml)
        self.assertIn("actions/deploy-pages@v5", pages_yml)
        self.assertIn("actions/checkout@v7", verify_yml)
        self.assertIn("actions/upload-artifact@v7", verify_yml)
