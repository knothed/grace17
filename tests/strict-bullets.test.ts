// Part of the Grace17 proof assistant for mathematics based on set theory.
// Copyright (c) 2026 Grant Passmore.
// Released under the Apache License 2.0. See LICENSE in the repository root.

import assert from "node:assert/strict";
import test from "node:test";
import { createZfKernel, elaborateModule, exportTheorem, verifyExportedProof, SurfaceError } from "../src/index.ts";

function check(body: string, goal = "(x = x ∧ x = x) ∧ x = x") {
  const kernel = createZfKernel();
  elaborateModule(kernel, `module Bullets
theorem branches (x : Set)
  shows ${goal}
proof
${body}
`);
  verifyExportedProof(kernel, exportTheorem(kernel, "Bullets.branches"));
  return kernel.theoremTacticTraces.get("Bullets.branches")!;
}

test("indented bullets isolate nested goals and restore siblings", () => {
  const trace = check(`  constructor
  . constructor
    . rfl
    . rfl
  . rfl`);
  assert.deepEqual(trace.steps.map(step => step.before.goals.length), [1, 2, 3, 2, 1]);
  assert.deepEqual(trace.steps.map(step => step.after.goals.length), [2, 3, 2, 1, 0]);
});

test("an unfinished branch cannot be abandoned by another bullet", () => {
  assert.throws(() => check(`  constructor
  . have member : x = x by rfl
  . rfl`), /branch.*incomplete/);
});

test("a branch must solve all goals it creates", () => {
  assert.throws(() => check(`  constructor
  . constructor
    . rfl
  . rfl`), /branch.*incomplete/);
});

test("dedenting cannot abandon an unfinished branch", () => {
  assert.throws(() => check(`  constructor
  . constructor
  rfl`), /branch.*incomplete/);
});

test("end of proof diagnoses an unfinished branch", () => {
  assert.throws(() => check(`  constructor
  . constructor`), /branch.*incomplete/);
});

test("a completed branch cannot consume a sibling goal", () => {
  assert.throws(() => check(`  constructor
  . rfl
    rfl`, "x = x ∧ x = x"), /no goals remain in this case/);
});

test("a completed branch rejects further tactics even without siblings", () => {
  assert.throws(() => check(`  . rfl
    rfl`, "x = x"), /no goals remain in this case/);
});

test("facts proved in a branch do not leak into a sibling", () => {
  assert.throws(() => check(`  constructor
  . have local : x = x by rfl
    rfl
  . exact local`, "x = x ∧ x = x"), /unknown proof local/);
});

test("standalone bullets open indented blocks", () => {
  check(`  constructor
  .
    constructor
    .
      rfl
    .
      rfl
  .
    rfl`);
});

test("bullets on narrative headings retain their focus boundary", () => {
  check(`  constructor
  . --! First component
    rfl
  . --! Second component
    rfl`, "x = x ∧ x = x");
  assert.throws(() => check(`  constructor
  . --! First component
    rfl
    rfl`, "x = x ∧ x = x"), /no goals remain in this case/);
});

test("semicolons continue the current branch until the next bullet", () => {
  check(`  constructor; . symm; rfl; . rfl`, "x = x ∧ x = x");
  assert.throws(() => check(`  constructor; . rfl; rfl`, "x = x ∧ x = x"), /no goals remain in this case/);
});

test("local proofs restore their continuation after nested bullets", () => {
  check(`  have both : x = x ∧ x = x
    constructor
    . rfl
    . rfl
  constructor
  . have same : x = x
      . rfl
    constructor
    . exact same
    . exact same
  . rfl`);
});

test("dedenting from a finished branch resumes the surrounding goals", () => {
  check(`  constructor
  . rfl
  rfl`, "x = x ∧ x = x");
});

test("boundary errors preserve the partial trace for the Workbench", () => {
  assert.throws(() => check(`  constructor
  . constructor
  . rfl`), error => {
    assert.ok(error instanceof SurfaceError);
    assert.match(error.message, /branch.*incomplete/);
    assert.equal(error.partialTrace?.steps.length, 2);
    assert.equal(error.partialTrace?.steps.at(-1)?.after.goals.length, 3);
    return true;
  });
});

test("extra bullets require an open goal, including standalone and nested bullets", () => {
  for (const body of [
    `  . rfl\n  . rfl`,
    `  . rfl\n  .`,
    `  . rfl\n    . rfl`,
  ]) {
    assert.throws(() => check(body, "x = x"), /no goals remain/, body);
  }
});

test("an empty standalone branch cannot be skipped or left at end of proof", () => {
  for (const body of [
    `  constructor\n  .\n  . rfl`,
    `  constructor\n  .`,
  ]) {
    assert.throws(() => check(body, "x = x ∧ x = x"), /branch opened at line 6 is incomplete/, body);
  }
});

test("a branch may solve its generated subgoals sequentially without nested bullets", () => {
  check(`  constructor
  . constructor
    rfl
    rfl
  . rfl`);
});

test("one dedent restores siblings across several completed nested branches", () => {
  check(`  constructor
  . constructor
    . constructor
      . rfl
      . rfl
    left
    rfl
  . rfl`, "((x = x ∧ x = x) ∧ (x = x ∨ x = x)) ∧ x = x");
});

test("end of proof restores deferred siblings rather than accepting a completed first branch", () => {
  assert.throws(() => check(`  constructor
  . rfl`, "x = x ∧ x = x"), error => {
    assert.ok(error instanceof SurfaceError);
    assert.match(error.message, /1 goal remains; next is x = x/);
    assert.equal(error.partialTrace?.steps.at(-1)?.after.goals.length, 1);
    return true;
  });
});

test("a parent completed by nested branches reports the actual closing tactic", () => {
  assert.throws(() => check(`  constructor
  . constructor
    . rfl
    . rfl
    rfl`), error => {
    assert.ok(error instanceof SurfaceError);
    assert.match(error.message, /no goals remain in this case; line 8 \(rfl\) closed it/);
    // The outer sibling is visible, but the failing tactic cannot consume it.
    const step = error.partialTrace!.steps.at(-1)!;
    assert.equal(step.line, 9);
    assert.equal(step.before.goals.length, 1);
    assert.deepEqual(step.after, step.before);
    return true;
  });
});

test("standalone bullets and comments preserve continuous traces without synthetic tactic steps", () => {
  const trace = check(`  constructor
  . -- first component

    rfl
  .
    -- second component
    rfl`, "x = x ∧ x = x");
  assert.deepEqual(trace.steps.map(step => step.command), ["constructor", "rfl", "rfl"]);
  assert.deepEqual(trace.steps.map(step => step.line), [5, 8, 11]);
  for (let index = 1; index < trace.steps.length; index += 1) {
    assert.deepEqual(trace.steps[index]!.before, trace.steps[index - 1]!.after);
  }
});

test("inline by proofs enforce their own semicolon bullet scopes", () => {
  check(`  have both : x = x ∧ x = x by constructor; . rfl; . rfl
  exact both`, "x = x ∧ x = x");
  assert.throws(() => check(`  have both : x = x ∧ x = x by constructor; . rfl; rfl
  exact both`, "x = x ∧ x = x"), /no goals remain in this case/);
});
