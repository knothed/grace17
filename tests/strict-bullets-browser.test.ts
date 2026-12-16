// Part of the Grace17 proof assistant for mathematics based on set theory.
// Copyright (c) 2026 Grant Passmore.
// Released under the Apache License 2.0. See LICENSE in the repository root.

import assert from "node:assert/strict";
import test from "node:test";

test("browser Workbench enforces nested bullet focus and preserves failure goals", async () => {
  const browser = await import("../workbench/generated/src/workbench.js");
  const header = `module Browser.Bullets
theorem nested (x : Set)
  shows (x = x ∧ x = x) ∧ x = x
proof
  constructor
`;
  const result = browser.checkWorkbenchFiles([{ name: "Bullets.g17", source: header + `  . constructor
    . rfl
    . rfl
  . rfl
` }], "ZF", ["Bullets.g17"]);
  assert.equal(result.ok, true);
  assert.equal(result.theorems[0].steps.at(-1).after.goals.length, 0);
  for (const [body, message] of [
    ["  . constructor\n  . rfl\n", /branch.*incomplete/],
    ["  . constructor\n    . rfl\n      rfl\n", /no goals remain in this case/],
  ] as const) {
    let failure;
    try { browser.checkWorkbenchFiles([{ name: "Bullets.g17", source: header + body }], "ZF", ["Bullets.g17"]); }
    catch (error) { failure = browser.workbenchFailure(error); }
    assert.ok(failure);
    assert.match(failure.message, message);
    assert.ok(failure.trace);
    assert.ok(failure.trace.steps.length > 0);
    assert.ok(failure.trace.steps.at(-1).after.goals.length > 0);
  }
});

