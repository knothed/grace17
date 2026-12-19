// Part of the Grace17 proof assistant for mathematics based on set theory.
// Copyright (c) 2026 Grant Passmore.
// Released under the Apache License 2.0. See LICENSE in the repository root.
// Authors: David Knothe

import assert from "node:assert/strict";
import test from "node:test";
import { createZfKernel, loadModuleSourceGraph } from "../src/index.ts";
import { checkWorkbenchFiles } from "../src/workbench.ts";

const header = `module SeriesNotation
import Grace.Cumulus.Algebra.PowerSeries.Notation
import Grace.Cumulus.Algebra.Ring.Integer
`;
function load(source: string) {
  const kernel = createZfKernel();
  loadModuleSourceGraph(kernel, [{ file: "SeriesNotation.g17", source }], ["lib"]);
  return kernel;
}

const source = header + `
theorem aliases
  shows ℤRing[[X]] = powerSeriesRing(integerRing)
proof
  rfl

theorem unicode (R : Set)
  shows R⟦X⟧ = powerSeriesRing(R)
proof
  rfl

theorem nested
  shows ℤRing[[X]][[X]] = powerSeriesRing(powerSeriesRing(integerRing))
proof
  rfl

theorem projection
  shows ℤRing.carrier = ℤ
proof
  exact integerRing.carrier

theorem coefficient_arithmetic
  shows ℤRing[1 + 0] = ℤRing[1]
proof
  ring

theorem constructed_arithmetic
  shows ℤRing[[X]][1 + 0] = ℤRing[[X]][1]
proof
  ring

theorem binding (a : ℤRing[[X]])
  shows a ∈ Ring.carrier(powerSeriesRing(integerRing))
proof
  assumption

section Series
notation ring S := ℤRing[[X]]
def X : ℤRing[[X]] := seriesX(ℤRing)
theorem scoped (a : ℤRing[[X]])
  shows (1 - X) * a + X * a = a
proof
  ring
end Series

section Generic
variable (R : Set)
hypothesis comm : CommRing(R)
notation ring S := R[[X]]
theorem generic (a : R[[X]])
  shows a * (1 + 0) = a
proof
  ring
end Generic

theorem unfold_alias
  shows Ring.zero(ℤRing) = integerZero
proof
  simp [ℤRing, Ring.mk.zero]
`;

test("series notation elaborates aliases, binders, nested constructors and ring scopes under ZF", () => {
  const kernel = load(source);
  assert.ok(kernel.theorems.has("SeriesNotation.scoped"));
  assert.ok(kernel.theorems.has("SeriesNotation.unfold_alias"));
});

test("series constructors and constant aliases print in checked statements and goals", () => {
  const result = checkWorkbenchFiles([{ name: "SeriesNotation.g17", source }], "ZF", ["SeriesNotation.g17"]);
  assert.equal(result.ok, true, JSON.stringify(result.diagnostics));
  const statement = result.theorems.find(item => item.name === "SeriesNotation.aliases")!.statement;
  assert.match(statement, /ℤRing\[\[X\]\]/);
  const generic = result.theorems.find(item => item.name === "SeriesNotation.generic")!;
  assert.ok(generic.steps.length > 0);
});

test("notation adds no ring laws and remains import scoped", () => {
  assert.throws(() => load(header + `
section MissingLaws
variable (R : Set)
notation ring S := R[[X]]
end MissingLaws
`), /ring|CommRing/);
  assert.throws(() => load(`module SeriesNotation
import Grace.Cumulus.Algebra.Ring.Integer
theorem missing
  shows ℤRing[[X]] = ℤRing[[X]]
proof
  rfl
`), /unexpected|unknown/);
  assert.throws(() => load(`module SeriesNotation
import Grace.Cumulus.Algebra.PowerSeries.Notation
theorem missing
  shows ℤRing = ℤRing
proof
  rfl
`), /unknown/);
});

test("constant aliases respect local variables", () => {
  load(header + `
theorem shadow (ℤRing : Set)
  shows ℤRing = ℤRing
proof
  rfl
`);
});

test("labelled postfix notation is generic and the label does not resolve a variable", () => {
  load(header + `
def wrapper (R : Set) : Set := R
notation postfix 95 "[[T]]" => wrapper
theorem labelled (R : Set)
  shows R[[T]] = wrapper(R)
proof
  rfl
`);
});

test("short field names denote the existing structures", () => {
  load(header + `
import Grace.Cumulus.Real.FieldNotation
import Grace.Cumulus.Complex.FieldNotation
theorem reals
  shows ℝField = realRing
proof
  rfl
theorem complexes
  shows ℂField = complexRing
proof
  rfl
theorem real_field
  shows Field(ℝField)
proof
  exact realRing.field
theorem complex_field
  shows Field(ℂField)
proof
  exact complexRing.field
`);
});
