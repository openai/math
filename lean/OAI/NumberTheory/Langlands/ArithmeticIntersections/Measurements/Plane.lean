module

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-! Euclidean placement spaces and their measure intensity. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal RealInnerProductSpace Pointwise

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements

/-- The Euclidean plane. Coordinates `re` horizontal and `im` vertical. -/
abbrev Plane := ℂ

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Intensity on frequencies off zero. For dimension 1 the density is `1/r^2`;
in dimension 2 it is `1/(2*r^3)`. The origin has measure zero. -/
def Λ [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] : Measure E :=
  let n := Module.finrank ℝ E
  volume.withDensity fun z =>
    ENNReal.ofReal ((Real.Gamma (((n : ℝ) + 1) / 2) / Real.pi ^ (((n : ℝ) - 1) / 2)) /
      ‖z‖ ^ (n + 1))

variable {E}

/-- An open half-space, allowing degeneracies. -/
def half (v : E) (b : ℝ) : Set E := {z | ⟪v, z⟫ < b}

@[simp]
theorem mem_half (z : E) {v : E} {b : ℝ} :
    z ∈ half v b ↔ ⟪v, z⟫ < b := .rfl

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements
