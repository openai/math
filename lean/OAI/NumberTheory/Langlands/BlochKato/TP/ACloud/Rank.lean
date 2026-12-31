module

public import OAI.NumberTheory.Langlands.BlochKato.TP.ACloud.Defs
public import OAI.NumberTheory.Langlands.BlochKato.TP.ACloud.Rate
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Definition of ACloud entropy rank. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

namespace ACloud

open Set Filter
open scoped NNReal ENNReal Pointwise Topology

/-- Exponential as nonnegative amplitude. -/
def amp (b : ℝ) : ℝ≥0 := ⟨Real.exp b, Real.exp_nonneg _⟩

theorem amp_pos (b) : 0 < amp b := Real.exp_pos _
theorem amp_zero : amp 0 = 1 := NNReal.eq Real.exp_zero
theorem amp_add (b c) : amp (b+c) = amp b * amp c := NNReal.eq (Real.exp_add ..)
theorem amp_neg (b) : amp (-b) = (amp b)⁻¹ := NNReal.eq (Real.exp_neg ..)
theorem amp_strictMono : StrictMono amp := fun _ _ h => Real.exp_lt_exp.mpr h
theorem amp_log {r : ℝ≥0} (hr : 0 < r) : amp (Real.log r) = r :=
  NNReal.eq (Real.exp_log (NNReal.coe_pos.mpr hr))

variable {E : Point} {X : Type} [AddCommGroup X] [Module E.R X]
variable (A : ACloud E X)

/-- Cost of radius `r` into unit radius. -/
def H (r : ℝ≥0) : ℝ≥0∞ := E.h (A.ball r) (A.ball 1)

/-- Real rank (possibly infinite). -/
def rank : ℝ≥0∞ := rate (fun b => A.H (amp b))

end ACloud

end OAI.NumberTheory.Langlands.BlochKato.TP
