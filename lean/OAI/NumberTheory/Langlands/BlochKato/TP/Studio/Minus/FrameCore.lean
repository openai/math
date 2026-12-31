module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne

/-!
# The Archimedean core
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio


namespace Minus

open Complex MeasureTheory Set
open scoped ComplexOrder

def rate : ℝ := (2*Real.pi) * (3:ℝ)^(-(1/2:ℝ))

lemma rate_pos : 0 < rate := by unfold rate; positivity

def kernel (z : ℂ) : ℂ :=
  let u := 1/2 + z
  2 * (1-z^2) * u * (u-1) * (rate:ℂ)^(-u) * Gamma u

end Minus

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
