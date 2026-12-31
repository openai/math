module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Time correlation tests
-/

@[expose] public section

noncomputable section

namespace OAI.Analysis.Langlands

open MeasureTheory
open scoped ComplexConjugate

/-- Correlation on the real line. This convention gives Laplace transform
`conj (laplace f (-conj z)) * laplace g z`, useful with a positive
explicit-formula test if `f=g`. -/
def timeCorr (f g : ℝ → ℂ) (x : ℝ) :=
  ∫ y, conj (f y) * g (y + x)

end OAI.Analysis.Langlands
