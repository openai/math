module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # Numerical curvature condition -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Curvature

/-- Quantitative lower bound on excess `e` in terms of Gaussian variance. For `variance > 0`
and `w > 0` this says `w * log (cosh (√variance / w)) ≤ e`. -/
def Bound (variance w e : ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → e ≤ w * Real.log (Real.cosh t) → variance ≤ (w * t)^2

lemma Bound.mono {v w e v' : ℝ} (h : Bound v w e) (le : v' ≤ v) : Bound v' w e :=
  fun t ht ht' => le.trans (h t ht ht')

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Curvature
