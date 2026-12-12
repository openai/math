module

public import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.CuspBound

/-!
# The imaginary ray
-/

public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.HodgeMetric

open Transport OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Matrix
open scoped Matrix.Norms.Elementwise

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
variable {ι : Type} [Fintype ι]
variable {B : BoundaryPair E ι}
variable {n : Type} [DecidableEq n] [Fintype n]

open scoped Real

lemma logRay_def (t) : logRay t = ((t / (2 * π) : ℝ) : ℂ) * Complex.I := by
  unfold logRay
  push_cast
  rfl

lemma logRay_re (t) : (logRay t).re = 0 := by
  rw [logRay_def, Complex.mul_I_re, Complex.ofReal_im, neg_zero]

lemma logRay_im (t) : (logRay t).im = t / (2 * π) := by
  rw [logRay_def, Complex.mul_I_im, Complex.ofReal_re]

lemma norm_q_logRay (t) : ‖Puiseux.q (logRay t)‖ = Real.exp (-t) := by
  rw [Puiseux.norm_q, logRay_im, neg_mul, neg_mul, mul_div_cancel₀ _ (by positivity)]

end OAI.AlgebraicGeometry.ZilberPink.HodgeMetric
