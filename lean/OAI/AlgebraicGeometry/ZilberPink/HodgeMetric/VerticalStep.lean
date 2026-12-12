module

public import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.SliceStep
public import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.TwoSlices
public import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.LogRay

/-!
# Vertical travel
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
open Metric

variable (b : NearbyMark B) {V : PeriodVariation B n} (hv : V.Good)

private def path (z : ℂ) := z / (2 * π) * Complex.I

private lemma q_path (z) : ‖Puiseux.q (path z)‖ = Real.exp (-z.re) := by
  rw [Puiseux.norm_q,path,Complex.mul_I_im,
    show (2 * π : ℂ) = ((2 * π : ℝ):ℂ) by push_cast; rfl,
    Complex.div_ofReal_re,neg_mul,neg_mul,mul_div_cancel₀ _ (by positivity)]

include hv

lemma vertical_step (y : B.D.Mark) {r t} (rp : 1 ≤ r)
    (rad : Real.exp (-(r/2)) ≤ b.rad y) (rt : r ≤ t) :
    Step V (b.seat y (logRay r)) (b.seat y (logRay t)) (128 * cap V.vine.pair * Real.log t) := by
  refine (step_path hv rt (fun u => b.seat y (logRay u)) (fun u => 2 * Real.log u)
    (fun x hx => ?_)).mono ?_
  · have rx := hx.1
    have xp : 0 < x := by linarith
    refine ⟨x/2,b.seat y ∘ path,_,by positivity,fun z hz => ?_,
      Filter.Eventually.of_forall fun _ => rfl,(Real.hasDerivAt_log xp.ne').const_mul 2,
      le_of_eq (by simp [div_eq_mul_inv])⟩
    have p : ‖Puiseux.q (path z)‖ < 2 * b.rad y := by
      have rz : r/2 ≤ z.re := by
        have v := (Complex.re_le_norm _).trans_lt
          (show ‖(x:ℂ)-z‖ < x/2 by rwa [← dist_eq_norm,dist_comm])
        simp at v; linarith
      rw [q_path]
      exact ((Real.exp_le_exp.mpr (neg_le_neg rz)).trans rad).trans_lt (by linarith [b.pos y])
    exact b.slice (f := fun _ => y) ⟨continuousAt_const,fun _ => analyticAt_const⟩
      (analyticAt_id.div_const.mul analyticAt_const) p
  · have : 0 ≤ cap V.vine.pair := zero_le_one.trans cap_ge_one
    linarith [mul_nonneg this (Real.log_nonneg rp)]

lemma horizontal_step (y : B.D.Mark) {t : ℝ} {τ : ℂ}
    (rad : Real.exp (-t + 6 * π) ≤ b.rad y)
    (e : ‖Puiseux.q τ‖ = Real.exp (-t)) (r : |τ.re| ≤ 1) :
    Step V (b.seat y (logRay t)) (b.seat y τ) (32 * cap V.vine.pair) := by
  rw [Puiseux.norm_q,Real.exp_injective.eq_iff, neg_mul, neg_mul, neg_inj] at e
  have ray : 2 * π * (logRay t).im = t := by rw [logRay_im,mul_div_cancel₀ _ (by positivity)]
  refine step_small hv zero_lt_one ?_ (f := b.seat y) (fun u hu => b.slice_q ?_)
  · have : τ - logRay t = τ.re := by
      apply Complex.ext
      · simp [logRay_re]
      · rw [Complex.sub_im,Complex.ofReal_im,sub_eq_zero]
        exact mul_left_cancel₀ (show 2 * π ≠ 0 by positivity) (e.trans ray.symm)
    simpa [dist_eq_norm,this] using r
  rw [Puiseux.norm_q]
  refine lt_of_le_of_lt ((Real.exp_le_exp.mpr ?_).trans rad) (by linarith [b.pos y])
  have i := (Complex.im_le_norm (logRay t - u)).trans_lt
    (by rwa [← dist_eq_norm,dist_comm] : ‖logRay t - u‖ < 3*1)
  rw [Complex.sub_im] at i
  linarith [mul_lt_mul_of_pos_left i Real.pi_pos]

end OAI.AlgebraicGeometry.ZilberPink.HodgeMetric
