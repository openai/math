module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.FP.Exp
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.SmoothSeries

/-!
# Exponential integral, entire part

Derivative, growth in left half-planes and FP evaluation on
polynomially bounded arguments. We need FP evaluation of a
logarithm too (only in a small disk).
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Carleman

open Complex Metric

def entire (z : ℂ) : ℂ :=
  ∑' n : ℕ, z^(n+1) / (n+1).factorial / (n+1:ℕ)

@[simp] lemma entire_zero : entire 0 = 0 := by simp [entire]

private def dEntire (z : ℂ) : ℂ := ∑' n : ℕ, z^n / (n+1).factorial

private lemma per (n : ℕ) (z : ℂ) :
    ‖z^(n+1) / (n+1).factorial / (n+1:ℕ)‖ ≤ ‖z‖^(n+1) / (n+1).factorial := by
  rw [norm_div, norm_div, norm_pow, norm_natCast, norm_natCast]
  exact div_le_self (by positivity) (by exact_mod_cast Nat.succ_pos n)

private lemma conv (z : ℂ) :
    Summable (fun n : ℕ => z^(n+1) / (n+1).factorial / (n+1:ℕ)) :=
  ((summable_nat_add_iff 1).mpr (NormedSpace.expSeries_div_summable ‖z‖)).of_norm_bounded
    (fun n => per n z)

private lemma der (z : ℂ) : HasDerivAt entire (dEntire z) z := by
  refine hasDerivAt_tsum_of_isPreconnected
    (g := fun n : ℕ => fun w : ℂ => w^(n+1) / (n+1).factorial / (n+1:ℕ))
    (g' := fun n : ℕ => fun w : ℂ => w^n / (n+1).factorial)
    (NormedSpace.expSeries_div_summable (‖z‖+1)) isOpen_ball
    (convex_ball _ _).isPreconnected ?_ ?_
    (mem_ball_self (x := (0:ℂ)) (show 0 < ‖z‖+1 by positivity))
    (conv 0) (mem_ball_zero_iff.mpr (by simp))
  · intro n w _
    refine (((hasDerivAt_pow (n+1) w).div_const _).div_const _).congr_deriv ?_
    simp only [Nat.add_sub_cancel]
    field_simp
  · intro n w hw
    rw [norm_div, norm_pow, norm_natCast]
    gcongr
    · exact (mem_ball_zero_iff.mp hw).le
    · omega

lemma analytic_entire (z : ℂ) : AnalyticAt ℂ entire z :=
  Differentiable.analyticAt (fun w => (der w).differentiableAt) _

lemma deriv_entire (z : ℂ) : z * deriv entire z = exp z - 1 := by
  rw [(der z).deriv, dEntire, ← tsum_mul_left]
  simp_rw [← mul_div_assoc, ← pow_succ']
  have h := (hasSum_nat_add_iff' 1).mpr (NormedSpace.expSeries_div_hasSum_exp z)
  simpa [← Complex.exp_eq_exp_ℂ] using h.tsum_eq

lemma deriv_entire_zero : deriv entire 0 = 1 := by
  rw [(der 0).deriv, dEntire, tsum_eq_single 0] <;> simp +contextual

lemma deriv_entire_bound {x : ℝ} (hx : 0 ≤ x) {z : ℂ} (hz : z.re ≤ x) :
    ‖deriv entire z‖ ≤ Real.exp x := by
  by_cases hn : z = 0
  · rw [hn, deriv_entire_zero, norm_one]
    exact Real.one_le_exp_iff.mpr hx
  have hc : Convex ℝ {w : ℂ | w.re ≤ x} := convex_halfSpace_le reLm.isLinear x
  have H := hc.norm_image_sub_le_of_norm_deriv_le
    (fun w _ => differentiableAt_exp)
    (C := Real.exp x)
    (fun w hw => by rw [Complex.deriv_exp, norm_exp]; exact Real.exp_le_exp.mpr hw)
    (x := 0) hx (y := z) hz
  rw [exp_zero, sub_zero, ← deriv_entire, norm_mul, mul_comm] at H
  exact le_of_mul_le_mul_right H (norm_pos_iff.mpr hn)

lemma entire_lip {x : ℝ} (hx : 0 ≤ x) {z w : ℂ} (hz : z.re ≤ x) (hw : w.re ≤ x) :
    ‖entire z - entire w‖ ≤ Real.exp x * ‖z-w‖ := by
  have hc : Convex ℝ {w : ℂ | w.re ≤ x} := convex_halfSpace_le reLm.isLinear x
  exact hc.norm_image_sub_le_of_norm_deriv_le (fun u _ => (der u).differentiableAt)
    (fun u hu => deriv_entire_bound hx hu) hw hz

lemma norm_entire {x : ℝ} (hx : 0 ≤ x) {z : ℂ} (hz : z.re ≤ x) :
    ‖entire z‖ ≤ Real.exp x * ‖z‖ := by
  simpa using entire_lip (w := 0) hx hz hx

lemma entire_integral (z : ℂ) :
    (∫ t : ℝ in 0..1, if t = 0 then z else (exp (t*z) - 1) / t) = entire z := by
  let g (t : ℝ) := deriv entire (t*z) * z
  have e (t : ℝ) : (if t = 0 then z else (exp (t*z) - 1) / t) = g t := by
    split
    · subst t; simp [g, deriv_entire_zero]
    · rw [div_eq_iff (by exact_mod_cast show t ≠ 0 from ‹_›), ← deriv_entire]
      unfold g
      ring
  simp_rw [e]
  have hc : Continuous g :=
    (continuous_iff_continuousAt.mpr (fun w => (analytic_entire w).deriv.continuousAt))
      |>.comp (continuous_ofReal.mul continuous_const)
      |>.mul continuous_const
  have hd (t : ℝ) : HasDerivAt (fun t : ℝ => entire (t*z)) (g t) t := by
    have p : HasDerivAt (fun t : ℝ => (t:ℂ)*z) z t := by
      simpa using (ofRealCLM.hasFDerivAt (x := t)).hasDerivAt.mul_const z
    exact (analytic_entire _).differentiableAt.hasDerivAt.comp t p
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    (hc.intervalIntegrable _ _)]
  simp

open BSDSpec.FP

private lemma tail (z : ℂ) (k : ℕ) :
    ‖entire z - ∑ n ∈ Finset.range k, z^(n+1) / (n+1).factorial / (n+1:ℕ)‖ ≤
      Real.exp (2*‖z‖) / 2^k := by
  have a := (hasSum_nat_add_iff' k).mpr (conv z).hasSum
  have b := (hasSum_nat_add_iff' (k+1)).mpr
    (NormedSpace.expSeries_div_hasSum_exp (2*‖z‖))
  rw [← Real.exp_eq_exp_ℝ] at b
  refine (a.norm_le_of_bounded (b.div_const (2^k)) (fun n => ?_)).trans ?_
  · refine (per (n+k) z).trans ?_
    rw [← add_assoc, mul_pow, div_right_comm _ _ (2^k), mul_div_right_comm]
    exact div_le_div_of_nonneg_right
      (le_mul_of_one_le_left (by positivity) ((one_le_div (by positivity)).mpr
        (pow_le_pow_right₀ (by norm_num) (by omega)))) (by positivity)
  · exact div_le_div_of_nonneg_right (sub_le_self _ (Finset.sum_nonneg
      (fun _ _ => by positivity))) (by positivity)

variable {α : Type} [Code α] {z : α → ℂ}

lemma entire_AC (hz : AC z) {b : α → ℕ} (hb : F b) (h : ∀ x, ‖z x‖ ≤ b x) :
    AC (fun x => entire (z x)) := by
  apply AF.limit (g := fun x =>
    ∑ n ∈ Finset.range (4 * b x.1 + x.2), z x.1 ^ (n+1) / facZ (n+1) / (n+1:ℕ))
  · with_reducible_and_instances fun_prop
  intro x k
  simp only [facZ, Int.cast_natCast]
  rw [norm_sub_rev]
  refine (tail ..).trans ?_
  rw [pow_add, ← div_div, ulp, ← one_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [div_le_one (by positivity), ← Real.le_log_iff_exp_le (by positivity), Real.log_pow]
  push_cast
  have : 1/2 ≤ Real.log 2 := by
    linarith [Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith [mul_le_mul_of_nonneg_left this (Nat.cast_nonneg (b x)), h x]

private lemma log_small_AC (hz : AC z) (h : ∀ x, ‖z x‖ ≤ 3/4) :
    AC (fun x => log (1+z x)) := by
  apply AF.limit (g := fun x => logTaylor (3*(x.2+2)+1) (z x.1))
  · unfold logTaylor
    with_reducible_and_instances fun_prop
  intro x k
  rw [norm_sub_rev]
  have hx : ‖z x‖ < 1 := (h x).trans_lt (by norm_num)
  apply (norm_log_sub_logTaylor_le _ hx).trans
  have hi : (1-‖z x‖)⁻¹ ≤ 4 := by
    rw [← one_div, div_le_iff₀ (by linarith)]
    linarith [h x]
  rw [pow_succ, pow_mul]
  have hh : ‖z x‖^3 ≤ (2:ℝ)⁻¹ :=
    (pow_le_pow_left₀ (norm_nonneg _) (h x) 3).trans (by norm_num)
  have hpos : 0 < 1-‖z x‖ := by linarith
  apply (div_le_self (by positivity) (by simp; positivity)).trans
  rw [show ulp k = (2:ℝ)⁻¹ ^ (k+2) * 1 * 4 by rw [ulp, pow_add, inv_pow]; ring]
  gcongr

def scaleLog (w : ℂ) := max 1 (4/3 * ‖w‖)

def disc (w : ℂ) := w * ((scaleLog w)⁻¹ : ℝ)

/-- Principal log of 1+w, first retracting w onto a closed disk. -/
def shortLog (w : ℂ) := log (1 + disc w)

lemma shortLog_eq {w : ℂ} (hw : ‖w‖ ≤ 3/4) : shortLog w = log (1+w) := by
  simp [shortLog, disc, scaleLog, max_eq_left (by linarith : 4/3 * ‖w‖ ≤ 1)]

private lemma scale_one (w : ℂ) : 1 ≤ scaleLog w := le_max_left ..

private lemma disc_scale (w : ℂ) : disc w * scaleLog w = w := by
  rw [disc, ofReal_inv, mul_assoc, inv_mul_cancel₀, mul_one]
  exact ofReal_ne_zero.mpr (by linarith [scale_one w])

private lemma disc_bound (w : ℂ) : ‖disc w‖ ≤ 3/4 := by
  have h := congrArg norm (disc_scale w)
  have hp : 0 < scaleLog w := zero_lt_one.trans_le (scale_one w)
  rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos hp] at h
  apply le_of_mul_le_mul_right _ hp
  rw [h]
  linarith [show 4/3 * ‖w‖ ≤ scaleLog w from le_max_right ..]

@[fun_prop] lemma shortLog_AC (hz : AC z) : AC (fun x => shortLog (z x)) := by
  have hs : AR (fun x => scaleLog (z x)) := by
    unfold scaleLog
    with_reducible_and_instances fun_prop
  exact log_small_AC (hz.mul (hs.invPos (.const 0)
    (fun x => by rw [ulp_zero]; exact scale_one _)).ofReal) (fun x => disc_bound _)

private lemma disc_lip (u v : ℂ) : ‖disc u - disc v‖ ≤ 2 * ‖u-v‖ := by
  have e : (disc u - disc v) * scaleLog u =
      (u-v) - disc v * ((scaleLog u - scaleLog v : ℝ) : ℂ) := by
    rw [sub_mul, disc_scale, ofReal_sub, mul_sub, disc_scale]
    ring
  have l : |scaleLog u - scaleLog v| ≤ 4/3 * ‖u-v‖ := by
    refine (abs_max_sub_max_le_max ..).trans (max_le ?_ ?_)
    · rw [sub_self, abs_zero]; positivity
    rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 4/3)]
    exact mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le ..) (by norm_num)
  have a : 1 ≤ ‖(scaleLog u : ℂ)‖ := by
    rw [norm_real, Real.norm_eq_abs]
    exact (scale_one u).trans (le_abs_self _)
  refine (le_mul_of_one_le_right (norm_nonneg _) a).trans ?_
  rw [← norm_mul, e]
  apply (norm_sub_le ..).trans
  rw [norm_mul, norm_real, Real.norm_eq_abs]
  linarith [mul_le_mul (disc_bound v) l (abs_nonneg _) (by norm_num)]

private lemma log_lip {u v : ℂ} (hu : ‖u‖ ≤ 3/4) (hv : ‖v‖ ≤ 3/4) :
    ‖log (1+u) - log (1+v)‖ ≤ 4 * ‖u-v‖ := by
  have d (w : ℂ) (hw : w ∈ closedBall 0 (3/4)) :
      HasDerivAt (fun x : ℂ => log (1+x)) (1/(1+w)) w :=
    ((hasDerivAt_id' w).const_add 1).clog (mem_slitPlane_of_norm_lt_one
      ((mem_closedBall_zero_iff.mp hw).trans_lt (by norm_num)))
  refine (convex_closedBall ..).norm_image_sub_le_of_norm_deriv_le
    (fun w hw => (d w hw).differentiableAt) (fun w hw => ?_)
    (mem_closedBall_zero_iff.mpr hv) (mem_closedBall_zero_iff.mpr hu)
  rw [(d w hw).deriv, norm_div, norm_one]
  have a := norm_sub_le (1+w) w
  rw [add_sub_cancel_right, norm_one] at a
  rw [mem_closedBall_zero_iff] at hw
  rw [div_le_iff₀ (by linarith)]
  linarith

lemma shortLog_lip (u v : ℂ) : ‖shortLog u - shortLog v‖ ≤ 8 * ‖u-v‖ :=
  (log_lip (disc_bound u) (disc_bound v)).trans (by linarith [disc_lip u v])

lemma shortLog_bound (w : ℂ) : ‖shortLog w‖ ≤ 3 := by
  have h := log_lip (v := 0) (disc_bound w) (by norm_num)
  rw [add_zero, log_one, sub_zero, sub_zero] at h
  exact h.trans (by linarith [disc_bound w])

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Carleman
