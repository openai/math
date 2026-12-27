module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.BRS.Base
public import Mathlib.Analysis.Complex.Periodic
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.AbsMax

/-!
# Theta triples

For BRS interpolation. Transformation, estimate near i∞ and nonvanishing
of the fourth powers of theta, shifted theta and half-integral theta.
Also general reduction from one standard modular region.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.BRS

namespace ModularBuild

open Complex Set Filter Function.Periodic
open scoped Real Topology ComplexConjugate

variable {z : ℂ}

abbrev atI : Filter ℂ := comap im atTop

lemma eventually_atI : ∀ᶠ z : ℂ in atI, 0 < z.im :=
  tendsto_comap.eventually (eventually_gt_atTop _)

lemma up_t (hz : 0 < z.im) : 0 < (z + 1).im := by simpa

lemma qParam_two : qParam 2 = q := by
  ext; unfold qParam q; push_cast; congr 1; ring

lemma tendsto_q' : Tendsto q atI (𝓝[≠] 0) :=
  qParam_two ▸ qParam_tendsto zero_lt_two

lemma tendsto_q : Tendsto q atI (𝓝 0) :=
  tendsto_q'.mono_right nhdsWithin_le_nhds

lemma q_ne (z : ℂ) : q z ≠ 0 := exp_ne_zero _

lemma norm_q (z : ℂ) : ‖q z‖ = rexp (-π * z.im) := by
  simp [q, norm_exp]

lemma q_lt (hz : 0 < z.im) : ‖q z‖ < 1 :=
  qParam_two ▸ norm_qParam_lt_one zero_lt_two hz

def A (z : ℂ) := jacobiTheta z ^ 4
def B (z : ℂ) := jacobiTheta (z + 1) ^ 4

/-- Factor in half-integral theta. -/
def H (z : ℂ) := jacobiTheta₂ (z/2) z

def C (z : ℂ) := q z * H z ^ 4

lemma C_series (z : ℂ) :
    C z = (∑' n : ℤ, cexp (π * I * ((n : ℂ) + 1/2)^2 * z)) ^ 4 := by
  have e : q z = q (z/4) ^ 4 := by
    unfold q
    rw [← exp_nat_mul]
    congr 1; push_cast; ring
  unfold C H jacobiTheta₂
  rw [e, ← mul_pow, ← tsum_mul_left]
  congr 1
  refine tsum_congr fun n => ?_
  rw [q, jacobiTheta₂_term, ← exp_add]
  congr 1; ring

private lemma exp_trick (x y : ℂ) (n : ℤ)
    (h : x = y + π * I * (n * ((n : ℂ)+1))) :
    cexp x = cexp y := by
  obtain ⟨k, hk⟩ := Int.even_mul_succ_self n
  rw [h, exp_add, show π * I * (n * ((n : ℂ)+1)) = k * (2 * π * I) by
    rw [show n * ((n : ℂ)+1) = k + k by exact_mod_cast hk]
    ring, exp_int_mul_two_pi_mul_I, mul_one]

lemma theta_shift (z : ℂ) : jacobiTheta (z+1) = jacobiTheta₂ (1/2) z := by
  refine tsum_congr fun n => ?_
  exact exp_trick _ _ (-n) (by push_cast; ring)

lemma theta_periodic : Function.Periodic jacobiTheta 2 :=
  fun z => add_comm z 2 ▸ jacobiTheta_two_add z

lemma A_T (z : ℂ) : A (z+1) = B z := rfl

lemma B_T (z : ℂ) : B (z+1) = A z := by
  rw [B, add_assoc, one_add_one_eq_two, theta_periodic, A]

lemma C_T (z : ℂ) : C (z+1) = -C z := by
  have : H (z+1) = H z :=
    tsum_congr fun n => exp_trick _ _ n (by ring)
  simp [C, this, q, mul_add, exp_add]

lemma phi_theta_S (z : ℂ) :
    phi 1 z * jacobiTheta (S z) = jacobiTheta z := by
  rw [jacobiTheta_eq_jacobiTheta₂ z, jacobiTheta₂_functional_equation]
  simp [S, phi, jacobiTheta_eq_jacobiTheta₂, neg_div, cpow_neg]

private lemma phi_four (z : ℂ) : phi 1 z ^ 4 = (-(z^2))⁻¹ := by
  rw [phi, neg_div, cpow_neg, inv_pow, ← cpow_mul_nat]
  norm_num [mul_pow]

lemma A_S (hz : 0 < z.im) : A (S z) = -(z^2) * A z := by
  have := upper_ne hz
  unfold A
  rw [← phi_theta_S z, mul_pow, phi_four]
  field_simp

lemma B_S (hz : 0 < z.im) : B (S z) = -(z^2) * C z := by
  have := upper_ne hz
  have e : H z = phi 1 z * (q (z/4))⁻¹ * jacobiTheta (S z + 1) := by
    rw [H, jacobiTheta₂_functional_equation, theta_shift,
      show z / 2 / z = 1/2 by field_simp,
      show -π * I * (z/2)^2 / z = -(π * I * (z/4)) by field_simp; ring]
    simp [q, S, phi, neg_div, cpow_neg, exp_neg]
  have eq : q (z/4)^4 = q z := by
    unfold q; rw [← exp_nat_mul]; congr 1; push_cast; ring
  rw [B, C, e, mul_pow, mul_pow, phi_four, inv_pow, eq]
  have := q_ne z
  field_simp

lemma C_S (hz : 0 < z.im) : C (S z) = -(z^2) * B z := by
  have h := B_S (im_S_pos hz)
  rw [S_S] at h
  rw [h, ← mul_assoc]
  have := upper_ne hz
  unfold S
  field_simp

lemma analytic_theta (hz : 0 < z.im) : AnalyticAt ℂ jacobiTheta z :=
  analyticAt_iff_eventually_differentiableAt.mpr <|
    (eventually_upper hz).mono fun _ h => differentiableAt_jacobiTheta h

lemma analytic_A (hz : 0 < z.im) : AnalyticAt ℂ A z :=
  (analytic_theta hz).pow _

lemma analytic_B (hz : 0 < z.im) : AnalyticAt ℂ B z :=
  (analytic_A (up_t hz)).comp (f := fun x => x+1) (analyticAt_id.add analyticAt_const)

lemma analytic_C (hz : 0 < z.im) : AnalyticAt ℂ C z := by
  have h : AnalyticAt ℂ (fun x => -((S x)^2) * B (S x)) z :=
    ((analyticAt_S hz).pow _).neg.mul ((analytic_B (im_S_pos hz)).comp (analyticAt_S hz))
  apply h.congr
  filter_upwards [eventually_upper hz] with x hx
  rw [← C_S (im_S_pos hx), S_S]

private def cost (z : ℂ) : ℝ := 2 / (1 - ‖q z‖) * ‖q z‖

private lemma cost_theta (hz : 0 < z.im) : ‖jacobiTheta z - 1‖ ≤ cost z := by
  rw [cost, norm_q]
  exact norm_jacobiTheta_sub_one_le hz

private lemma cost_H (hz : 0 < z.im) : ‖H z - 2‖ ≤ cost z := by
  have h : HasSum (fun n : ℕ => 2 * q z ^ (n*(n+1))) (H z) := by
    refine (hasSum_jacobiTheta₂_term (z/2) hz).nat_add_neg_add_one.congr_fun fun n => ?_
    rw [q, ← exp_nat_mul, two_mul]
    unfold jacobiTheta₂_term
    push_cast
    ring_nf
  replace h := (hasSum_nat_add_iff' 1).mpr h
  simp at h
  have lt := q_lt hz
  have hs := ((hasSum_geometric_of_lt_one (norm_nonneg _) lt).mul_left (2 : ℝ)).mul_right ‖q z‖
  rw [cost, div_eq_mul_inv]
  refine h.norm_le_of_bounded hs fun n => ?_
  rw [norm_mul, norm_pow, Complex.norm_two, mul_assoc, ← pow_succ]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (norm_nonneg _) lt.le (by rw [Nat.mul_succ]; omega)) zero_le_two

private lemma cost_low (hz : 3/4 ≤ z.im) : cost z < 1 := by
  have h : ‖q z‖ < 1 / 3 := by
    rw [norm_q, neg_mul, Real.exp_neg, ← one_div]
    apply one_div_lt_one_div_of_lt (by norm_num)
    apply lt_of_lt_of_le _ (Real.add_one_le_exp _)
    nlinarith [Real.pi_gt_three]
  rw [cost, div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
  linarith

private lemma tendsto_cost : Tendsto cost atI (𝓝 0) := by
  have h := tendsto_q.norm
  rw [norm_zero] at h
  simpa using! ((tendsto_const_nhds (x := (2:ℝ))).div (h.const_sub 1) (by simp)).mul h

lemma tendsto_theta : Tendsto jacobiTheta atI (𝓝 1) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero' (.of_forall fun _ => norm_nonneg _) _ tendsto_cost
  exact eventually_atI.mono fun _ h => cost_theta h

lemma tendsto_H : Tendsto H atI (𝓝 2) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero' (.of_forall fun _ => norm_nonneg _) _ tendsto_cost
  exact eventually_atI.mono fun _ h => cost_H h

lemma tendsto_A : Tendsto A atI (𝓝 1) := by
  simpa using! tendsto_theta.pow 4

lemma tendsto_B : Tendsto B atI (𝓝 1) := by
  have h : Tendsto (fun z : ℂ => z+1) atI atI := by
    simpa [atI, tendsto_comap_iff, Function.comp_def] using
      (tendsto_comap : Tendsto im atI atTop)
  exact tendsto_A.comp h

lemma tendsto_C : Tendsto C atI (𝓝 0) := by
  simpa using! tendsto_q.mul (tendsto_H.pow 4)

lemma tendsto_C_div_q : Tendsto (fun z => C z / q z) atI (𝓝 16) := by
  have := tendsto_H.pow 4
  norm_num at this
  simpa [C, q_ne]

/-- For propagating assertions from one modular region. -/
lemma reduce_one {P : ℂ → Prop}
    (T : ∀ z : ℂ, 0 < z.im → (P (z+1) ↔ P z))
    (hS : ∀ z : ℂ, 0 < z.im → P (S z) → P z)
    (high : ∀ z : ℂ, |z.re| ≤ 1/2 → 3/4 ≤ z.im → P z)
    (hz : 0 < z.im) : P z := by
  have per : Function.Periodic (fun x : ℂ => 0 < x.im ∧ P x) 1 := by
    intro x; simp +contextual [T]
  induction d : depth z using Nat.strong_induction_on generalizing z with
  | h n ih =>
    let k := -round z.re
    let x := z + k * 1
    have hx : 0 < x.im := by simpa [x]
    have hr : |x.re| ≤ 1/2 := by simpa [x, k, ← sub_eq_add_neg] using abs_sub_round z.re
    suffices P x from ((per.int_mul k z).mp ⟨hx, this⟩).2
    rcases le_or_gt (3/4) x.im with hi|hi
    · exact high _ hr hi
    refine hS _ hx (ih _ ?_ (im_S_pos hx) rfl)
    rw [← d, ← depth_periodic_one.int_mul k z]
    apply depth_S_lt hx
    have e := Complex.sq_norm x
    rw [normSq_apply] at e
    rw [abs_le] at hr
    nlinarith only [hr.1, hr.2, hx, hi, e]

private lemma nz (hz : 0 < z.im) : A z ≠ 0 ∧ B z ≠ 0 ∧ C z ≠ 0 := by
  revert z
  refine fun {z} hz => reduce_one (P := fun z => A z ≠ 0 ∧ B z ≠ 0 ∧ C z ≠ 0) ?_ ?_ ?_ hz
  · simp [A_T, B_T, C_T, and_left_comm]
  · intro w hw
    simp [A_S hw, B_S hw, C_S hw, upper_ne hw]
    tauto
  · have h (w : ℂ) (hw : 3/4 ≤ w.im) : A w ≠ 0 := by
      refine pow_ne_zero _ fun h => ?_
      simpa [h] using (cost_theta (by linarith)).trans_lt (cost_low hw)
    intro w _ hw
    refine ⟨h w hw, h (w+1) (by simpa), mul_ne_zero (q_ne _) (pow_ne_zero _ ?_)⟩
    intro he
    have := (cost_H (by linarith)).trans_lt (cost_low hw)
    norm_num [he] at this

lemma A_ne (hz : 0 < z.im) : A z ≠ 0 := (nz hz).1
lemma B_ne (hz : 0 < z.im) : B z ≠ 0 := (nz hz).2.1
lemma C_ne (hz : 0 < z.im) : C z ≠ 0 := (nz hz).2.2

lemma theta_ne (hz : 0 < z.im) : jacobiTheta z ≠ 0 := by
  simpa [A] using A_ne hz

/-- A holomorphic invariant with limit at infinity is constant. -/
lemma constant {f : ℂ → ℂ} {a : ℂ}
    (hf : ∀ z : ℂ, 0 < z.im → AnalyticAt ℂ f z)
    (T : ∀ z : ℂ, 0 < z.im → f (z+1) = f z)
    (hS : ∀ z : ℂ, 0 < z.im → f (S z) = f z)
    (lim : Tendsto f atI (𝓝 a)) (hz : 0 < z.im) : f z = a := by
  by_contra hn
  let U := {x : ℂ | 0 < x.im}
  have hd : DifferentiableOn ℂ (fun x => f x - a) U :=
    fun x hx => ((hf x hx).differentiableAt.sub_const a).differentiableWithinAt
  have low : ∀ᶠ x in atI, ‖f x - a‖ < ‖f z - a‖ :=
    (tendsto_iff_norm_sub_tendsto_zero.mp lim).eventually
      (gt_mem_nhds (norm_pos_iff.mpr (sub_ne_zero.mpr hn)))
  obtain ⟨b, hb⟩ := eventually_atTop.mp (eventually_comap.mp low)
  let K := insert z (Icc (-(1/2)) (1/2) ×ℂ Icc (3/4) b)
  have hK : IsCompact K := (isCompact_Icc.reProdIm isCompact_Icc).insert _
  have sub : K ⊆ U :=
    insert_subset_iff.mpr ⟨hz, fun _ h => lt_of_lt_of_le (by norm_num) h.2.1⟩
  obtain ⟨w, hw, h⟩ := hK.exists_isMaxOn (insert_nonempty ..)
    ((hd.mono sub).continuousOn.norm)
  have hzw : ‖f z - a‖ ≤ ‖f w - a‖ := h (mem_insert _ _)
  have hm : IsMaxOn (fun x => ‖f x - a‖) U w := by
    refine fun _ hx => reduce_one (P := fun x => ‖f x - a‖ ≤ ‖f w - a‖) ?_ ?_ ?_ hx
    · intro x hx; rw [T x hx]
    · intro x hx; rw [hS x hx]; exact id
    · intro x hr hi
      rcases le_total x.im b with hxb|hxb
      · exact h (mem_insert_of_mem _ ⟨abs_le.mp hr, hi, hxb⟩)
      · exact (hb _ hxb x rfl).le.trans hzw
  have he := norm_eqOn_of_isPreconnected_of_isMaxOn (convex_halfSpace_im_gt _).isPreconnected
    (isOpen_lt continuous_const continuous_im) hd (sub hw) hm
  let x : ℂ := ⟨0, max b 1⟩
  have ex : ‖f x - a‖ = ‖f w - a‖ := he (zero_lt_one.trans_le (le_max_right b _))
  exact (hb _ (le_max_left _ _) x rfl).not_ge (ex ▸ hzw)

end ModularBuild
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.BRS
