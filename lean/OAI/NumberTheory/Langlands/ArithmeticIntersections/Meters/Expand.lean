module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Reading the two-term expansion of a pair price

For Recovery and comparison.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

open Real MeasureTheory Filter
open scoped Topology

/-- A two-term expansion at infinity for the normalized multiplicative price. -/
def Expand (q : ℝ → ℝ) (m v : ℝ) : Prop :=
  Tendsto (fun J => J^2*(q J - 1 - m/J)) atTop (𝓝 (v/2))

namespace Expand

variable {q q' : ℝ → ℝ} {m m' v v' : ℝ}

lemma congr (h : Expand q m v) (he : q =ᶠ[atTop] q') : Expand q' m v := by
  apply Tendsto.congr' _ h
  filter_upwards [he] with J hJ; rw [hJ]

lemma first (h : Expand q m v) :
    Tendsto (fun J => J*(q J - 1)) atTop (𝓝 m) := by
  unfold Expand at h
  have hh := (h.div_atTop tendsto_id).add_const m
  rw [zero_add] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop 0] with J hJ
  rw [id_eq]; field_simp; ring

lemma value (h : Expand q m v) : Tendsto q atTop (𝓝 1) := by
  have hh := (h.first.div_atTop tendsto_id).add_const 1
  rw [zero_add] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop 0] with J hJ
  rw [id_eq]; field_simp; ring

lemma unique (h : Expand q m v) (h' : Expand q m' v') : m = m' ∧ v = v' := by
  obtain rfl := tendsto_nhds_unique h.first h'.first
  have : v/2 = v'/2 := tendsto_nhds_unique h h'
  exact ⟨rfl, by linarith⟩

lemma centered (h : Expand q 0 v) :
    Tendsto (fun J => J^2 * log (q J)) atTop (𝓝 (v/2)) := by
  have hi : Tendsto (fun J => J^2*(q J - 1)) atTop (𝓝 (v/2)) := by simpa [Expand] using h
  have lo := hi.div h.value one_ne_zero
  rw [div_one] at lo
  have hp := h.value.eventually (lt_mem_nhds zero_lt_one)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hi ?_ ?_
  · filter_upwards [hp] with J hJ
    simp only [Pi.div_apply]
    rw [mul_div_assoc, sub_div, div_self hJ.ne']
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    have := Real.log_le_sub_one_of_pos (one_div_pos.mpr hJ)
    rw [Real.log_div one_ne_zero hJ.ne', log_one] at this
    linarith
  · exact hp.mono fun _ hJ =>
      mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hJ) (sq_nonneg _)

lemma gaussian (v : ℝ) :
    Expand (fun J => exp (v/2 / J^2)) 0 v := by
  let x := fun J : ℝ => v/2 / J^2
  have hx : Tendsto x atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0))
  let z := fun J => exp (x J)
  have hi : Tendsto (fun J => v/2 * z J) atTop (𝓝 (v/2)) := by
    simpa only [z, Function.comp_apply, Real.exp_zero, mul_one] using (Real.continuous_exp.continuousAt.tendsto.comp hx).const_mul (v/2)
  unfold Expand
  simp only [zero_div, sub_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hi ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with J hJ
    rw [mul_comm, ← div_le_iff₀ (by positivity)]
    exact le_sub_iff_add_le.mpr (Real.add_one_le_exp _)
  · filter_upwards [eventually_gt_atTop 0] with J hJ
    have hh := Real.add_one_le_exp (-(x J))
    rw [Real.exp_neg, ← one_div, le_div_iff₀ (Real.exp_pos _)] at hh
    have : z J - 1 ≤ x J * z J := by unfold z; linarith
    change J^2*(z J - 1) ≤ _
    apply (mul_le_mul_of_nonneg_left this (sq_nonneg _)).trans
    rw [← mul_assoc, show J^2*x J = v/2 by unfold x; field_simp]

private lemma bound {K J x : ℝ} (hx : |x| ≤ K) (hJ : 0 < J) (hk : K ≤ J) :
    ‖J^2*(exp (x/J)-1-x/J)-x^2/2‖ ≤ K^3 / J := by
  have h1 : |x/J| ≤ 1 := by
    rw [abs_div, abs_of_pos hJ, div_le_one hJ]
    exact hx.trans hk
  have h := Real.exp_bound h1 (by decide : 0 < 3)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  rw [show J^2*(exp (x/J)-1-x/J)-x^2/2 =
      J^2*(exp (x/J) - (1 + x/J + (x/J)^2/2)) by field_simp; ring,
    norm_mul, Real.norm_of_nonneg (sq_nonneg _), Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left h (sq_nonneg J)).trans ?_
  rw [abs_div, abs_of_pos hJ]
  trans J^2*((K/J)^3*1)
  · have hk0 := (abs_nonneg _).trans hx
    gcongr; norm_num
  · field_simp; exact le_rfl

lemma compact_error (ν : Measure ℝ) [IsProbabilityMeasure ν] {K J : ℝ}
    (h : ∀ᵐ x ∂ν, |x| ≤ K) (hJ : 0 < J) (hk : K ≤ J) :
    dist (J^2*((∫ x, exp (x/J) ∂ν)-1-(∫ x, x ∂ν)/J)) ((∫ x, x^2 ∂ν)/2)
      ≤ K^3 / J := by
  have hi (f : ℝ → ℝ) (hf : Continuous f) : Integrable f ν := by
    obtain ⟨C,hC⟩ := (isCompact_Icc (a := -K) (b := K)).exists_bound_of_continuousOn hf.continuousOn
    exact Integrable.of_bound hf.aestronglyMeasurable C (h.mono fun _ hx => hC _ (abs_le.mp hx))
  have hh : ∀ᵐ x ∂ν, ‖J^2*(exp (x/J)-1-x/J)-x^2/2‖ ≤ K^3 / J :=
    h.mono fun _ hx => bound hx hJ hk
  have h' := norm_integral_le_of_norm_le_const hh
  rw [integral_sub, integral_const_mul, integral_sub, integral_sub, integral_div,
    integral_div, integral_const] at h'
  · rw [dist_eq_norm]; simpa using h'
  all_goals exact hi _ (by fun_prop)

lemma of_compact_error {K : ℝ}
    (h : ∀ᶠ J in atTop, dist (J^2*(q J - 1 - m/J)) (v/2) ≤ K^3 / J) : Expand q m v :=
  tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg)
    h (tendsto_const_nhds.div_atTop tendsto_id))

lemma compact (ν : Measure ℝ) [IsProbabilityMeasure ν] {K : ℝ}
    (h : ∀ᵐ x ∂ν, |x| ≤ K) :
    Expand (fun J => ∫ x, exp (x/J) ∂ν) (∫ x, x ∂ν) (∫ x, x^2 ∂ν) := by
  apply of_compact_error (K := K)
  filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop K] with J hJ hk
    using compact_error ν h hJ hk

end Expand

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
