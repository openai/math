module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.PackingDefs
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Elementary properties of the rectangular pulse and its autocorrelation
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Real Set MeasureTheory
open scoped NNReal

variable (r u : ℝ)


lemma pulse_nonneg (x : ℝ) : 0 ≤ pulse r u x :=
  indicator_nonneg (fun _ _ => (exp_pos _).le) _

lemma pulse_support : Function.support (pulse r u) ⊆ Icc 0 u :=
  support_indicator_subset

lemma pulse_hasCompactSupport : HasCompactSupport (pulse r u) :=
  .of_support_subset_isCompact isCompact_Icc (pulse_support r u)

@[fun_prop] lemma pulse_measurable : Measurable (pulse r u) :=
  (measurable_const.mul measurable_id').exp.indicator measurableSet_Icc

lemma pulse_bound (x : ℝ) : ‖pulse r u x‖ ≤ exp (|r| * u) := by
  rw [Real.norm_of_nonneg (pulse_nonneg r u x)]
  by_cases hx : x ∈ Icc 0 u
  · rw [pulse, indicator_of_mem hx, exp_le_exp]
    exact mul_le_mul (le_abs_self _) hx.2 hx.1 (abs_nonneg _)
  · exact le_of_eq_of_le (indicator_of_notMem hx _) (exp_pos _).le

lemma pulse_memLp (p : ENNReal) : MemLp (pulse r u) p := by
  rw [pulse, memLp_indicator_iff_restrict measurableSet_Icc]
  apply MemLp.of_bound (by fun_prop) (exp (|r| * u))
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  simpa only [pulse, indicator_of_mem hx] using pulse_bound r u x

lemma pulse_integrable : Integrable (pulse r u) :=
  memLp_one_iff_integrable.mp (pulse_memLp r u 1)

lemma pulseCorr_nonneg (x : ℝ) : 0 ≤ pulseCorr r u x :=
  integral_nonneg fun _ => mul_nonneg (pulse_nonneg ..) (pulse_nonneg ..)

lemma pulseCorr_neg (x : ℝ) : pulseCorr r u (-x) = pulseCorr r u x := by
  unfold pulseCorr
  rw [← integral_add_right_eq_self _ x]
  simp only [add_neg_cancel_right, mul_comm]


lemma pulseCorr_support : Function.support (pulseCorr r u) ⊆ Icc (-u) u := by
  intro s h
  contrapose! h
  rw [Function.notMem_support, pulseCorr]
  have hz (x : ℝ) : pulse r u x * pulse r u (x + s) = 0 := by
    by_contra hh
    obtain ⟨hx₀, hx⟩ := pulse_support r u (left_ne_zero_of_mul hh)
    obtain ⟨hy₀, hy⟩ := pulse_support r u (right_ne_zero_of_mul hh)
    exact h ⟨by linarith, by linarith⟩
  simp [hz]

lemma pulseCorr_hasCompactSupport : HasCompactSupport (pulseCorr r u) :=
  .of_support_subset_isCompact isCompact_Icc (pulseCorr_support r u)

private lemma pulseCorr_formula (x : ℝ) :
    pulseCorr r u x = exp (r * min |x| u) *
      ∫ y in (0:ℝ)..(u - min |x| u), exp (2 * r * y) := by
  have : pulseCorr r u x = pulseCorr r u |x| := by
    rcases abs_choice x with h|h
    · rw [h]
    · rw [h, pulseCorr_neg]
  rw [this]
  generalize hs' : |x| = s
  have hs : 0 ≤ s := hs' ▸ abs_nonneg _
  rcases lt_or_ge u s with hus | hus
  · rw [min_eq_right hus.le, sub_self, intervalIntegral.integral_same, mul_zero]
    exact not_not.mp fun h => hus.not_ge (pulseCorr_support r u h).2
  rw [min_eq_left hus, intervalIntegral.integral_of_le (sub_nonneg.mpr hus),
    ← integral_Icc_eq_integral_Ioc, ← integral_const_mul,
    ← integral_indicator measurableSet_Icc]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun y => ?_
  by_cases hy : y ∈ Icc 0 (u-s)

  · have hy₁ : y ∈ Icc 0 u := ⟨hy.1, hy.2.trans (sub_le_self _ hs)⟩
    have hy₂ : y+s ∈ Icc 0 u := ⟨add_nonneg hy.1 hs, le_sub_iff_add_le.mp hy.2⟩
    simp only [pulse, indicator_of_mem hy₁, indicator_of_mem hy₂, indicator_of_mem hy,
      ← exp_add]
    congr 1
    ring
  · rw [indicator_of_notMem hy]
    by_contra hh
    exact hy ⟨(pulse_support r u (left_ne_zero_of_mul hh)).1, le_sub_iff_add_le.mpr
      (pulse_support r u (right_ne_zero_of_mul hh)).2⟩

lemma pulseCorr_lipschitz : ∃ C, LipschitzWith C (pulseCorr r u) := by
  let f (x : ℝ) := exp (2 * r * x)
  let G (s : ℝ) := ∫ y in (0 : ℝ)..s, f y
  let F (s : ℝ) := exp (r * s) * G (u-s)
  have hf : Continuous f := by unfold f; fun_prop
  have dG (s : ℝ) : HasDerivAt G (f s) s :=
    intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable ..)
      (hf.stronglyMeasurableAtFilter ..) hf.continuousAt
  have hG : ContDiff ℝ 1 G := contDiff_one_iff_deriv.mpr
    ⟨fun s => (dG s).differentiableAt, hf.congr (fun s => (dG s).deriv.symm)⟩
  have hF : ContDiff ℝ 1 F := by unfold F; fun_prop

  obtain ⟨C, hC⟩ := hF.contDiffOn.exists_lipschitzOnWith one_ne_zero
    (convex_Icc (min 0 u) u) isCompact_Icc
  have eq : pulseCorr r u = F ∘ (fun x => min |x| u) := funext (pulseCorr_formula r u)
  have hl : LipschitzWith 1 (fun x : ℝ => min |x| u) :=
    lipschitzWith_one_norm.min_const _
  rw [eq]
  exact ⟨_, lipschitzOnWith_univ.mp (hC.comp (lipschitzOnWith_univ.mpr hl) fun _ _ =>
    ⟨min_le_min (abs_nonneg _) le_rfl, min_le_right ..⟩)⟩

@[fun_prop] lemma pulseCorr_continuous : Continuous (pulseCorr r u) :=
  (pulseCorr_lipschitz r u).choose_spec.continuous

lemma pulseCorr_integrable : Integrable (pulseCorr r u) :=
  (pulseCorr_continuous ..).integrable_of_hasCompactSupport (pulseCorr_hasCompactSupport ..)

end OAI.NumberTheory.Langlands.ArithmeticIntersections
