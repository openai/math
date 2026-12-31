module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# The sine kernel on phases

We use this kernel to express `Price.r` by convolution (cf.
P4 `windows:measure`). `integral_sineTransform` extracts the total mass.
-/

@[expose] public section

noncomputable section

namespace OAI.Analysis.Langlands

open MeasureTheory Filter
open scoped Real

/-- `sin (π x)` on `[0,1]`, zero elsewhere. -/
def sineHat (x : ℝ) : ℝ := Real.sin (π * min (max 0 x) 1)

variable {x : ℝ}

lemma sineHat_of_mem (h : x ∈ Set.Icc 0 1) : sineHat x = Real.sin (π * x) := by
  rw [sineHat, max_eq_right h.1, min_eq_left h.2]

lemma sineHat_of_nonpos (h : x ≤ 0) : sineHat x = 0 := by
  rw [sineHat, max_eq_left h, min_eq_left zero_le_one, mul_zero, Real.sin_zero]

lemma sineHat_of_one_le (h : 1 ≤ x) : sineHat x = 0 := by
  rw [sineHat, min_eq_right (h.trans (le_max_right ..)), mul_one, Real.sin_pi]

lemma sineHat_of_notMem (h : x ∉ Set.Ioo 0 1) : sineHat x = 0 := by
  rcases le_or_gt x 0 with h₀ | h₀
  · exact sineHat_of_nonpos h₀
  · exact sineHat_of_one_le (le_of_not_gt (fun h₁ => h ⟨h₀, h₁⟩))

lemma sineHat_pos (h : x ∈ Set.Ioo 0 1) : 0 < sineHat x := by
  rw [sineHat_of_mem (Set.Ioo_subset_Icc_self h)]
  exact Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos h.1)
    (mul_lt_of_lt_one_right Real.pi_pos h.2)

lemma sineHat_nonneg (x : ℝ) : 0 ≤ sineHat x := by
  by_cases h : x ∈ Set.Ioo 0 1
  · exact (sineHat_pos h).le
  · exact (sineHat_of_notMem h).ge

lemma sineHat_le_one (x : ℝ) : sineHat x ≤ 1 := Real.sin_le_one _

lemma sineHat_eq_zero_iff : sineHat x = 0 ↔ x ∉ Set.Ioo 0 1 :=
  ⟨fun h h' => (sineHat_pos h').ne' h, sineHat_of_notMem⟩

lemma support_sineHat : Function.support sineHat = Set.Ioo 0 1 := by
  ext
  rw [Function.mem_support, ne_eq, sineHat_eq_zero_iff, not_not]

lemma hasCompactSupport_sineHat : HasCompactSupport sineHat :=
  .of_support_subset_isCompact isCompact_Icc (support_sineHat ▸ Set.Ioo_subset_Icc_self)

lemma abs_sineHat_sub_sineHat_le (x y : ℝ) : |sineHat x - sineHat y| ≤ π * |x - y| := by
  refine (Real.abs_sin_sub_sin_le ..).trans ?_
  rw [← mul_sub, abs_mul, abs_of_pos Real.pi_pos]
  apply mul_le_mul_of_nonneg_left _ Real.pi_pos.le
  refine (abs_min_sub_min_le_max ..).trans (max_le ?_ ?_)
  · refine (abs_max_sub_max_le_max ..).trans (max_le ?_ le_rfl)
    rw [sub_self, abs_zero]
    exact abs_nonneg _
  · rw [sub_self, abs_zero]
    exact abs_nonneg _

@[fun_prop] lemma continuous_sineHat : Continuous sineHat := by unfold sineHat; fun_prop

lemma integral_sineHat : ∫ x, sineHat x = 2 / π := calc
  _ = ∫ x in Set.Ioc (0 : ℝ) 1, sineHat x :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun _ hx =>
      sineHat_of_notMem (fun hx' => hx (Set.Ioo_subset_Ioc_self hx'))).symm
  _ = ∫ x in (0 : ℝ)..1, Real.sin (π * x) := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    exact setIntegral_congr_fun measurableSet_Ioc (fun _ hx =>
      sineHat_of_mem (Set.Ioc_subset_Icc_self hx))
  _ = 2 / π := by
    rw [intervalIntegral.integral_comp_mul_left Real.sin Real.pi_pos.ne', integral_sin,
      mul_zero, mul_one, Real.cos_zero, Real.cos_pi, smul_eq_mul]
    ring

/-- Sliding sine test on measures. -/
def sineTransform (μ : Measure ℝ) (p : ℝ) : ℝ := ∫ x, sineHat (x - p) ∂μ

variable (μ : Measure ℝ) [IsFiniteMeasure μ]

omit [IsFiniteMeasure μ] in
lemma sineTransform_nonneg (p : ℝ) : 0 ≤ sineTransform μ p :=
  integral_nonneg (fun _ => sineHat_nonneg _)

lemma integrable_sineHat_sub (p : ℝ) : Integrable (fun x => sineHat (x - p)) μ :=
  .of_bound (by fun_prop) 1 <| .of_forall fun _ => by
    rw [Real.norm_eq_abs, abs_of_nonneg (sineHat_nonneg _)]
    exact sineHat_le_one _

lemma sineTransform_le (p : ℝ) : sineTransform μ p ≤ μ.real Set.univ := calc
  _ ≤ ∫ _, (1 : ℝ) ∂μ :=
    integral_mono (integrable_sineHat_sub ..) (integrable_const _) (fun _ => sineHat_le_one _)
  _ = _ := by rw [integral_const, smul_eq_mul, mul_one]

lemma sineTransform_add (ν : Measure ℝ) [IsFiniteMeasure ν] (p : ℝ) :
    sineTransform (μ + ν) p = sineTransform μ p + sineTransform ν p :=
  integral_add_measure (integrable_sineHat_sub ..) (integrable_sineHat_sub ..)

lemma sineTransform_eq_zero_iff (p : ℝ) :
    sineTransform μ p = 0 ↔ ∀ᵐ x ∂μ, x ∉ Set.Ioo p (p + 1) := by
  rw [sineTransform, integral_eq_zero_iff_of_nonneg (fun _ => sineHat_nonneg _)
    (integrable_sineHat_sub ..)]
  apply eventually_congr (.of_forall fun _ => ?_)
  rw [Pi.zero_apply, sineHat_eq_zero_iff, Set.mem_Ioo, Set.mem_Ioo, sub_pos, sub_lt_iff_lt_add']

lemma abs_sineTransform_sub_le (p q : ℝ) :
    |sineTransform μ p - sineTransform μ q| ≤ π * |p - q| * μ.real Set.univ := by
  unfold sineTransform
  rw [← integral_sub (integrable_sineHat_sub ..) (integrable_sineHat_sub ..)]
  rw [← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le_const
  exact .of_forall fun x => (abs_sineHat_sub_sineHat_le _ _).trans_eq (by
    rw [sub_sub_sub_cancel_left, abs_sub_comm])

@[fun_prop] lemma continuous_sineTransform : Continuous (sineTransform μ) := by
  let K : NNReal := ⟨π * μ.real Set.univ, mul_nonneg Real.pi_pos.le measureReal_nonneg⟩
  apply LipschitzWith.continuous (K := K)
  exact .of_dist_le_mul fun p q => (abs_sineTransform_sub_le μ p q).trans_eq
    (mul_right_comm ..)

private lemma integrable_exp_mul_sineHat (t : ℝ) :
    Integrable (fun x => Real.exp (t * x) * sineHat x) :=
  (show Continuous _ from by fun_prop).integrable_of_hasCompactSupport
    hasCompactSupport_sineHat.mul_left

lemma integral_exp_mul_sineHat_pos (t : ℝ) :
    0 < ∫ x, Real.exp (t * x) * sineHat x :=
  integral_pos_of_integrable_nonneg_nonzero (by fun_prop) (integrable_exp_mul_sineHat _)
    (fun _ => mul_nonneg (Real.exp_pos _).le (sineHat_nonneg _)) (x := 1 / 2)
    (mul_pos (Real.exp_pos _) (sineHat_pos ⟨by norm_num, by norm_num⟩)).ne'

lemma integral_exp_mul_sineTransform {t : ℝ} (ht : Integrable (fun x => Real.exp (t * x)) μ) :
    Integrable (fun p => Real.exp (t * p) * sineTransform μ p) ∧
    ∫ p, Real.exp (t * p) * sineTransform μ p =
      (∫ x, Real.exp (t * x) ∂μ) * (∫ x, Real.exp (-t * x) * sineHat x) := by
  let k := fun x => Real.exp (-t * x) * sineHat x
  let f := fun p x => Real.exp (t * p) * sineHat (x - p)
  have hf (p x : ℝ) : f p x = Real.exp (t * x) * k (x - p) := by
    unfold f k
    rw [← mul_assoc, ← Real.exp_add, show t * x + -t * (x - p) = t * p by ring]
  have row (x : ℝ) : ∫ p, f p x = Real.exp (t * x) * (∫ y, k y) := by
    simp_rw [hf, integral_const_mul, integral_sub_left_eq_self]
  have hi : Integrable (Function.uncurry f) (volume.prod μ) := by
    rw [integrable_prod_iff' (by unfold f Function.uncurry; fun_prop)]
    constructor
    · refine .of_forall fun x => ?_
      simp_rw [Function.uncurry, hf]
      exact ((integrable_comp_sub_left ..).2 (integrable_exp_mul_sineHat _)).const_mul _
    · have hnorm (p x : ℝ) : ‖f p x‖ = f p x :=
        Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (sineHat_nonneg _))
      simp_rw [Function.uncurry, hnorm, row]
      exact ht.mul_const _
  have col (p : ℝ) : Real.exp (t * p) * sineTransform μ p = ∫ x, f p x ∂μ :=
    (integral_const_mul ..).symm
  simp_rw [col]
  refine ⟨hi.integral_prod_left, ?_⟩
  rw [integral_integral_swap hi]
  simp_rw [row, integral_mul_const]
  rfl

lemma integrable_sineTransform : Integrable (sineTransform μ) := by
  simpa only [zero_mul, Real.exp_zero, one_mul] using
    (integral_exp_mul_sineTransform μ (t := 0) (by simp)).1

lemma integral_sineTransform :
    ∫ p, sineTransform μ p = 2 / π * μ.real Set.univ := by
  rw [mul_comm]
  simpa only [neg_zero, zero_mul, Real.exp_zero, one_mul, integral_sineHat, integral_const,
    smul_eq_mul, mul_one] using (integral_exp_mul_sineTransform μ (t := 0) (by simp)).2

end OAI.Analysis.Langlands
