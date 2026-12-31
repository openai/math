module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Spectrum
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.PackingDefs
public import Mathlib.Analysis.Convolution
import OAI.NumberTheory.Langlands.ArithmeticIntersections.PulseFT
import OAI.Analysis.Langlands.LaplaceConvolution

/-!
# The fixed short test B_* (P1 modes:cost)

Construct the 24-fold convolution and prove the basic estimates.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Complex MeasureTheory
open scoped Real

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Analysis.Langlands

open scoped Convolution
open Set Filter

local notation "M" => ContinuousLinearMap.mul ℝ ℝ

/-- The (n + 1)-fold convolution of the pulse. -/
def pulsePow (r u : ℝ) : ℕ → ℝ → ℝ
  | 0 => pulse r u
  | n + 1 => pulsePow r u n ⋆[M] pulse r u

/-- The smoothing function `B_*` of P1 modes:cost. -/
def pulseStar : ℝ → ℝ := pulsePow 1 (1 / 100) 23

variable (r u : ℝ)

lemma pulsePow_nonneg (n : ℕ) (x : ℝ) : 0 ≤ pulsePow r u n x := by
  induction n generalizing x with
  | zero => exact pulse_nonneg ..
  | succ n ih => exact integral_nonneg fun y => mul_nonneg (ih y) (pulse_nonneg ..)

lemma pulsePow_integrable (n : ℕ) : Integrable (pulsePow r u n) := by
  induction n with
  | zero => exact pulse_integrable ..
  | succ n ih => exact ih.integrable_convolution M (pulse_integrable ..)

lemma pulsePow_support (n : ℕ) :
    Function.support (pulsePow r u n) ⊆ Icc 0 ((n + 1 : ℝ) * u) := by
  induction n with
  | zero => simpa [pulsePow] using pulse_support r u
  | succ n ih =>
    rw [pulsePow]
    intro x hx
    obtain ⟨y, hy, z, hz, rfl⟩ := support_convolution_subset M hx
    obtain ⟨hy₁, hy₂⟩ := ih hy
    obtain ⟨hz₁, hz₂⟩ := pulse_support r u hz
    constructor
    · exact add_nonneg hy₁ hz₁
    · push_cast
      linarith

lemma pulse_continuousAt {x : ℝ} (hx : x ≠ 0) (hux : x ≠ u) :
    ContinuousAt (pulse r u) x := by
  by_cases h : x ∈ Icc 0 u
  · refine ContinuousAt.congr (f := fun x => Real.exp (r * x)) (by fun_prop) ?_
    filter_upwards [Icc_mem_nhds (lt_of_le_of_ne h.1 (Ne.symm hx)) (lt_of_le_of_ne h.2 hux)]
      with x h using (indicator_of_mem h (fun x => Real.exp (r * x))).symm
  · refine ContinuousAt.congr (f := fun _ => 0) (by fun_prop) ?_
    filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds h] with x h using
      (indicator_of_notMem h (fun x => Real.exp (r * x))).symm

lemma pulsePow_continuous {n : ℕ} (hn : 0 < n) : Continuous (pulsePow r u n) := by
  cases n with
  | zero => cases hn
  | succ n =>
    refine continuous_iff_continuousAt.mpr fun x => ?_
    have hi := pulsePow_integrable r u n
    change ContinuousAt (fun x => ∫ y, pulsePow r u n y * pulse r u (x - y)) x
    refine continuousAt_of_dominated ?_ ?_
      (hi.norm.mul_const (Real.exp (|r| * u))) ?_
    · exact Eventually.of_forall fun _ => hi.1.mul
        ((pulse_measurable r u).comp (measurable_const.sub measurable_id)).aestronglyMeasurable
    · refine Eventually.of_forall fun _ => Eventually.of_forall fun _ => ?_
      rw [norm_mul]
      gcongr
      exact pulse_bound ..
    · filter_upwards [volume.ae_ne x, volume.ae_ne (x - u)] with y hy hy'
      have h : ContinuousAt (pulse r u) (x - y) :=
        pulse_continuousAt r u (sub_ne_zero.mpr (Ne.symm hy)) (fun h => hy' (by linarith))
      exact continuousAt_const.mul (h.comp (f := fun x => x - y) (by fun_prop))

lemma angFT_pulsePow (n : ℕ) (t : ℝ) :
    angFT (fun x => (pulsePow r u n x : ℂ)) t =
      angFT (fun x => (pulse r u x : ℂ)) t ^ (n + 1) := by
  induction n with
  | zero => simp [pulsePow]
  | succ n ih =>
    rw [pow_succ, ← ih, ← angFT_mul_convolution]
    case hf => exact (pulsePow_integrable r u n).ofReal
    case hg => exact (pulse_integrable r u).ofReal
    congr 1
    funext x
    simp [pulsePow, convolution_def, ← integral_complex_ofReal]

lemma pulseStar_nonneg (x : ℝ) : 0 ≤ pulseStar x := pulsePow_nonneg ..

lemma pulseStar_continuous : Continuous pulseStar :=
  pulsePow_continuous 1 (1 / 100) (show 0 < 23 by decide)

lemma pulseStar_tsupport : tsupport pulseStar ⊆ Icc 0 0.24 := by
  apply closure_minimal _ isClosed_Icc
  rw [show (0.24 : ℝ) = (((23 : ℕ) : ℝ) + 1) * (1 / 100) by norm_num]
  exact pulsePow_support ..

lemma pulseStar_hasCompactSupport : HasCompactSupport pulseStar :=
  isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) pulseStar_tsupport

lemma pulseStar_integrable : Integrable pulseStar := pulsePow_integrable ..

lemma angFT_pulseStar (t : ℝ) : angFT (fun x => (pulseStar x : ℂ)) t =
    angFT (fun x => (pulse 1 (1 / 100) x : ℂ)) t ^ 24 :=
  angFT_pulsePow 1 (1 / 100) 23 t

lemma angFT_pulseStar_ne_zero (t : ℝ) :
    angFT (fun x => (pulseStar x : ℂ)) t ≠ 0 := by
  rw [angFT_pulseStar]
  apply pow_ne_zero
  intro h
  have hp := pulsePower_pos zero_lt_one (show (0 : ℝ) < 1 / 100 by norm_num) t
  rw [pulsePower, h, norm_zero] at hp
  norm_num at hp

lemma angFT_pulseStar_decay :
    ∃ C > 0, ∀ t : ℝ, ‖angFT (fun x => (pulseStar x : ℂ)) t‖ ≤ C / (1 + |t|) ^ 24 := by
  obtain ⟨K, hk, h⟩ := pulsePower_upper zero_lt_one (show (0 : ℝ) < 1 / 100 by norm_num)
  refine ⟨(2 * K) ^ 12, by positivity, fun t => ?_⟩
  rw [angFT_pulseStar, norm_pow, show 24 = 2 * 12 from rfl, pow_mul, pow_mul (1 + |t|),
    ← div_pow]
  apply pow_le_pow_left₀ (sq_nonneg _)
  rw [le_div_iff₀' (by positivity)]
  change (1 + |t|) ^ 2 * pulsePower 1 (1 / 100) t ≤ _
  calc
    _ ≤ 2 * (1 + t ^ 2) * pulsePower 1 (1 / 100) t := by
      apply mul_le_mul_of_nonneg_right _ (pulsePower_nonneg ..)
      linarith [sq_nonneg (1 - |t|), sq_abs t]
    _ ≤ _ := by rw [mul_assoc]; gcongr; exact h t

lemma pulseStar_shortTest : ShortTest pulseStar where
  nonneg := pulseStar_nonneg
  measurable := pulseStar_continuous.measurable
  compact := pulseStar_hasCompactSupport
  short := by
    apply lt_of_le_of_lt (Metric.diam_mono pulseStar_tsupport isCompact_Icc.isBounded)
    rw [Real.diam_Icc (by norm_num)]
    apply lt_of_lt_of_le _ (Real.one_sub_inv_le_log_of_pos (by norm_num))
    norm_num
  bdd := by
    obtain ⟨C, hC⟩ := pulseStar_hasCompactSupport.exists_bound_of_continuous pulseStar_continuous
    exact ⟨C, fun x => le_trans (le_abs_self _) (hC x)⟩
  decay := by
    obtain ⟨C, hC, h⟩ := angFT_pulseStar_decay
    refine ⟨C, fun t => (h t).trans ?_⟩
    gcongr
    exact le_self_pow₀ (le_add_of_nonneg_right (abs_nonneg _)) (by decide)

end OAI.NumberTheory.Langlands.ArithmeticIntersections
