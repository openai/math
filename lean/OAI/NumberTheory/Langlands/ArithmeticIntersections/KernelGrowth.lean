module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelDefs
public import OAI.NumberTheory.Langlands.UnitDefs
public import Mathlib.Analysis.Distribution.TemperateGrowth
import OAI.NumberTheory.Langlands.ArithmeticIntersections.SpectraKernel
import OAI.Analysis.Langlands.TransformMajorant
import OAI.Analysis.Langlands.AngularSchwartzTransform
import OAI.Analysis.Langlands.FourierBasic
import OAI.NumberTheory.Langlands.PolyDensity

/-!
# Unit interval bounds by the short-support test

Uniform principle: if `|r(T+·)|` is bounded by B times a fixed polynomial, then
the mass near T is O(B+|a|). Test a positive Fourier bump covering the interval,
with short support to miss all prime times.
-/

public section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Analysis.Langlands

open _root_.MeasureTheory Complex Set Filter
open scoped Real ContDiff

/-- Absolute unit growth principle with degree `n`. -/
lemma representsKernel_unit (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {S a b} {M : Measure ℝ} [M.HasTemperateGrowth] {r T B},
        RepresentsKernel S a b M r →
        (∀ t, |r (t + T)| ≤ B * (1 + |t|) ^ n) →
        M (Icc (T - 1) (T + 1)) ≤ ENNReal.ofReal (C * (|a| + B)) := by
  obtain ⟨f, fd, fc, fs, fp, fl⟩ := exists_angFT_bump (Real.log_pos (by norm_num : (1:ℝ) < 2))
  let p (t : ℝ) := (1 + |t|)^n
  let C₁ := 2 * π * ∫ t, ‖(poleDensity t : ℂ) * f t‖
  let C₂ := ∫ t, ‖angFT f t * (p t : ℂ)‖
  have hp : IsPolyDensity p := ((IsPolyDensity.const 1).add IsPolyDensity.norm).pow _
  refine ⟨max C₁ C₂, le_max_of_le_left (mul_nonneg (by positivity) (integral_nonneg fun _ => norm_nonneg _)), ?_⟩
  intro S a b M _ r T B hr hb
  let g (x : ℝ) := exp (I * (-T : ℝ) * x) • f x
  have gd : ContDiff ℝ ∞ g := ((contDiff_const.mul ofRealCLM.contDiff).cexp.smul fd)
  have gc : HasCompactSupport g := fc.smul_left (f := fun x : ℝ => exp (I * (-T : ℝ) * x))
  have gs : Function.support g ⊆ Ioo (-Real.log 2) (Real.log 2) := by
    intro x hx
    exact abs_lt.mp (fs x (by simpa [Function.mem_support, g] using hx))
  have gt t : angFT g t = angFT f (t-T) := (angFT_exp_smul f (-T) t).trans (by rw [sub_eq_add_neg])
  have gi : Integrable (angFT g) M := by
    rw [show angFT g = ⇑(angFTCLM (gc.toSchwartzMap gd)) from
      funext (fun t => (angFTCLM_apply (gc.toSchwartzMap gd) t).symm)]
    exact SchwartzMap.integrable _
  have gp t : 0 ≤ (angFT g t).re := by rw [gt]; exact (fp _).1
  have low : M (Icc (T-1) (T+1)) ≤ ENNReal.ofReal (∫ t, angFT g t ∂M).re := by
    change _ ≤ ENNReal.ofReal (RCLike.re (_ : ℂ))
    rw [← integral_re gi, ofReal_integral_eq_lintegral_ofReal gi.re (Eventually.of_forall gp)]
    rw [← lintegral_indicator_one measurableSet_Icc]
    refine lintegral_mono fun t => ?_
    rw [gt]
    by_cases h : t ∈ Icc (T-1) (T+1)
    · rw [indicator_of_mem h]
      simpa using ENNReal.ofReal_le_ofReal (fl (t-T)
        (abs_le.mpr ⟨by linarith [h.1], by linarith [h.2]⟩))
    · simp [h]
  refine low.trans (ENNReal.ofReal_le_ofReal ((re_le_norm _).trans ?_))
  rw [sub_eq_iff_eq_add.mp (hr g gd gc), timeKernel_short _ _ _ gs, mul_add]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left ..) (abs_nonneg _))
    have pg : ‖pole g‖ ≤ ∫ t, ‖(poleDensity t : ℂ) * f t‖ := by
      rw [pole_eq]
      simpa [g, norm_mul, norm_exp] using
        norm_integral_le_integral_norm (μ := volume) (fun t => (poleDensity t : ℂ) * g t)
    simp only [norm_mul, norm_ofNat, norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left pg (abs_nonneg a))
      (by positivity)).trans_eq (by unfold C₁; ring)
  · have B0 : 0 ≤ B := by simpa using (abs_nonneg _).trans (hb 0)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right ..) B0)
    rw [← integral_add_right_eq_self _ T, show C₂ * B = ∫ t, ‖angFT f t * (p t : ℂ)‖ * B by
      rw [integral_mul_const]]
    apply norm_integral_le_of_norm_le
    · simpa only [angFTCLM_apply] using!
        (hp.integrable_mul (μ := volume) (angFTCLM (fc.toSchwartzMap fd))).norm.mul_const B
    · filter_upwards with t
      simp only [gt, add_sub_cancel_right, norm_mul, norm_real, Real.norm_eq_abs,
        abs_of_nonneg (show 0 ≤ p t by unfold p; positivity)]
      exact (mul_le_mul_of_nonneg_left (hb t) (norm_nonneg _)).trans_eq (by unfold p; ring)

variable {S : Set Nat.Primes} {a : ℝ} {b : Nat.Primes × ℕ+ → ℂ}
  {M : Measure ℝ} [M.HasTemperateGrowth] {r : ℝ → ℝ}

lemma RepresentsKernel.poly_growth (h : RepresentsKernel S a b M r) {n : ℕ}
    (hg : ∃ C : ℝ, ∀ t, |r t| ≤ C * (1 + |t|) ^ n) :
    HasUnitBound M (fun t => (1 + |t|)^n) := by
  obtain ⟨C,hC⟩ := hg
  have C0 : 0 ≤ C := by simpa using (abs_nonneg _).trans (hC 0)
  obtain ⟨K,hK,bnd⟩ := representsKernel_unit n
  refine ⟨K * (|a| + C), by positivity, fun T => ?_⟩
  have bd t : |r (t+T)| ≤ (C * (1+|T|)^n) * (1+|t|)^n := by
    rw [mul_assoc, ← mul_pow]
    refine (hC _).trans ?_
    gcongr
    nlinarith [abs_add_le t T, abs_nonneg t, abs_nonneg T]
  refine (bnd h bd).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [mul_assoc, add_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add
    (le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ (by simp))) le_rfl) hK

lemma log_translate_le (t T : ℝ) :
    Real.log (2+|t+T|) ≤ 3 * Real.log (2+|T|) * (1+|t|) := by
  have T0 : Real.log 2 ≤ Real.log (2+|T|) :=
    Real.log_le_log (by norm_num) (by simp)
  have e : 2+|t+T| ≤ (1+|t|)*(2+|T|) := by
    nlinarith [abs_add_le t T, abs_nonneg t, abs_nonneg T]
  refine (Real.log_le_log (by positivity) e).trans ?_
  rw [Real.log_mul (by positivity) (by positivity)]
  nlinarith [Real.one_sub_inv_le_log_of_pos (show (0:ℝ) < 2 by norm_num), Real.log_le_sub_one_of_pos (show 0 < 1+|t| by positivity),
    abs_nonneg t]

lemma RepresentsKernel.growth (h : RepresentsKernel S a b M r)
    (hg : ∃ C : ℝ, ∀ t, |r t| ≤ C * Real.log (2+|t|)) :
    HasUnitBound M (fun t => Real.log (2+|t|)) := by
  obtain ⟨C,hC⟩ := hg
  have C0 : 0 ≤ C := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hC 0))
    (Real.log_pos (by norm_num))
  obtain ⟨K,hK,bnd⟩ := representsKernel_unit 1
  refine ⟨K * ((|a| + C) * 3), by positivity, fun T => ?_⟩
  have bd t : |r (t+T)| ≤ (C * (3 * Real.log (2+|T|))) * (1+|t|)^1 := by
    rw [pow_one, mul_assoc]
    exact (hC _).trans (mul_le_mul_of_nonneg_left (log_translate_le t T) C0)
  have T0 : 1 ≤ 3 * Real.log (2+|T|) := by
    have : Real.log 2 ≤ Real.log (2+|T|) := Real.log_le_log (by norm_num) (by simp)
    linarith [Real.one_sub_inv_le_log_of_pos (show (0:ℝ) < 2 by norm_num)]
  refine (bnd h bd).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [mul_assoc, mul_assoc (|a| + C), add_mul]
  exact mul_le_mul_of_nonneg_left
    (add_le_add (le_mul_of_one_le_right (abs_nonneg _) T0) le_rfl) hK

end OAI.NumberTheory.Langlands.ArithmeticIntersections
