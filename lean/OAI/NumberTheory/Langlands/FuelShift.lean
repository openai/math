module

public import OAI.NumberTheory.Langlands.FuelAlgebra
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Data.EReal.Basic
import OAI.NumberTheory.Langlands.ERealIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Group.LIntegral

/-!
Fuel under translation, via a signed baseline pulse.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open Langlands

open _root_.MeasureTheory Set
open scoped ENNReal

/-- Baseline difference for a single slope test s,
degree increment d and rank increment r. -/
def fuelPulse (s d r t : ℝ) : ℝ :=
  (if t ≤ s then d - t * r else 0) - (if t ≤ 0 then d - t * r else 0)

theorem fuelPulse_eq (s d r : ℝ) :
    fuelPulse s d r =
    (Ioc 0 s).indicator (fun t => d - t * r) - (Ioc s 0).indicator (fun t => d - t * r) := by
  ext t
  by_cases h : t ≤ s <;> by_cases h' : t ≤ 0 <;>
    simp [fuelPulse, indicator, h, h', ← not_le]

theorem measurable_fuelPulse (s d r : ℝ) : Measurable (fuelPulse s d r) := by
  rw [fuelPulse_eq]
  fun_prop (disch := measurability)

private theorem intPulseOn (a b d r : ℝ) :
    Integrable ((Ioc a b).indicator (fun t => d - t * r)) :=
  (integrable_indicator_iff measurableSet_Ioc).mpr <|
    (show Continuous _ by fun_prop).integrableOn_Icc.mono_set Ioc_subset_Icc_self

theorem integrable_fuelPulse (s d r : ℝ) : Integrable (fuelPulse s d r) := by
  rw [fuelPulse_eq]
  exact (intPulseOn ..).sub (intPulseOn ..)

theorem integral_fuelPulse (s d r : ℝ) :
    2 * (∫ t, fuelPulse s d r t)
      = 2 * s * d - s ^ 2 * r := by
  simp_rw [fuelPulse_eq, Pi.sub_apply]
  rw [integral_sub (intPulseOn ..) (intPulseOn ..), integral_indicator measurableSet_Ioc,
    integral_indicator measurableSet_Ioc]
  change 2 * (∫ t in 0..s, d - t*r) = _
  have h := intervalIntegral.integral_comp_sub_left (a := 0) (b := s)
    (fun t => d - t*r) s
  rw [sub_self, sub_zero] at h
  rw [two_mul]
  nth_rw 1 [← h]
  rw [← intervalIntegral.integral_add]
  · simp_rw [show ∀ t : ℝ, d - (s-t) * r + (d - t * r) = 2*d - s*r from fun t => by ring]
    rw [intervalIntegral.integral_const, smul_eq_mul]
    ring
  all_goals exact (show Continuous _ by fun_prop).intervalIntegrable ..

private theorem eIntegral_real_nonneg {f : ℝ → ℝ} (h : ∀ t, 0 ≤ f t) :
    eIntegral volume (fun t => (f t : EReal)) = ↑(∫⁻ t, ENNReal.ofReal (f t)) := by
  have h' (t) : (-(f t : EReal)).toENNReal = 0 := by simp [h]
  simp only [eIntegral, h', lintegral_zero, EReal.coe_ennreal_zero, sub_zero]
  simp

variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]
variable {p : L → Prop} {d : L → ℝ}

theorem IsRaw.fuel_eq_add (h : IsRaw p d) {f g : ℝ → ℝ} (hf : Integrable f)
    (hg : Measurable g) (hg0 : ∀ t, 0 ≤ g t)
    (he : ∀ t, fuelKernel p d t = f t + g t) :
    (fuel p d : EReal) =
      (↑(2 * ∫ t, f t : ℝ) : EReal) + ↑(2 * ∫⁻ t, ENNReal.ofReal (g t) : ℝ≥0∞) := by
  have hg' : LowerIntegrable (fun t => (g t : EReal)) := by
    have h' (t) : (-(g t : EReal)).toENNReal = 0 := by simp [hg0]
    exact ⟨hg.coe_real_ereal.aemeasurable,
      by simp only [h', lintegral_zero]; exact ENNReal.zero_lt_top⟩
  rw [fuel, two_mul, two_mul, two_mul, EReal.coe_add, EReal.coe_ennreal_add,
    EReal.coe_ennreal_add, add_add_add_comm (↑(∫ t, f t) : EReal),
    ← eIntegral_real_nonneg h.kernel_nonneg, ← eIntegral_real_nonneg hg0,
    ← eIntegral_coe hf, ← eIntegral_add_lower hf.lowerIntegrable hg']
  simp_rw [he, EReal.coe_add]

theorem IsRaw.shift (h : IsRaw p d) (s : ℝ) :
    IsRaw p (fun x => d x + s * rk x) := by
  refine h.of_le (by simp [h.zero]) (r := |s| * rk (⊤ : L)) (fun x _ => ?_)
  exact add_le_add_right (mul_le_mul (le_abs_self s) (rk_mono le_top) (rk_nonneg x)
    (abs_nonneg s)) _

theorem GoodRaw.shift (h : GoodRaw p d) (s : ℝ) :
    GoodRaw p (fun x => d x + s * rk x) where
  toIsRaw := h.toIsRaw.shift s
  sup := h.sup
  inf := h.inf
  supermod {x y} hx hy := by
    linarith [h.supermod hx hy, congrArg (s * ·) (rk_sup_add_rk_inf x y)]

omit [CutOK L] in
theorem rawProfit_shift (s t : ℝ) :
    rawProfit p (fun x => d x + s * rk x) t = rawProfit p d (t-s) := by
  unfold rawProfit
  exact iSup_congr (fun _ => by ring)

omit [CutOK L] in
theorem fuelKernel_shift (s t : ℝ) :
    fuelKernel p (fun x => d x + s * rk x) t =
      fuelPulse s (d ⊤ + s * rk (⊤ : L)) (rk (⊤ : L)) t + fuelKernel p d (t-s) := by
  simp only [fuelKernel, fuelPulse, rawProfit_shift, sub_nonpos]
  split_ifs <;> ring

theorem IsRaw.fuel_shift (h : IsRaw p d) (s : ℝ) :
    (fuel p (fun x => d x + s * rk x) : EReal) =
      (fuel p d : EReal) + ↑(2 * s * d ⊤ + s^2 * rk (⊤ : L) : ℝ) := by
  rw [(h.shift s).fuel_eq_add (integrable_fuelPulse s _ _)
    (g := fun t => fuelKernel p d (t-s))
    (h.measurable_kernel.comp (measurable_id.sub_const s))
    (fun t => h.kernel_nonneg _) (fuelKernel_shift s),
    integral_fuelPulse, lintegral_sub_right_eq_self
      (fun t => ENNReal.ofReal (fuelKernel p d t)) s,
    fuel, add_comm]
  congr 2
  ring

end OAI.NumberTheory.Langlands
