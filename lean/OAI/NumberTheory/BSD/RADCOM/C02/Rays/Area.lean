module
public import OAI.NumberTheory.BSD.RADCOM.C02.Tape.Positive
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Area under the directed gaps: along shifts
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Rays

open Set MeasureTheory
open Tape PosLat

lemma tent_area (c : ℝ) :
    (∫ x in Ioi (0 : ℝ), (c - x)⁺) = c⁺ ^ 2 / 2 := by
  rcases le_total c 0 with hc|hc
  · rw [posPart_eq_zero.mpr hc, zero_pow (by decide), zero_div]
    refine setIntegral_eq_zero_of_forall_eq_zero (fun x hx => ?_)
    exact posPart_eq_zero.mpr (sub_nonpos.mpr (hc.trans (le_of_lt hx)))
  calc
    _ = ∫ x in Ioc (0 : ℝ) c, (c - x)⁺ := by
      refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
        measurableSet_Ioi Ioc_subset_Ioi_self (fun x hx => ?_)
      refine posPart_eq_zero.mpr (sub_nonpos.mpr ?_)
      exact le_of_not_ge (fun h => hx.2 ⟨hx.1,h⟩)
    _ = ∫ x in Ioc (0 : ℝ) c, c - x :=
      setIntegral_congr_fun measurableSet_Ioc fun x hx =>
        posPart_eq_self.mpr (sub_nonneg.mpr hx.2)
    _ = _ := by
      rw [← intervalIntegral.integral_of_le hc,
        intervalIntegral.integral_sub intervalIntegrable_const (by exact (continuous_id').intervalIntegrable ..),
        intervalIntegral.integral_const, integral_id, posPart_eq_self.mpr hc, smul_eq_mul]
      ring

lemma two_tent_area (m t u : ℝ) :
    2 * ((∫ v in Ioi (0:ℝ), m * (t-u-v)⁺) +
      ∫ v in Ioi (0:ℝ), m * (u-t-v)⁺) = m * (t-u)^2 := by
  rw [integral_const_mul, integral_const_mul, tent_area, tent_area]
  rcases le_total u t with h|h
  · rw [posPart_eq_self.mpr (sub_nonneg.mpr h), posPart_eq_zero.mpr (sub_nonpos.mpr h)]
    ring
  · rw [posPart_eq_self.mpr (sub_nonneg.mpr h), posPart_eq_zero.mpr (sub_nonpos.mpr h)]
    ring

variable {L : Type*} [PosLat L] [Laws L]

lemma gap_zero {x y : L} (h : x ≤ y) : gap x y = 0 := by
  have hl : x ≤ x ⊓ y := (Laws.le_inf_iff ..).mpr ⟨le_rfl,h⟩
  have hu : x ⊓ y ≤ x := ((Laws.le_inf_iff ..).mp le_rfl).1
  exact sub_eq_zero.mpr ((len_mono hl).antisymm (len_mono hu))

lemma d2_self (x : L) : d2 x x = 0 := by
  have e : area x x = 0 := setIntegral_eq_zero_of_forall_eq_zero (fun _ hv =>
    gap_zero (le_shift _ (le_of_lt hv)))
  simp only [d2, e, add_zero, mul_zero]

lemma shift_le (x : L) {t u : ℝ} (ht : 0 ≤ t) (htu : t ≤ u) :
    shift x t ≤ shift x u := by
  rw [← add_sub_cancel t u]
  have h := sub_nonneg.mpr htu
  exact (le_shift _ h).trans (shift_shift _ ht h).1

lemma area_shift (x : L) {t u : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u) :
    area (shift x t) (shift x u) =
      ∫ v in Ioi (0:ℝ), PosLat.rate L * (t-u-v)⁺ := by
  refine setIntegral_congr_fun measurableSet_Ioi (fun v hv => ?_)
  have hv' : 0 ≤ v := le_of_lt hv
  rcases le_total t (u+v) with h|h
  · rw [posPart_eq_zero.mpr (by linarith), mul_zero]
    exact gap_zero ((shift_le x ht h).trans (shift_shift x hu hv').2)
  rw [posPart_eq_self.mpr (by linarith)]
  have hl : shift (shift x u) v ≤ shift x t ⊓ (shift (shift x u) v) :=
    (Laws.le_inf_iff ..).mpr ⟨(shift_shift x hu hv').1.trans (shift_le x (add_nonneg hu hv') h), le_rfl⟩
  rw [gap, (len_mono hl).antisymm' (len_mono ((Laws.le_inf_iff ..).mp le_rfl).2),
    len_shift x ht, len_shift _ hv', len_shift _ hu]
  ring

lemma d2_shift (x : L) {t u : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u) :
    d2 (shift x t) (shift x u) = PosLat.rate L * (t-u)^2 := by
  rw [d2, area_shift _ ht hu, area_shift _ hu ht, two_tent_area]

end OAI.NumberTheory.BSD.RADCOM.Rays
