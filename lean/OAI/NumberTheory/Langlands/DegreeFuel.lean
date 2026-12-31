module

public import OAI.NumberTheory.Langlands.Degree.DegreeRaw
public import OAI.NumberTheory.Langlands.Degree.DegreeEnergy
public import OAI.NumberTheory.Langlands.FuelChainDefs
import OAI.NumberTheory.Langlands.FuelShift
import OAI.NumberTheory.Langlands.Degree.HNMean
import OAI.NumberTheory.Langlands.Score.RankedLaw
import Mathlib.MeasureTheory.Measure.Prod

/-!
Energy as fuel, via integration of profit.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open MeasureTheory
open scoped ENNReal

private theorem pulse_eq (x t : ℝ) :
    fuelPulse x x 1 t = max (x - t) 0 - (if t ≤ 0 then x - t else 0) := by
  unfold fuelPulse
  rw [mul_one]
  by_cases h : t ≤ x
  · rw [ite_eq_left h, max_eq_left (sub_nonneg.mpr h)]
  rw [ite_eq_right h, max_eq_right (sub_nonpos.mpr (le_of_not_ge h))]

private theorem pulse_nonneg (x t : ℝ) : 0 ≤ fuelPulse x x 1 t := by
  rw [pulse_eq, sub_nonneg]
  split
  · exact le_max_left ..
  · exact le_max_right ..

private theorem pulse_column (x : ℝ) :
    2 * (∫⁻ t, ENNReal.ofReal (fuelPulse x x 1 t)) = ENNReal.ofReal (x ^ 2) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_fuelPulse ..)
      (Filter.Eventually.of_forall (pulse_nonneg x)),
    ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num), integral_fuelPulse]
  congr 1
  ring

variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]

namespace Degree

open Probability.Langlands

variable (D : Degree L)

private theorem pulse_row (t : ℝ) :
    ENNReal.ofReal (fuelKernel D.rawP D.rawD t) =
      ∫⁻ x, ENNReal.ofReal (fuelPulse x x 1 t) ∂D.hn.law := by
  have h : Integrable (fun x => x) D.hn.law := D.hn_l1
  have ht : Integrable (fun x => x - t) D.hn.law := h.sub (integrable_const t)
  have hm : Integrable (fun x => max (x - t) 0) D.hn.law := ht.sup (integrable_const (0:ℝ))
  have hb : Integrable (fun x => if t ≤ 0 then x - t else 0) D.hn.law := by
    by_cases e : t ≤ 0
    · simpa only [ite_eq_left e]
    · simp [e]
  have hp : Integrable (fun x => fuelPulse x x 1 t) D.hn.law := by
    simp_rw [pulse_eq]
    exact hm.sub hb
  rw [← ofReal_integral_eq_lintegral_ofReal hp
    (Filter.Eventually.of_forall (fun x => pulse_nonneg x t))]
  simp_rw [pulse_eq]
  rw [integral_sub hm hb, fuelKernel, rawProfit_eq, profit_eq_callPayoff, callPayoff, rawD_top]
  split
  · rw [integral_sub h (integrable_const t), integral_const, Score.law_real_univ, smul_eq_mul,
      ← mean_hn, mul_comm t, Score.mean]
  · rw [integral_zero]

theorem energy_eq_fuel : D.energy = fuel D.rawP D.rawD := by
  have hm : Measurable (Function.uncurry
      (fun t x => ENNReal.ofReal (fuelPulse x x 1 t))) := by
    unfold Function.uncurry
    simp only [pulse_eq]
    have h := (@measurable_snd ℝ ℝ _ _).sub measurable_fst
    exact ((h.max measurable_const).sub
      (Measurable.ite (measurableSet_le measurable_fst measurable_const)
        h measurable_const)).ennreal_ofReal
  unfold fuel
  simp_rw [pulse_row]
  rw [lintegral_lintegral_swap hm.aemeasurable,
    ← lintegral_const_mul' _ _ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)]
  simp_rw [pulse_column]
  rfl

theorem cellFuel_eq_energy {a b : L} (hab : a ≤ b) (ha : D a ≠ ⊥) (hb : D b ≠ ⊥) :
    cellFuel D.rawP D.rawD hab = (D.slice hab ha hb).energy := by
  have hp : (D.slice hab ha hb).rawP = fun x => D.rawP x.val :=
    funext (fun x => propext (D.slice_ne_bot_iff hab ha hb x))
  rw [cellFuel, energy_eq_fuel, hp]
  refine fuel_congr hb (fun x hx => ?_)
  apply EReal.coe_eq_coe_iff.mp
  rw [EReal.coe_sub, D.coe_rawD hx, D.coe_rawD ha,
    coe_rawD _ (by rw [hp]; exact hx), slice_apply]

end OAI.NumberTheory.Langlands.Degree
