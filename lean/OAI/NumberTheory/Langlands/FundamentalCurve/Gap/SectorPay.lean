module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.Chart.Constant
import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.EnergyBasic
import OAI.NumberTheory.Langlands.FuelShift
import OAI.NumberTheory.Langlands.Score.WidthSupport

/-!
# Payoff formulas
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

namespace FundamentalCurve.Gap

open scoped BigOperators

open Entangle
open scoped Matrix.Norms.Elementwise ENNReal

variable {S : Type} [Fintype S] {C : Ac.{0}} [Abel C] [Measured C] [LengthComplete C]
    {X : S → C} {ι : Type} [Fintype ι]
    {c : Chart (Sb (bipro X)) ι} {slope : S → Test ι →ₗ[ℝ] ℝ}
    (hs : c.Sectors slope)

section
variable {t : Test ι} (hm : c.Semi slope) (ht : t ∈ tests ι)
include hs hm ht

private theorem kernel (r : ℝ) :
    fuelKernel c.reg (c.d t) r =
      ∑ s, fuelPulse (slope s t) (slope s t * len C (X s)) (len C (X s)) r := by
  rw [fuelKernel, Chart.rawProfit_sectors hs hm ht]
  simp only [fuelPulse,Finset.sum_sub_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun s _ => ?_
    split
    · next h => rw [max_eq_left (sub_nonneg.mpr h), sub_mul]
    · next h => rw [max_eq_right (sub_nonpos.mpr (not_le.mp h).le), zero_mul]
  · split
    · simp only [← sub_mul]
      simpa [Chart.d] using Chart.face_cost (t:=t) hs r Finset.univ
    · simp


open MeasureTheory

theorem w_semi :
    (c.w t).toReal = ∑ s, slope s t ^ 2 * len C (X s) := by
  have hi : Integrable (fuelKernel c.reg (c.d t)) := by
    rw [funext (kernel hs hm ht)]
    exact integrable_finsetSum _ (fun _ _ => integrable_fuelPulse ..)
  rw [Chart.w, fuel,
    ← ofReal_integral_eq_lintegral_ofReal hi
      (Filter.Eventually.of_forall (c.goodRaw ht).toIsRaw.kernel_nonneg),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (integral_nonneg (c.goodRaw ht).toIsRaw.kernel_nonneg)]
  simp_rw [kernel hs hm ht]
  rw [integral_finsetSum _ (fun _ _ => integrable_fuelPulse ..),
    ENNReal.toReal_ofNat, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by rw [integral_fuelPulse]; ring

end

section
variable {n : ℕ} (e : S ≃ Fin n)

def pre (k : Fin (n+1)) : Set S := {s | (e s).succ ≤ k}

def rowChain (X : S → C) : FlagChain (Sb (bipro X)) n where
  cut k := Sb.face X (pre e k)
  mono _ _ h := Sb.face_mono fun _ h' => le_trans h' h
  cut_zero := by simp [pre]
  cut_last := by simp [pre,Fin.le_last]

private theorem pre_sum (j : S) (v : S → ℝ) :
    (∑ s, (pre e (e j).succ).indicator v s) -
      ∑ s, (pre e (e j).castSucc).indicator v s = v j := by
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single j]
  · rw [Set.indicator_of_mem (show j ∈ pre e (e j).succ from le_refl (e j).succ),
        Set.indicator_of_notMem (show j ∉ pre e (e j).castSucc from lt_irrefl (e j)), sub_zero]
  · intro s _ ne
    have hm : s ∈ pre e (e j).succ ↔ s ∈ pre e (e j).castSucc := by
      change (e s).succ ≤ (e j).succ ↔ e s < e j
      rw [Fin.succ_le_succ_iff, le_iff_lt_or_eq, or_iff_left (e.injective.ne ne)]
    by_cases h : s ∈ pre e (e j).succ
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem (hm.mp h), sub_self]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (hm.not.mp h), sub_self]
  · simp
end

open Score

include hs

/-- Use a charge as finite readout tester. -/
theorem exists_pay (a : S → ℝ) :
    ∃ n, ∃ F : FlagChain (Sb (bipro X)) n, ∃ v : Fin n → ℝ,
      Antitone v ∧ (F.point v).toScore = charge X a ∧
      (∀ k, c.reg (F.cut k)) ∧
      (∀ t, F.readout (c.d t) v = ∑ s, a s * (slope s t * len C (X s))) ∧
      F.normSq v = ∑ s, a s ^ 2 * len C (X s) := by
  obtain ⟨o,h⟩ := exists_antitone_order a
  let u := Fintype.orderIsoFinOfCardEq S rfl
  let e := u.symm.toEquiv
  let v := a ∘ u
  have hv : Antitone v := h.comp_monotone u.monotone
  have ve j : v (e j) = a j := congrArg a (e.symm_apply_apply j)
  refine ⟨_,rowChain e X,v,hv,?_,fun _ => hs.reg _, fun t => ?_,?_⟩
  · apply Score.ext
    funext z
    rw [FlagChain.ge_point, ge_charge]
    refine congrArg (Sb.face X) (Set.ext fun j => ?_)
    change (e j).succ ≤ _ ↔ z ≤ a j
    rw [← ve, FlagChain.succ_le_index_iff]
    exact fun _ _ le hz => hz.trans (hv le)
  · symm
    refine Fintype.sum_equiv e _ _ fun j => ?_
    dsimp only [Chart.d, rowChain, FlagChain.hi, FlagChain.lo]
    rw [hs.value, hs.value, ve, pre_sum]
  · symm
    refine Fintype.sum_equiv e _ _ fun j => ?_
    dsimp only [FlagChain.mass, rowChain, FlagChain.hi, FlagChain.lo]
    rw [Chart.rank_face, Chart.rank_face, ve, pre_sum]

end OAI.NumberTheory.Langlands.FundamentalCurve.Gap
