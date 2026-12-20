module
public import OAI.NumberTheory.BSD.Prob.Energy.Defs
import OAI.NumberTheory.BSD.Prob.Energy.Area
import OAI.NumberTheory.RankCircuits.Cash

/-! # A quantitative modicum of call stability by energy -/

set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.BSD.Degree
open HeckeWeil.AR MeasureTheory Set

variable {L M : Type*} [RankLat L] [RankLat M] {D : Degree L} {E : Degree M}

/-- If D calls are dominated by E calls, with equal mass and moment,
then pointwise call distances are controlled by the energy difference. -/
public lemma Finite.call_gap_le (he : E.Finite)
    (ht : total M = total L) (hv : E.d ⊤ = D.d ⊤)
    (hc : D.call ≤ E.call) (s : ℝ) :
    (E.call s - D.call s)^2 ≤ 4 * (total L + 1) * (E.energy - D.energy) := by
  have hd := he.of_call_le hc (fun t => by
    rw [put_eq, put_eq, hv, ht]; gcongr; exact hc t)
  have hm := total_nonneg L
  have hp : 0 < total L + 1 := by positivity
  let f t := E.call t - D.call t
  have h0 t : 0 ≤ f t := sub_nonneg.mpr (hc t)
  let w := (f s / 2) / (total L + 1)
  have hw : 0 ≤ w := by unfold w; specialize h0 s; positivity
  have hw' := div_mul_cancel₀ (f s / 2) hp.ne'
  change w * _ = _ at hw'
  have eq : f = fun t => E.density t - D.density t := by
    funext t
    rw [density, density]
    split
    · rw [put_eq, put_eq, hv, ht]
      unfold f; ring
    · rfl
  have hi : Integrable f := by
    rw [eq]; exact he.integrable_density.sub hd.integrable_density
  have area : w * (f s / 2) ≤ E.energy - D.energy := by
    rw [he.energy_density, hd.energy_density,
      ← integral_sub he.integrable_density hd.integrable_density, ← eq]
    calc
      _ = ∫ _t in Ioc s (s+w), f s / 2 := by
        rw [setIntegral_const, Real.volume_real_Ioc_of_le (by cash only [hw]), smul_eq_mul]
        ring
      _ ≤ ∫ t in Ioc s (s+w), f t := by
        refine setIntegral_mono_on (integrable_const _) hi.integrableOn measurableSet_Ioc ?_
        rintro t ⟨hst,htw⟩
        have d := D.antitone_call hst.le
        have e := E.monotone_put hst.le
        rw [put_eq, put_eq, ht] at e
        unfold f at hw' ⊢
        cash only [d, e, mul_le_mul_of_nonneg_right htw hm, hw', hw]
      _ ≤ _ := setIntegral_le_integral hi (Filter.Eventually.of_forall h0)
  change f s ^ 2 ≤ _
  cash only [mul_le_mul_of_nonneg_left area hp.le, congrArg (· * (f s / 2)) hw']

end OAI.NumberTheory.BSD.Degree
