module
public import OAI.NumberTheory.BSD.C11.B.Bounded
public import OAI.NumberTheory.BSD.Prob.Energy.Defs
public import OAI.NumberTheory.BSD.Prob.Degree.Tilt
public import OAI.NumberTheory.BSD.C05.Energy.Limit.Fee
import OAI.NumberTheory.RankCircuits.Cash

/-!
# Bounded slopes imply finite energy

And are stable under bounded tilting and cut charges.
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.Degree.Bounded

open HeckeWeil.AR ShaFiniteness MeasureTheory

variable {L : Type*} [RankLat L] {D : Degree L} {C : ℝ} {P : F L} (h : D.Bounded C)

include h

lemma spread_le_d1 (hp : D.Regular P) :
    D.spread P ≤ C * d1 P 0 := by
  rw [← integral_dist_cut, ← integral_const_mul]
  refine integral_mono_ae hp.int ((integrable_dist_cut ..).const_mul C) ?_
  filter_upwards [hp.reg] with t ht
  change layer D.d P t ≤ _
  rw [layer, cut_zero]
  split
  · rw [dist_top]
    exact h.lower ht
  · rw [dist_bot, sub_zero]
    exact h.upper ht

lemma spread_le (hp : D.Regular P) :
    D.spread P ≤ C * √(total L) * size P := by
  rw [mul_assoc, ← rate_F]
  exact (h.spread_le_d1 hp).trans (mul_le_mul_of_nonneg_left (d1_le P 0) h.nonneg)

lemma growth : D.Growth (C * √(total L)) :=
  fun _ hp => h.spread_le hp.regular

lemma finite : D.Finite :=
  h.growth.finite

lemma energy_le : D.energy ≤ C ^ 2 * total L / 2 := by
  simpa only [mul_pow, Real.sq_sqrt (show 0 ≤ total L from len_nonneg _)]
    using h.growth.bound.energy_le

lemma tilt {A : ℝ} (ha : 0 ≤ A) (hp : InCap (-A) A P) :
    (D.tilt P).Bounded (C + A) := by
  refine h.addError ha (fun _ => id) (fun x hx => ?_) (fun x hx => ?_)
  · rw [d_tilt D hx, add_sub_cancel_left]
    exact (pair_mono_right (ind_nonneg _) hp.2).trans_eq (by rw [pair_anchor, len_ind])
  · rw [d_tilt D hx, add_sub_cancel_left, d_tilt D D.reg_top, add_sub_cancel_left]
    have he := pair_mono_diff (ind_mono (show x ≤ ⊤ from le_top)) hp.1
    rw [pair_anchor, pair_anchor, len_ind, len_ind, len_top] at he
    unfold indic
    cash only [he]

lemma fee {ι : Type*} [Fintype ι] (V : ι → L) (a : ι → ℝ) :
    (D.fee V a).Bounded (C + volumeFee a) := by
  refine h.addError (volumeFee_nonneg _) (fun _ => id) (fun x hx => ?_) (fun x hx => ?_)
  · rw [d_fee_eq D _ _ hx, add_sub_cancel_left]
    exact receipt_le ..
  · rw [d_fee_eq D _ _ hx, add_sub_cancel_left, d_fee_eq D _ _ D.reg_top, add_sub_cancel_left]
    exact (sub_nonpos.mpr (receipt_monotone _ _ le_top)).trans
      (mul_nonneg (volumeFee_nonneg _) (sub_nonneg.mpr (len_le_total _)))

end OAI.NumberTheory.BSD.Degree.Bounded
