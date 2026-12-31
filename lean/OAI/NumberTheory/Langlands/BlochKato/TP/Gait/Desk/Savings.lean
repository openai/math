module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Desk.Bill
public import OAI.NumberTheory.Langlands.BlochKato.TP.REC.Freeze

/-!
# Balance after scheduling a bill
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Desk

open Scale Studio CX REC

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  {p : Panel K} {d : Desk K} (I : Batch) (hb : p.b = d.b) {k : ℕ → ℕ}

include hb

lemma w_bill (x z) (hk : swift k) : (p.bed I).w (d.bill I x k) z =
    if x = z then -(d.S.card * pace I k ^ 10)
    else HB.const I (REC.width p.b d.v z) := by
  rw [d.bill_eq _ _ hk, d.head_eq_tag, Bed.w_sub, Bed.w_sub, Desk.base,
    w_charge, Bed.shift_mark, Bed.shift_mark, Finsupp.single_apply, Finsupp.single_apply]
  split
  · subst z
    rw [hb]
    change _ - HP.width _ - HP.width _ = _
    rw [HP.width_tag, HP.width_stamp]
    change HB.const I (d.width x) - _ - _ = _
    rw [sub_self, zero_sub]
  · rw [sub_zero,sub_zero]

lemma purse_bill (x) (hk : swift k) :
    Purse p d.v x (d.bill I x k) where
  flat := by
    rw [d.bill_eq _ _ hk]
    simp [head,base,charge_snd]
  side z ne := by rw [w_bill I hb _ _ hk,ite_eq_right ne.symm]
  broke := by
    rw [w_bill I hb _ _ hk,ite_eq_left rfl]
    exact neg_nonpos.mpr (mul_nonneg (Nat.cast_nonneg _)
      (pow_nonneg (zero_le_one.trans (hk.one_le_pace I)) _))

end OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Desk
