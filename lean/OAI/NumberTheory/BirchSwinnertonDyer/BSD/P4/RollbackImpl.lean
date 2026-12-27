module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WOp.RollFee
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.KeepsAvail
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.KeepsMacro
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.LocalAccess
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.High

/-! # Rollback availability through frequency frames -/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
open _root_.CategoryTheory CategoryTheory Disk P3
open scoped _root_.Matrix

variable (p : Nat.Primes) {L I : Type}

namespace Leg

lemma xiAt_zsmul (q : Phase p) (x : Leg) (k : ℤ) :
    xiAt (k • x) q = xiAt x q ^ k := by
  induction k with
  | zero => simp
  | succ k h => rw [add_smul, xiAt_add, h, zpow_add, one_smul, zpow_one]
  | pred k h => rw [sub_eq_add_neg, add_smul, xiAt_add, h, zpow_add,
      neg_smul, xiAt_neg, one_smul, zpow_neg_one]

lemma xiAt_band_of_le (q : Phase p) {c d : ℝ} (h : c ≤ d) :
    xiAt (band c d) q = Mer.xiProdUnit p (freq p c q) (freq p d q) := by
  rw [xiAt_band, div_eq_of_eq_mul' (Mer.dUnit_mul_xiProdUnit p (freq_mono q h)).symm]

end Leg

namespace Keeps

lemma cross (x : WW L) (i : I) {c d : ℝ} {k r s : ℤ}
    (hx : x.coeff.DRWeights r s)
    (h : (c ≤ d ∧ k = s) ∨ (d ≤ c ∧ k = r)) :
    Keeps p (x.focus i d) (x.focus i c) 1
      (LegTwist.oneLeg i (k • Leg.band c d) : TT I).leg := by
  refine of_unary i (x.focused_axes_here ..) (x.focused_axes_here ..)
    (fun j hj => by simp [hj]) fun q => ?_
  rw [LegTwist.leg_oneLeg, ite_eq_left rfl, Leg.xiAt_zsmul, WW.maple_focus, WW.maple_focus,
    Matrix.castInt_one, Matrix.mul_one, WW.atlas_step]
  rcases h with ⟨h,rfl⟩ | ⟨h,rfl⟩
  · rw [Leg.xiAt_band_of_le _ _ h]
    exact (x.isFrame_diskBasis ..).backward (x.isFrame_diskBasis ..) (freq_mono q h) (hx.localRep p)
  · rw [← Leg.neg_band, Leg.xiAt_neg, Leg.xiAt_band_of_le _ _ h, inv_zpow, ← zpow_neg]
    exact (x.isFrame_diskBasis ..).forward (x.isFrame_diskBasis ..) (freq_mono q h) (hx.localRep p)

lemma rollFee {a : Letter} (i : I) {c d : ℝ} {n : ℕ} {r s : ℤ}
    (hw : a.prim.obj.DRWeights r s)
    (h : (a.Before c d ∧ (n:ℤ) = s) ∨ (a.Before d c ∧ (n:ℤ) = r)) :
    Keeps p (.ins a i d) (.ins a i c) 1
      (LegTwist.oneLeg i (n • a.run c d) : TT I).leg := by
  rw [← natCast_zsmul]
  rcases a with ⟨A,_|_⟩
  · exact cross p (.atom (.plus A) ()) i hw h
  · rw [show Letter.run ⟨A,true⟩ c d = -Leg.band c d by simp [Letter.run],
      smul_neg, ← neg_smul]
    exact cross p (.atom (.minus A) ()) i hw.dual
      (h.symm.imp (fun ⟨h,e⟩ => ⟨h,by rw [e]⟩) (fun ⟨h,e⟩ => ⟨h,by rw [e]⟩))

end Keeps

namespace WOp

lemma rollFee_impl {a : Letter} (i : I) {c d : ℝ} {n : ℕ} {r s : ℤ}
    (hw : a.prim.obj.DRWeights r s)
    (h : (a.Before c d ∧ (n:ℤ) = s) ∨ (a.Before d c ∧ (n:ℤ) = r)) :
    (rollFee a i c d n).Avail := by
  intro p
  unfold rollFee
  refine WAtom.availAt_keeps ?_ rfl 1 ?_ ?_
  · simp [WAtom.WF]
  · exact (Matrix.castInt_one ..).symm
  · rw [show WAtom.cost _ = _ from cost_rollFee a i c d n]
    exact Keeps.rollFee p i hw h

lemma rollFee_height_impl {a : Letter} (i : I) {c d : ℝ}
    (h : a.Before c d ∨ a.prim = Primary.tate) :
    (rollFee a i c d a.height).Avail := by
  rcases h with h|h
  · exact rollFee_impl i a.prim.height_spec (.inl ⟨h,rfl⟩)
  have one : a.height = 1 := by rw [Letter.height,h,Primary.height_tate]
  rw [one]
  refine rollFee_impl i (r := 1) (s := 1) (by rw [h]; exact Coeff.DRWeights.tate) ?_
  unfold Letter.Before
  by_cases ha : a.neg
  · simpa [ha] using le_total d c
  · simpa [ha] using le_total c d

end WOp
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
