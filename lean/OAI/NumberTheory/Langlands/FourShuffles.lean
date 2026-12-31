module

public import OAI.NumberTheory.Langlands.Swap
public import OAI.NumberTheory.Langlands.RowCore
public import OAI.NumberTheory.Langlands.SGReplicate
import OAI.NumberTheory.Langlands.LMS.Basic

/-!
# Replication and four-shuffle calculus
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands
open scoped SG
variable {C : Ac} [Tensor C] [Rows C]

lemma LMS.rep4_act {t} (S : LMS C t) {A B D E}
    (x : S A) (y : S B) (z : S D) (w : S E) :
    S.act (.four A B D E) (S.mul (S.mul x y) (S.mul z w)) = S.mul (S.mul x z) (S.mul y w) := by
  rw [Row.Iso.four, S.act_trans, S.act_mulAssoc, S.act_trans, S.act_mul,
    S.act_refl, S.act_trans, ← S.act_mulAssoc y z w, S.act_symm_act,
    S.act_trans, S.act_mul, S.act_refl, S.act_mulComm, S.act_mulAssoc,
    ← S.act_mulAssoc x z, S.act_symm_act]

lemma SGFun.rep4_align {G : SG} (F : SGFun G (Row.core C)) (A B D E : G) :
    (Row.Iso.four (F.row A) (F.row B) (F.row D) (F.row E)).trans
      (((F.mulIso A D).mul (F.mulIso B E)).trans (F.mulIso _ _)) =
    (((F.mulIso A B).mul (F.mulIso D E)).trans (F.mulIso _ _)).trans
      (F.iso (.mix4 A B D E)) := by
  have h := F.align_mix4 (F.root A) (F.root B) (F.root D) (F.root E)
  simp only [graft_root] at h
  exact h

end OAI.NumberTheory.Langlands
