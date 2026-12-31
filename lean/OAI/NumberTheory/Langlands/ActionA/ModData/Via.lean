module

public import OAI.NumberTheory.Langlands.ActionA.ModData
public import OAI.NumberTheory.Langlands.ATBasic
import OAI.NumberTheory.Langlands.AcReassociation

/-! # Transport module structures -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ActionA.ModData
open scoped Ac

variable {A C D E : Ac} [Tensor A] {S : ActionA C A}
  {T : ActionA D A} {U : ActionA E A} {F G : AF C D}

section
variable (m : S.ModData T F) (e : AI F G)

def conjMove (x a) : IsoA (T (G x) a) (G (S x a)) :=
  ((T.right a).iso (e.app x).symm).trans ((m.move x a).trans (e.app _))

lemma conj_sq (x a) :
    T.map (e.app x).hom (aid a) ≫ₐ (m.conjMove e x a).hom =
      (m.move x a).hom ≫ₐ (e.app _).hom := by
  simp only [conjMove,IsoA.trans_hom,AF.iso_hom,BiAF.right,IsoA.symm_hom]
  rw [← raₐ% T.map_seq, IsoA.hom_inv,Mor.aid_seq,T.map_aid,Mor.aid_seq]

private lemma iso {x y : D} (g : Mor x y) (hg : g.IsIso) (a) :
    (T.map g (aid a)).IsIso := (T.right _).map_isIso hg

def via : S.ModData T G where
  move := conjMove m e
  natural {x y a b} f g := by
    apply (iso (T := T) _ (e.app x).hom_isIso a).cancel_left.mp
    have h : T.map (e.app x).hom (aid a) ≫ₐ T.map (G.map f) g =
        T.map (F.map f) g ≫ₐ T.map (e.app y).hom (aid b) := by
      rw [← T.map_seq, ← T.map_seq, Mor.aid_seq,Mor.seq_aid,e.natural]
    rw [raₐ% conj_sq,raₐ% h,conj_sq,raₐ% m.natural,e.natural]
  assoc x a b := by
    apply (iso (T := T) _ (iso (T := T) _ (e.app x).hom_isIso a) b).cancel_left.mp
    rw [raₐ% T.assoc_nat]
    rw [← raₐ% T.map_seq,conj_sq,raₐ% T.map_seq,raₐ% conj_sq]
    rw [← e.natural,raₐ% m.assoc,tMap_aid,conj_sq]
  unit x := by
    apply (iso (T := T) _ (e.app x).hom_isIso (tUnit _)).cancel_left.mp
    rw [raₐ% conj_sq,T.unit_nat,← e.natural,raₐ% m.unit]

end

variable {i : AF D E} (m : S.ModData U (F.seq i)) (n : T.ModData U i)
  (h : i.Full) (q : i.Faithful)

def backMove (x a) : IsoA (T (F x) a) (F (S x a)) :=
  h.preimageIso q ((n.move _ _).symm.trans (m.move x a))

lemma back_sq (x a) :
    (n.move _ _).hom ≫ₐ i.map (m.backMove n h q x a).hom = (m.move x a).hom := by
  rw [← AF.iso_hom,backMove,h.iso_preimageIso,IsoA.trans_hom,
    IsoA.symm_hom,raₐ% IsoA.hom_inv]

def back : S.ModData T F where
  move := m.backMove n h q
  natural {x y a b} f g := by
    apply q
    apply (n.move (F x) a).hom_isIso.cancel_left.mp
    rw [i.map_seq,i.map_seq,raₐ% back_sq,← raₐ% n.natural,back_sq]
    exact m.natural f g
  assoc x a b := by
    apply q
    apply (n.move _ _).hom_isIso.cancel_left.mp
    apply (iso (T := U) _ (n.move _ _).hom_isIso _).cancel_left.mp
    rw [i.map_seq,i.map_seq,i.map_seq,raₐ% n.assoc,
      ← raₐ% n.natural, ← raₐ% U.map_seq,back_sq,
      raₐ% back_sq,back_sq,Mor.aid_seq]
    exact m.assoc x a b
  unit x := by
    apply q
    apply (n.move _ _).hom_isIso.cancel_left.mp
    rw [i.map_seq,raₐ% back_sq,n.unit]
    exact m.unit x

end OAI.NumberTheory.Langlands.ActionA.ModData
