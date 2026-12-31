module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithLimSeq
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ConjugationOps
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.ReversalBundle
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.ReversalTiltSup
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.IsoCut
public import OAI.NumberTheory.Langlands.EquivDefs
import OAI.NumberTheory.Langlands.EquivBasic

/-!
# Reversal of family categories
-/

@[expose] public section

noncomputable section

open scoped OAI.NumberTheory.Langlands.Ac

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

namespace Reversal

variable {R S : Arith} (r : Reversal R S)

/-- Reversal of bundles as a tensor functor. -/
@[implicit_reducible]
def mirrorB : TFun R.B.op S.B where
  toAF := r.b.fromOp
  mul X Y := r.bt.mul X.unop Y.unop
  unit := r.bt.unit
  mul_nat f g := r.bt.mul_nat f.unop g.unop
  assoc X Y Z := r.bt.assoc X.unop Y.unop Z.unop
  braid X Y := r.bt.braid X.unop Y.unop
  lunit X := r.bt.lunit X.unop
  runit X := r.bt.runit X.unop

def mirrorFiber : TI (r.mirrorB.seq S.genT) (R.genT.op.seq r.genericT) where
  app _ := IsoA.refl _
  natural {X Y} f := by
    erw [IsoA.refl_hom, IsoA.refl_hom, Mor.seq_aid, Mor.aid_seq]
    exact r.map_map Y.unop X.unop f.unop
  unit := by
    change (aid _ ≫ₐ S.unit.map (r.bundle R.unit) r.unitBundle.hom) ≫ₐ aid _ =
      r.unit.hom ≫ₐ r.g.map (aid _)
    simp [map_unitBundle_hom]
  mul X Y := by
    let A : R.Bundle := X.unop
    let B : R.Bundle := Y.unop
    change (aid _ ≫ₐ ((r.bundle A).tensor (r.bundle B)).map
      (r.bundle (A.tensor B)) (r.mulBundle A B).hom) ≫ₐ aid _ =
      aid _ ⊗ₐ aid _ ≫ₐ (r.mul A.gen B.gen).hom ≫ₐ r.g.map (aid _)
    simp [map_mulBundle_hom]

end Reversal

variable {I : Type} {U : UFrame I} {R S : I → Arith}
  {A B : ∀ i, (R i).Bundle} (r : ∀ i, Reversal (R i) (S i))

theorem UI.alongIso (h : UI U A) (e : ∀ i, IsoA (A i).obj (B i).obj) : UI U B := by
  have t (i x) : (B i).tiltSup [] x = (A i).tiltSup [] x :=
    (A i).tiltSup_iso (B i) (e i) [] x
  have d (i) : (B i).deg = (A i).deg := ((R i).deg_iso (e i)).symm
  have k (i) : (B i).rank = (A i).rank := ((R i).rank_iso ((A i).mapIso _ (e i))).symm
  exact ⟨by simpa only [k] using h.rank, by simpa only [t] using h.upper,
    by simpa only [d, k, t] using h.lower⟩

theorem UI.reverse (h : UI U A) : UI U (fun i => (r i).bundle (A i)) := by
  have t (i x) : ((r i).bundle (A i)).tiltSup [] x =
      (A i).tiltSup [] (-x) - ↑((A i).deg + x * (A i).rank) := by
    simpa using (r i).tiltSup (A i) [] x
  refine ⟨by simpa only [Reversal.rank_bundle] using h.rank, ?_, ?_⟩
  · intro ε hε
    obtain ⟨x, hx⟩ := h.lower ε hε
    refine ⟨x, hx.mono fun i hi => ?_⟩
    rw [t, EReal.sub_le_iff_le_add (by simp) (by simp), add_comm, ← EReal.coe_add]
    exact hi
  · intro ε hε
    obtain ⟨x, hx⟩ := h.upper ε hε
    refine ⟨x, hx.mono fun i hi => ?_⟩
    rw [t, EReal.sub_le_iff_le_add (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _)),
      Reversal.deg_bundle,
      Reversal.rank_bundle, ← EReal.coe_add, neg_neg,
      show -(A i).deg + x * (A i).rank + ε + _ = ε from by ring]
    exact hi

theorem ui_reverse_iff : UI U (fun i => (r i).bundle (A i)) ↔ UI U A :=
  ⟨fun h => (h.reverse (fun i => (r i).symm)).alongIso
    (fun i => ((r i).bounceBundle (A i)).symm), fun h => h.reverse r⟩

include r in
theorem UIClosed.of_reverse (h : UIClosed U S) : UIClosed U R where
  zero := (ui_reverse_iff r).mp (h.zero.alongIso fun i =>
    (S i).obj.iso (r i).mirrorB.zeroIso.symm)
  unit := (ui_reverse_iff r).mp (h.unit.alongIso fun i => (r i).unitBundle)
  bip {A B} ha hb := (ui_reverse_iff r).mp
    ((h.bip (ha.reverse r) (hb.reverse r)).alongIso fun i =>
      (S i).obj.iso ((r i).mirrorB.bipIso (A i).inB.op (B i).inB.op).symm)
  tensor {_ _} ha hb := (ui_reverse_iff r).mp
    ((h.tensor (ha.reverse r) (hb.reverse r)).alongIso fun i => (r i).mulBundle _ _)

namespace MirrorSeq

/-- Restrict a family of contravariant tensor functors along a full subcategory
of a product; keep comparison isomorphisms componentwise. -/
def restrict {C D : I → Ac} [∀ i, Tensor (C i)] [∀ i, Tensor (D i)]
    (P : FullSub (Ac.pi C)) [P.MulClosed] [P.UnitClosed]
    (F : ∀ i, TFun (C i).op (D i)) :
    TFun P.cat.op (Ac.pi D) :=
  let G : TFun (Ac.pi C) (Ac.pi D).op := (TFun.piMap F).op
  (P.preT G).op

@[implicit_reducible]
def gT : TFun (GSeq U R).op (GSeq U S) :=
  (U.seqSub _).liftT (restrict (U.seqSub _) fun i => (r i).genericT) (by
    intro X
    obtain ⟨c, hc⟩ := X.unop.2
    refine ⟨c, hc.mono fun i hi => ?_⟩
    change (S i).rank ((r i).g (X.unop.1 i)) ≤ c
    rw [(r i).rank]; exact hi)

variable (h : UIClosed U R) (k : UIClosed U S)

@[implicit_reducible]
def bT : TFun (UISeq h).op (UISeq k) :=
  k.sub.liftT (restrict h.sub fun i => (r i).mirrorB) fun X => (UISeq.ui X.unop).reverse r

def fiber : TI ((bT r h k).seq k.genT) (h.genT.op.seq (gT r)) where
  app _ := IsoA.refl _
  natural {X Y} f := by
    apply ULift.down_injective
    exact funext fun i => (r i).mirrorFiber.natural (X := (X.unop.1 i).op)
      (Y := (Y.unop.1 i).op) (ULift.down f.unop i)
  unit := ULift.down_injective (funext fun i => (r i).mirrorFiber.unit)
  mul X Y := ULift.down_injective
    (funext fun i => (r i).mirrorFiber.mul (X.unop.1 i).op (Y.unop.1 i).op)

private def bounce :
    AI (AF.id (GSeq U R))
      ((gT r).op.toAF.seq (gT (fun i => (r i).symm)).toAF) where
  app X := (U.seqSub _).liftIso (Ac.piIso (fun i => (r i).bounce (X.1 i)))
  natural {X Y} f := ULift.down_injective
    (funext fun i => (r i).natural (P := X.1 i) (Q := Y.1 i) (ULift.down f i))

theorem gEquiv : ((gT (U := U) r).op).toAF.IsEquiv :=
  AF.IsEquiv.of_inverse (bounce r) (bounce (fun i => (r i).symm)).op

theorem bEso : (bT r h k).op.toAF.EssSurj := by
  intro Y
  let X := bT (fun i => (r i).symm) k h Y
  have e : IsoA Y.unop (bT r h k X.op) :=
    k.sub.liftIso (Ac.piIso fun i => (r i).symm.bBounce.app (Y.unop.1 i))
  exact ⟨X, ⟨e.op⟩⟩

end MirrorSeq
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
