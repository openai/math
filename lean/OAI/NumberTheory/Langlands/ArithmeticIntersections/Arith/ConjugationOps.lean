module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Conjugation
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExtensionSeq
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BundleMap
public import OAI.CategoryTheory.Langlands.ContraOp
public import OAI.NumberTheory.Langlands.TensorOp
public import OAI.NumberTheory.Langlands.TransformationBasic
public import OAI.NumberTheory.Langlands.FunctorStrict

/-!
# Symmetry and composition of reversal-compatible maps
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

variable {R : Arith} {S R' S' T T' : Arith}

namespace Reversal

variable (r : Reversal R S)

/-- The generic reversal as a tensor functor out of an opposite. -/
@[instance_reducible]
def genericT : TFun R.G.op S.G where
  toAF := r.g.fromOp
  mul X Y := r.mul X.unop Y.unop
  unit := r.unit
  mul_nat f g := r.mon.mul_nat f.unop g.unop
  assoc X Y Z := r.mon.assoc X.unop Y.unop Z.unop
  braid X Y := r.mon.braid X.unop Y.unop
  lunit X := r.mon.lunit X.unop
  runit X := r.mon.runit X.unop

@[instance_reducible]
def bounceTI : TI (TFun.id R.G) (r.genericT.op.seq r.symm.genericT) where
  app := r.bounce
  natural := r.natural
  mul X Y := (Mor.aid_seq _).trans (r.ret.respects.mul X Y).symm
  unit := (Mor.aid_seq _).trans r.ret.respects.unit.symm

end Reversal

theorem AddMap.fits_bundle_map (m : AddMap R S) {A B : R.Bundle} {e : IsoA A.gen B.gen}
    (h : A.Fits B e) :
    (m.bundle A).Fits (m.bundle B) (m.g.iso e) :=
  ⟨m.integral_bundle_map _ _ h.hom, m.integral_bundle_map _ _ h.inv⟩

namespace Conjugation

section Squares

variable {A B C D E H : Ac} [Tensor A] [Tensor B] [Tensor C] [Tensor D] [Tensor E] [Tensor H]

def oppositeTI {f g : TFun A B} (z : TI f g) : TI g.op f.op where
  toAI := z.toAI.op
  unit := by
    change (z.app _).hom ≫ₐ g.unit.inv = f.unit.inv
    rw [← f.unit.hom_isIso.cancel_left, raₐ% z.unit]
    simp
  mul X Y := by
    change (z.app _).hom ≫ₐ (g.mul _ _).inv =
      (f.mul _ _).inv ≫ₐ (z.app _).hom ⊗ₐ (z.app _).hom
    rw [← (f.mul _ _).hom_isIso.cancel_left, raₐ% z.mul]
    simp

/-- Paste two squares. -/
def pasteTI {f : TFun A B} {g : TFun C D} {l : TFun A C} {r : TFun B D}
    {f' : TFun B E} {g' : TFun D H} {r' : TFun E H}
    (z : TI (f.seq r) (l.seq g)) (z' : TI (f'.seq r') (r.seq g')) :
    TI ((f.seq f').seq r') (l.seq (g.seq g')) :=
  ((z'.pre f).copyEnds (TFun.seq_assoc ..).symm (TFun.seq_assoc ..).symm).trans
    ((z.post g').copyEnds rfl (TFun.seq_assoc ..))

/-- Flip the vertical functors. -/
def mateTI {f : TFun A B} {g : TFun C D} {l : TFun A C} {r : TFun B D}
    {p : TFun C A} {q : TFun D B}
    (u : TI (TFun.id C) (p.seq l)) (v : TI (r.seq q) (TFun.id B))
    (z : TI (l.seq g) (f.seq r)) :
    TI (g.seq q) (p.seq f) :=
  let start : TI (g.seq q) ((p.seq (l.seq g)).seq q) :=
    ((u.post g).post q).copyEnds (by rw [TFun.id_seq]) (by rw [TFun.seq_assoc p l g])
  let done : TI ((p.seq (f.seq r)).seq q) (p.seq f) :=
    (v.pre (p.seq f)).copyEnds
      ((TFun.seq_assoc ..).symm.trans (by rw [TFun.seq_assoc p f r])) (TFun.seq_id _)
  start.trans (((z.pre p).post q).trans done)

end Squares

variable {r : Reversal R R'} {s : Reversal S S'}
  {m : TMap R S} {n : TMap R' S'}

/-- A conjugation, forgetting frames, is a tensor square. -/
def toTI (c : Conjugation r s m n) :
    TI (m.gT.op.seq s.genericT) (r.genericT.seq n.gT) where
  app X := c.app X.unop
  natural f := c.natural f.unop
  unit := (Mor.seq_assoc ..).trans c.unit
  mul X Y := (Mor.seq_assoc ..).trans (c.mul X.unop Y.unop)

/-- A tensor square respecting frames is a conjugation. -/
def ofTI (z : TI (m.gT.op.seq s.genericT) (r.genericT.seq n.gT))
    (h : ∀ (A : R.Bundle), (s.bundle (m.bundle A)).Fits (n.bundle (r.bundle A))
      (z.app A.gen.op)) :
    Conjugation r s m n where
  app X := z.app X.op
  natural f := z.natural f.op
  unit := (Mor.seq_assoc ..).symm.trans z.unit
  mul X Y := (Mor.seq_assoc ..).symm.trans (z.mul X.op Y.op)
  fits := h

def symmTI (c : Conjugation r s m n) :
    TI (n.gT.op.seq s.symm.genericT) (r.symm.genericT.seq m.gT) :=
  mateTI (l := r.genericT.op) (r := s.genericT.op)
    (oppositeTI r.symm.bounceTI).symm s.bounceTI.symm
    (oppositeTI c.toTI)

private theorem symmTI_app (c : Conjugation r s m n) (X : R'.G) :
    c.symmTI.app X.op =
      (s.symm.g.iso (n.g.iso (r.symm.bounce X).symm)).trans
        ((s.symm.g.iso (c.app _)).trans
          (s.bounce (m.g (r.symm.g X))).symm) := rfl

/-- Flip both reversals. -/
def symm (c : Conjugation r s m n) :
    Conjugation r.symm s.symm n m :=
  ofTI c.symmTI fun A => by
    rw [symmTI_app]
    exact (s.symm.fits _ _ _ (n.fits_bundle_map (r.symm.fits_bounce A).symm)).trans
      ((s.symm.fits _ _ _ (c.fits _)).trans (s.fits_bounce _).symm)

theorem symm_app (c : Conjugation r s m n) (X : R'.G) :
    c.symm.app X =
      (s.symm.g.iso (n.g.iso (r.symm.bounce X).symm)).trans
        ((s.symm.g.iso (c.app _)).trans
          (s.bounce (m.g (r.symm.g X))).symm) :=
  c.symmTI_app X

variable {t : Reversal T T'} {m' : TMap S T} {n' : TMap S' T'}
  (c : Conjugation r s m n) (d : Conjugation s t m' n')

/-- Horizontal composition. -/
def seq : Conjugation r t (m.seq m') (n.seq n') :=
  ofTI (pasteTI c.toTI d.toTI) fun A => by
    change (t.bundle {m'.bundle (m.bundle A) with
        iso := ((m.toAddMap.seq m'.toAddMap).bundle A).iso}).Fits
      {n'.bundle (n.bundle (r.bundle A)) with
        iso := ((n.toAddMap.seq n'.toAddMap).bundle (r.bundle A)).iso}
      ((d.app (m.g A.gen)).trans (n'.g.iso (c.app A.gen)))
    rw [AddMap.seq_bundle_iso, AddMap.seq_bundle_iso]
    exact (d.fits (m.bundle A)).trans (n'.fits_bundle_map (c.fits A))

theorem seq_app (X : R.G) :
    (c.seq d).app X = (d.app (m.g X)).trans (n'.g.iso (c.app X)) := rfl

end Conjugation
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
