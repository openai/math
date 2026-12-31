module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BundleTI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.NeutralFunctor

/-! Compatibility isomorphisms on neutrals. -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.Strong

open scoped Ac
variable {R S T : Arith} [R.NeutralTensor] [S.NeutralTensor] [T.NeutralTensor]
    {m : Map R S} (h : m.Strong)

@[instance_reducible]
def neutralGenTI : TI (h.neutral.seq S.nGenT) (R.nGenT.seq m.gT) where
  app X := m.bundleGenTI.app (R.nIncl X)
  natural f := m.bundleGenTI.natural (R.nIncl.map f)
  mul X Y := m.bundleGenTI.mul (R.nIncl X) (R.nIncl Y)
  unit := m.bundleGenTI.unit

@[instance_reducible]
def neutralObjTI : TI (h.neutral.seq S.nObjT) (R.nObjT.seq m.cT) where
  app X := m.bundleObjTI.app (R.nIncl X)
  natural f := m.bundleObjTI.natural (R.nIncl.map f)
  mul X Y := m.bundleObjTI.mul (R.nIncl X) (R.nIncl Y)
  unit := m.bundleObjTI.unit

@[instance_reducible]
def ofTI {n : Map R S} (k : n.Strong) (i : TI m.cT n.cT) :
    TI h.neutral k.neutral where
  app X := S.nSub.liftIso (isoObj (i.app (R.nObj X)))
  natural f := i.natural (R.nObj.map f)
  mul X Y := i.mul (R.nObj X) (R.nObj Y)
  unit := i.unit

@[instance_reducible]
def neutralSeqTI {n : Map S T} (k : n.Strong) :
    TI (h.seq k).neutral (h.neutral.seq k.neutral) where
  app _ := T.nSub.liftIso (isoObj (.refl _))
  natural f := (m.seqBundleTI n.toTMap).natural (R.nIncl.map f)
  mul X Y := (m.seqBundleTI n.toTMap).mul (R.nIncl X) (R.nIncl Y)
  unit := (m.seqBundleTI n.toTMap).unit

variable (R)
@[instance_reducible]
def neutralIdTI : TI (id_strong R).neutral (.id R.N) where
  app _ := R.nSub.liftIso (isoObj (.refl _))
  natural f := (idBundleTI R).natural (R.nIncl.map f)
  mul X Y := (idBundleTI R).mul (R.nIncl X) (R.nIncl Y)
  unit := (idBundleTI R).unit

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.Strong
