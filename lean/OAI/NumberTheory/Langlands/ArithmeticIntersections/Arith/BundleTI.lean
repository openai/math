module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.Id
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExtensionSeq
public import OAI.NumberTheory.Langlands.TensorTransformations
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BundleMap

/-!
# Compatibility of arithmetic maps with bundles at the functor level
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

variable {R S U : Arith}

namespace TMap

variable (m : TMap R S)

/-- Fiber comparison as tensor natural isomorphism. -/
def fiberTI : TI (m.cT.seq S.ηT) (R.ηT.seq m.gT) where
  toAI := m.fiber
  mul X Y := by
    change ((S.ηT.mul ..).hom ≫ₐ S.η.map (m.tc.mul X Y).hom) ≫ₐ _ = _
    rw [Mor.seq_assoc]
    exact m.fiber_mul X Y
  unit := by
    change (S.ηT.unit.hom ≫ₐ S.η.map m.tc.unit.hom) ≫ₐ _ = _
    rw [Mor.seq_assoc]
    exact m.fiber_unit

/-- Bundle image matches coherent image. Identity components. -/
def bundleObjTI : TI (m.bundleT.seq S.objT) (R.objT.seq m.cT) where
  app X := .refl _
  natural f := by exact (Mor.seq_aid (m.c.map (R.obj.map f))).trans (Mor.aid_seq _).symm
  mul X Y := by
    change (aid _ ≫ₐ (m.tc.mul (R.obj X) (R.obj Y)).hom) ≫ₐ aid _ =
      aid _ ⊗ₐ aid _ ≫ₐ (m.tc.mul (R.obj X) (R.obj Y)).hom ≫ₐ m.c.map (aid _)
    rw [tMap_aid, m.c.map_aid, Mor.seq_assoc]
  unit := by
    change (aid _ ≫ₐ m.tc.unit.hom) ≫ₐ aid _ = m.tc.unit.hom ≫ₐ m.c.map (aid _)
    rw [m.c.map_aid, Mor.aid_seq]

/-- Bundle image matches generic image. Identity components. -/
def bundleGenTI : TI (m.bundleT.seq S.genT) (R.genT.seq m.gT) where
  app X := .refl _
  natural := by
    intro X Y f
    exact (Mor.seq_aid _).trans ((m.bundle_map X Y f).trans (Mor.aid_seq _).symm)
  mul X Y := by
    let A : R.Bundle := X
    let B : R.Bundle := Y
    change (aid _ ≫ₐ ((m.bundle A).tensor (m.bundle B)).map (m.bundle (A.tensor B)) _) ≫ₐ
        aid _ =
      aid _ ⊗ₐ aid _ ≫ₐ (m.tg.mul A.gen B.gen).hom ≫ₐ m.g.map (aid _)
    erw [m.mul_hom, tMap_aid, m.g.map_aid, Mor.seq_assoc]
    rfl
  unit := by
    change (aid _ ≫ₐ S.unit.map (m.bundle R.unit) _) ≫ₐ aid _ =
      m.tg.unit.hom ≫ₐ m.g.map (aid _)
    erw [m.unit_hom, m.g.map_aid, Mor.aid_seq]
    rfl

/-- Induced bundle comparison given a coherent one. -/
def bundleTI {n : TMap R S} (c : TI m.cT n.cT) : TI m.bundleT n.bundleT where
  app X := isoObj (c.app (R.obj X))
  natural f := c.natural (R.obj.map f)
  mul X Y := c.mul (R.obj X) (R.obj Y)
  unit := c.unit

/-- Comparing twice-applied bundle with image under composite. -/
def seqBundleTI (n : TMap S U) : TI (m.seq n).bundleT (m.bundleT.seq n.bundleT) where
  app X := isoObj (.refl _)
  natural f := by
    exact (Mor.seq_aid (n.c.map (m.c.map (R.obj.map f)))).trans (Mor.aid_seq _).symm
  mul X Y := by
    change ((m.seq n).tc.mul (R.obj X) (R.obj Y)).hom ≫ₐ aid _ =
      aid _ ⊗ₐ aid _ ≫ₐ ((m.seq n).tc.mul (R.obj X) (R.obj Y)).hom
    rw [tMap_aid, Mor.seq_aid, Mor.aid_seq]
  unit := Mor.seq_aid (m.seq n).tc.unit.hom

end TMap

def Map.idBundleTI (R : Arith) : TI (id R).bundleT (TFun.id R.B) where
  app X := isoObj (.refl _)
  natural f := by exact (Mor.seq_aid (R.obj.map f)).trans (Mor.aid_seq _).symm
  mul X Y := by
    change aid (R.obj X ⊗ₒ R.obj Y) ≫ₐ aid _ = aid _ ⊗ₐ aid _ ≫ₐ aid _
    rw [tMap_aid]
  unit := Mor.seq_aid (aid (tUnit R.C))

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
