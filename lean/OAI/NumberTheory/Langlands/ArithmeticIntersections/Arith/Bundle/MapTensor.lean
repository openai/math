module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Map

/-!
# Generic fibers on structural tensor maps
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle

open scoped Ac

variable {R : Arith} (A B C : R.Bundle)

theorem map_inv_of_hom {f : IsoA A.obj B.obj} {g : IsoA A.gen B.gen}
    (h : A.map B f.hom = g.hom) : B.map A f.inv = g.inv := by
  have : A.mapIso B f = g := IsoA.ext h
  rw [← this, mapIso_inv]

private theorem tensor_map_eq
    {f : Mor (A.obj ⊗ₒ B.obj) C.obj} {g : Mor (A.gen ⊗ₒ B.gen) C.gen}
    (h : (R.ηT.mul _ _).hom ≫ₐ R.η.map f ≫ₐ C.iso.hom = A.iso.hom ⊗ₐ B.iso.hom ≫ₐ g) :
    (A.tensor B).map C f = g := by
  rw [map_eq_iff]
  apply (R.ηT.mul A.obj B.obj).hom_isIso.cancel_left.mp
  rw [h, ← mul_iso_tensor, Mor.seq_assoc]

private theorem wrIso {X Y : R.G} (f : IsoA X Y) (Z : R.G) : (f.hom ▷ₐ Z).IsIso :=
  (f.tensor (IsoA.refl Z)).hom_isIso

private theorem wlIso {X Y : R.G} (Z : R.G) (f : IsoA X Y) : (Z ◁ₐ f.hom).IsIso :=
  ((IsoA.refl Z).tensor f).hom_isIso

private theorem reassoc₃ {V W X Y Z : R.G}
    (f : Mor V W) (g : Mor W X) (h : Mor X Y) (i : Mor Y Z) :
    f ≫ₐ g ≫ₐ h ≫ₐ i = (f ≫ₐ g ≫ₐ h) ≫ₐ i := by simp

theorem η_unit (R : Arith) : R.ηT.unit.hom ≫ₐ R.unit.iso.hom = aid _ := IsoA.hom_inv _

@[simp]
theorem map_tBraid_hom :
    (A.tensor B).map (B.tensor A) (tBraid A.obj B.obj).hom =
      (tBraid A.gen B.gen).hom := by
  apply tensor_map_eq
  rw [← Mor.seq_assoc, R.ηT.braid, Mor.seq_assoc, mul_iso_tensor, tBraid_nat]

@[simp]
theorem map_tBraid_inv :
    (B.tensor A).map (A.tensor B) (tBraid A.obj B.obj).inv =
      (tBraid A.gen B.gen).inv :=
  map_inv_of_hom _ _ (map_tBraid_hom A B)

@[simp]
theorem map_tAssoc_hom :
    ((A.tensor B).tensor C).map (A.tensor (B.tensor C)) (tAssoc A.obj B.obj C.obj).hom =
      (tAssoc A.gen B.gen C.gen).hom := by
  apply tensor_map_eq
  apply (wrIso (R.ηT.mul A.obj B.obj) (R.η C.obj)).cancel_left.mp
  rw (transparency := .instances) [reassoc₃, R.ηT.assoc, Mor.seq_assoc, Mor.seq_assoc,
    A.mul_iso_tensor (B.tensor C), tMap_seq_tMap,
    Mor.aid_seq, mul_iso_tensor]
  symm
  rw [← Mor.seq_assoc, tMap_seq_tMap, mul_iso_tensor, Mor.aid_seq, tAssoc_nat]

@[simp]
theorem map_tAssoc_inv :
    (A.tensor (B.tensor C)).map ((A.tensor B).tensor C) (tAssoc A.obj B.obj C.obj).inv =
      (tAssoc A.gen B.gen C.gen).inv :=
  map_inv_of_hom _ _ (map_tAssoc_hom A B C)

@[simp]
theorem map_tLUnit_hom :
    (R.unit.tensor A).map A (tLUnit A.obj).hom =
      (tLUnit A.gen).hom := by
  apply tensor_map_eq
  apply (wrIso R.ηT.unit (R.η A.obj)).cancel_left.mp
  rw (transparency := .instances) [reassoc₃, R.ηT.lunit]
  symm
  rw [← Mor.seq_assoc, tMap_seq_tMap, η_unit, Mor.aid_seq, tLUnit_nat]

@[simp]
theorem map_tLUnit_inv :
    A.map (R.unit.tensor A) (tLUnit A.obj).inv =
      (tLUnit A.gen).inv :=
  map_inv_of_hom _ _ (map_tLUnit_hom A)

@[simp]
theorem map_tRUnit_hom :
    (A.tensor R.unit).map A (tRUnit A.obj).hom =
      (tRUnit A.gen).hom := by
  apply tensor_map_eq
  apply (wlIso (R.η A.obj) R.ηT.unit).cancel_left.mp
  rw (transparency := .instances) [reassoc₃, R.ηT.runit]
  symm
  rw [← Mor.seq_assoc, tMap_seq_tMap, η_unit, Mor.aid_seq, tRUnit_nat]

@[simp]
theorem map_tRUnit_inv :
    A.map (A.tensor R.unit) (tRUnit A.obj).inv =
      (tRUnit A.gen).inv :=
  map_inv_of_hom _ _ (map_tRUnit_hom A)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle
