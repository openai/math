module

public import OAI.NumberTheory.BSD.Cat.BundleSeed
public import OAI.NumberTheory.BSD.Cat.Gen.Tensor
public import OAI.NumberTheory.BSD.C03.TensorMaps

/-!
# Tensor structure on the bundle seed

The two models are strict monoidal: both `unitIso` and `tensIso`
definitionally reflexivity. All primitive tensor operations on the
seed are as in the bundle API. Also the packed *object* is as in
the bundle API; for the packing iso we use the canonical map on the
arithmetic side.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.AC
open ShaFiniteness Stage
open scoped AddSeed

section Pack
variable {A : AC} [A.Tensor]

/-- Arithmetic projection through a fold. -/
def foldSeedObjIso :
    {n : ℕ} → (X : Fin n → A.Bundle) →
    (Cat.packFold Bundle.tens A.unit X).obj ≅ₒ Obj.fold (fun i => (X i).obj)
  | 0, _ => .refl _
  | _+1, X => (Obj.Iso.refl (X 0).obj).tens (foldSeedObjIso fun i => X i.succ)

/-- Library packing after projecting. -/
def packSeedIso {n : ℕ} (X : Fin n → A.Bundle) :
    Cat.packFold Bundle.tens A.unit X ≅ᵦ Bundle.pack X :=
  Bundle.ofIso _ _ ((foldSeedObjIso X).trans <| Obj.packFoldIso _)

end Pack

variable (A : AC) [A.Tensor]

instance : A.bundleSeed.Tensor where
  obj := Bundle.tens
  unit := A.unit
  map := Bundle.Hom.tens
  assoc X Y Z := (Bundle.assoc X Y Z).asSeed
  braid X Y := (Bundle.braid X Y).asSeed
  unitLeft X := (Bundle.unitLeft X).asSeed
  unitRight X := (Bundle.unitRight X).asSeed
  map_id := Bundle.id_tens_id
  map_comp := Bundle.Hom.tens_comp
  add_map := Bundle.Hom.add_tens
  map_add := Bundle.Hom.tens_add
  assoc_nat := Bundle.assoc_nat
  braid_nat := Bundle.braid_nat
  unitLeft_nat := Bundle.unitLeft_nat
  unitRight_nat := Bundle.unitRight_nat
  pentagon := Bundle.pentagon
  triangle := Bundle.triangle
  symmetry := Bundle.braid_braid
  hexagon := Bundle.hexagon
  packData X := ⟨Bundle.pack X, (packSeedIso X).asSeed⟩

instance : A.objModel.Monoidal where
  tens X Y := Obj.Iso.refl (A.objModel.obj X ⊗ₒ A.objModel.obj Y)
  unit := Obj.Iso.refl A.C.unit
  naturality _ _ := rfl
  assoc X Y Z := AddFun.Monoidal.assoc (F := AddFun.id A.C)
    (A.objModel.obj X) (A.objModel.obj Y) (A.objModel.obj Z)
  braid _ _ := rfl
  unitLeft X := AddFun.Monoidal.unitLeft (F := AddFun.id A.C) (A.objModel.obj X)
  unitRight X := AddFun.Monoidal.unitRight (F := AddFun.id A.C) (A.objModel.obj X)

theorem objModel_tensIso (X Y) :
    A.objModel.tensIso X Y =
      Obj.Iso.refl (A.objModel.obj X ⊗ₒ A.objModel.obj Y) := rfl

theorem objModel_unitIso :
    A.objModel.unitIso = Obj.Iso.refl A.C.unit := rfl

instance : A.fiberModel.Monoidal where
  tens X Y := Obj.Iso.refl (A.fiberModel.obj X ⊗ₒ A.fiberModel.obj Y)
  unit := Obj.Iso.refl A.G.unit
  naturality _ _ := rfl
  assoc X Y Z := AddFun.Monoidal.assoc (F := AddFun.id A.G)
    (A.fiberModel.obj X) (A.fiberModel.obj Y) (A.fiberModel.obj Z)
  braid _ _ := rfl
  unitLeft X := AddFun.Monoidal.unitLeft (F := AddFun.id A.G) (A.fiberModel.obj X)
  unitRight X := AddFun.Monoidal.unitRight (F := AddFun.id A.G) (A.fiberModel.obj X)

theorem fiberModel_tensIso (X Y) :
    A.fiberModel.tensIso X Y =
      Obj.Iso.refl (A.fiberModel.obj X ⊗ₒ A.fiberModel.obj Y) := rfl

theorem fiberModel_unitIso :
    A.fiberModel.unitIso = Obj.Iso.refl A.G.unit := rfl

end OAI.NumberTheory.BSD.AC
