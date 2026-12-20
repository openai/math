module

public import OAI.NumberTheory.BSD.Cat.Tensor
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# Symmetric monoidal category bridge

Scoped instances in `OAI.NumberTheory.BSD.Cat.Wire.Bridge`. Primarily for the
interchange/zip laws.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage
open CategoryTheory MonoidalCategory

namespace OAI.NumberTheory.BSD.Cat.Wire.Bridge

variable {C : Stage}

scoped instance : Category C.Obj where
  Hom := Stage.Obj.Hom
  id := Stage.Obj.id
  comp f g := g ∘ₒ f
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

def iso {X Y : C.Obj} (f : X ≅ₒ Y) : X ≅ Y where
  hom := f.hom
  inv := f.symm.hom
  hom_inv_id := Obj.Hom.ext f.symm_apply_apply
  inv_hom_id := Obj.Hom.ext f.apply_symm_apply

variable [C.Tensor]

local instance monStruct : MonoidalCategoryStruct C.Obj where
  tensorObj X Y := X ⊗ₒ Y
  whiskerLeft X _ _ f := X.id ⊗ₕ f
  whiskerRight f Y := f ⊗ₕ Y.id
  tensorHom f g := f ⊗ₕ g
  tensorUnit := C.unit
  associator X Y Z := iso (X.assoc Y Z)
  leftUnitor X := iso X.unitLeft
  rightUnitor X := iso X.unitRight

scoped instance : MonoidalCategory C.Obj :=
  MonoidalCategory.ofTensorHom Obj.id_tens_id
    (by intros; rfl) (by intros; rfl)
    (fun f g h i => (Obj.Hom.tens_comp h f i g).symm)
    (fun f g h => Obj.assoc_nat f g h)
    (fun f => Obj.unitLeft_nat f)
    (fun f => Obj.unitRight_nat f)
    Tensor.pentagon Tensor.triangle

def auxBraid (X Y : C.Obj) : X ⊗ Y ≅ Y ⊗ X where
  hom := (X.braid Y).hom
  inv := (Y.braid X).hom
  hom_inv_id := Tensor.symmetry X Y
  inv_hom_id := Tensor.symmetry Y X

scoped instance : SymmetricCategory C.Obj where
  braiding X Y := iso (X.braid Y)
  braiding_naturality_right X _ _ f := Obj.braid_nat X.id f
  braiding_naturality_left f Y := Obj.braid_nat f Y.id
  hexagon_forward := Tensor.hexagon
  hexagon_reverse X Y Z := by
    have h : α_ Z X Y ≪≫ auxBraid Z (X ⊗ Y) ≪≫ α_ X Y Z =
        (auxBraid Z X ▷ᵢ Y) ≪≫ α_ X Z Y ≪≫ (X ◁ᵢ auxBraid Z Y) :=
      Iso.ext (Tensor.hexagon Z X Y)
    exact congrArg Iso.inv h
  symmetry := Tensor.symmetry

end OAI.NumberTheory.BSD.Cat.Wire.Bridge
