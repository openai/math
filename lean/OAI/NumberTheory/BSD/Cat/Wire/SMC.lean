module

public import OAI.NumberTheory.BSD.Cat.SMC
public import OAI.NumberTheory.BSD.Cat.Wire.Parser

public section

namespace OAI.NumberTheory.BSD.Cat.Wire.SBridge

@[expose] section
noncomputable section

open SMC
open CategoryTheory MonoidalCategory

variable {C : SMC}

scoped instance cat : Category C.Obj where
  Hom := SMC.Obj.Hom
  id := SMC.Obj.id
  comp f g := g ∘ˢ f
  id_comp f := SMC.Obj.Hom.comp_id f
  comp_id f := SMC.Obj.Hom.id_comp f
  assoc f g h := (SMC.Obj.Hom.assoc h g f).symm

def iso {X Y : C.Obj} (f : X ≅ˢ Y) : X ≅ Y where
  hom := f.hom
  inv := f.inv
  hom_inv_id := f.inv_hom
  inv_hom_id := f.hom_inv

variable [C.Tensor]

local instance monStruct : MonoidalCategoryStruct C.Obj where
  tensorObj X Y := X ⊗ˢ Y
  whiskerLeft X _ _ f := X.id ⊗ʰ f
  whiskerRight f Y := f ⊗ʰ Y.id
  tensorHom f g := f ⊗ʰ g
  tensorUnit := C.unit
  associator X Y Z := iso (X.assoc Y Z)
  leftUnitor X := iso X.unitLeft
  rightUnitor X := iso X.unitRight

scoped instance mon : MonoidalCategory C.Obj :=
  MonoidalCategory.ofTensorHom Obj.id_tens_id
    (by intros; rfl) (by intros; rfl)
    (fun f g h i => (Obj.Hom.tens_comp h f i g).symm)
    (fun f g h => Obj.assoc_nat f g h)
    (fun f => Obj.unitLeft_nat f)
    (fun f => Obj.unitRight_nat f)
    (fun W X Y Z => by
      rw [← Category.assoc]
      exact Tensor.pentagon W X Y Z)
    Tensor.triangle

def auxBraid (X Y : C.Obj) : X ⊗ Y ≅ Y ⊗ X where
  hom := (X.braid Y).hom
  inv := (Y.braid X).hom
  hom_inv_id := Tensor.symmetry X Y
  inv_hom_id := Tensor.symmetry Y X

scoped instance sym : SymmetricCategory C.Obj where
  braiding X Y := iso (X.braid Y)
  braiding_naturality_right X _ _ f := Obj.braid_nat X.id f
  braiding_naturality_left f Y := Obj.braid_nat f Y.id
  hexagon_forward X Y Z := by
    rw [← Category.assoc, ← Category.assoc]
    exact Tensor.hexagon X Y Z
  hexagon_reverse X Y Z := by
    have h : (α_ Z X Y ≪≫ auxBraid Z (X ⊗ Y)) ≪≫ α_ X Y Z =
        ((auxBraid Z X ▷ᵢ Y) ≪≫ α_ X Z Y) ≪≫ (X ◁ᵢ auxBraid Z Y) :=
      Iso.ext (Tensor.hexagon Z X Y)
    exact congrArg Iso.inv h
  symmetry := Tensor.symmetry

end
end
end OAI.NumberTheory.BSD.Cat.Wire.SBridge

namespace OAI.NumberTheory.BSD.Cat.Wire.SMCTactic
open SMC Obj
open scoped SBridge CategoryTheory CategoryTheory.MonoidalCategory

/-! Translation lemmas (bridge instances on the mathlib side). -/

section
variable {C : SMC} {X Y Z : C.Obj}

theorem undo (e : X ≅ˢ Y) : e.hom ≫ e.inv = 𝟙 X :=
  (SBridge.iso e).hom_inv_id

theorem undoInv (e : X ≅ˢ Y) : e.inv ≫ e.hom = 𝟙 Y :=
  (SBridge.iso e).inv_hom_id

theorem compose (g : Y ⟶ˢ Z) (f : X ⟶ˢ Y) :
    @Eq (X ⟶ Z) (g ∘ˢ f) (f ≫ g) :=
  rfl

theorem trans (e : X ≅ˢ Y) (f : Y ≅ˢ Z) :
    @Eq (X ⟶ Z) ((e.trans f).hom) (e.hom ≫ f.hom) :=
  rfl

theorem transInv (e : X ≅ˢ Y) (f : Y ≅ˢ Z) :
    @Eq (Z ⟶ X) ((e.trans f).inv) (f.inv ≫ e.inv) :=
  rfl

end

section
variable {C : SMC} [C.Tensor] {X X' Y Y' : C.Obj}

theorem tensor (f : X ⟶ˢ X') (g : Y ⟶ˢ Y') :
    @Eq (X ⊗ Y ⟶ X' ⊗ Y') (f ⊗ʰ g) (f ⊗ₘ g) :=
  rfl

theorem iTensor (e : X ≅ˢ X') (f : Y ≅ˢ Y') :
    @Eq (X ⊗ Y ⟶ X' ⊗ Y') ((e.tens f).hom) (e.hom ⊗ₘ f.hom) :=
  rfl

theorem iTensorInv (e : X ≅ˢ X') (f : Y ≅ˢ Y') :
    @Eq (X' ⊗ Y' ⟶ X ⊗ Y) ((e.tens f).inv) (e.inv ⊗ₘ f.inv) :=
  rfl

end

meta def dict : Parse.Dict where
  category := ``SMC
  tensorInst := ``Tensor
  obj := ``Obj
  pair := ``Obj.tens
  pair' := ``Tensor.obj
  unit := ``SMC.unit
  unit' := ``Tensor.unit
  hom := ``Hom
  iso := ``Iso
  id := ``Obj.id
  comp := ``Hom.comp
  tensor := ``Hom.tens
  tensor' := ``Tensor.map
  iHom := ``Iso.hom
  iInv? := some ``Iso.inv
  symm := ``Iso.symm
  refl := ``Iso.refl
  trans := ``Iso.trans
  iTensor := ``Iso.tens
  assoc := ``Obj.assoc
  assoc' := ``Tensor.assoc
  braid := ``Obj.braid
  braid' := ``Tensor.braid
  left := ``Obj.unitLeft
  left' := ``Tensor.unitLeft
  right := ``Obj.unitRight
  right' := ``Tensor.unitRight
  u ls := ls.head!
  v ls := ls[1]!
  bridgeCat := ``SBridge.cat
  bridgeMon := ``SBridge.mon
  bridgeSym := ``SBridge.sym
  ext := ``Iso.ext
  undo inv := if inv then ``undoInv else ``undo
  eComp := ``compose
  eTensor := ``tensor
  eSymm inv := some (if inv then ``Iso.symm_inv else ``Iso.symm_hom)
  eRefl inv := if inv then ``Iso.refl_inv else ``Iso.refl_hom
  eTrans inv := if inv then ``transInv else ``trans
  eITensor inv := if inv then ``iTensorInv else ``iTensor

elab "smc_diagram" : tactic => Parse.eval dict false

/-- Like `smc_diagram`, additionally tries matching atoms with
reducible defeq (can be slower); still needs uniform tensor shape. -/
elab "smc_diagram!" : tactic => Parse.eval dict true

end OAI.NumberTheory.BSD.Cat.Wire.SMCTactic

/-! Smoke tests -/

open OAI.NumberTheory.BSD.Cat SMC Obj

variable {C : SMC} [C.Tensor] (X Y Z : C.Obj)

example (e : Y ≅ˢ Z) :
    let i := X.assoc C.unit Y
    i.trans (((Iso.refl X).tens (Y.unitLeft.trans e)).trans (X.braid Z)) =
      ((Z.braid X).trans (X.unitRight.symm.tens e.symm)).symm := by
  smc_diagram

example (e : X ≅ˢ Y) (f : Z ⟶ˢ Z) :
    (X.braid Z).inv ∘ˢ f ⊗ʰ e.inv ∘ˢ (Y.braid Z).hom ∘ˢ e.hom ⊗ʰ Z.id =
      X.id ⊗ʰ f := by
  smc_diagram

example (a : C.unit ⟶ˢ X) (b : X ⟶ˢ C.unit) (g : C.unit ⟶ˢ C.unit) :
    b ∘ˢ a ∘ˢ g = g ∘ˢ b ∘ˢ a := by
  smc_diagram
