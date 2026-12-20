module

public import OAI.NumberTheory.BSD.Cat.Wire.Bridge
public import OAI.NumberTheory.BSD.Cat.Wire.Parser
import OAI.NumberTheory.BSD.Cat.Exact
import OAI.NumberTheory.BSD.Cat.TensorBasic

public section

namespace OAI.NumberTheory.BSD.Cat.Wire.StageTactic
open ShaFiniteness Stage Obj
open scoped Bridge CategoryTheory CategoryTheory.MonoidalCategory

/-! Translation lemmas (bridge instances on the mathlib side). -/

section
variable {C : Stage} {X Y Z : C.Obj}

theorem ext (e f : X ≅ₒ Y) (h : e.hom = f.hom) : e = f :=
  Iso.ext_hom h

theorem undo (e : X ≅ₒ Y) : e.hom ≫ e.symm.hom = 𝟙 X :=
  (Bridge.iso e).hom_inv_id

theorem undoInv (e : X ≅ₒ Y) : e.symm.hom ≫ e.hom = 𝟙 Y :=
  (Bridge.iso e).inv_hom_id

theorem compose (g : Y ⟶ₒ Z) (f : X ⟶ₒ Y) :
    @Eq (X ⟶ Z) (g ∘ₒ f) (f ≫ g) :=
  rfl

theorem refl (X : C.Obj) : (Iso.refl X).hom = X.id :=
  rfl

theorem reflInv (X : C.Obj) : (Iso.refl X).symm.hom = X.id :=
  congrArg Iso.hom (Iso.symm_refl X)

theorem symmInv (e : X ≅ₒ Y) : e.symm.symm.hom = e.hom :=
  congrArg Iso.hom (Iso.symm_symm e)

theorem trans (e : X ≅ₒ Y) (f : Y ≅ₒ Z) :
    @Eq (X ⟶ Z) ((e.trans f).hom) (e.hom ≫ f.hom) :=
  rfl

theorem transInv (e : X ≅ₒ Y) (f : Y ≅ₒ Z) :
    @Eq (Z ⟶ X) ((e.trans f).symm.hom) (f.symm.hom ≫ e.symm.hom) :=
  congrArg Iso.hom (Iso.symm_trans e f)

end

section
variable {C : Stage} [C.Tensor] {X X' Y Y' : C.Obj}

theorem tensor (f : X ⟶ₒ X') (g : Y ⟶ₒ Y') :
    @Eq (X ⊗ Y ⟶ X' ⊗ Y') (f ⊗ₕ g) (f ⊗ₘ g) :=
  rfl

theorem iTensor (e : X ≅ₒ X') (f : Y ≅ₒ Y') :
    @Eq (X ⊗ Y ⟶ X' ⊗ Y') ((e.tens f).hom) (e.hom ⊗ₘ f.hom) :=
  rfl

theorem iTensorInv (e : X ≅ₒ X') (f : Y ≅ₒ Y') :
    @Eq (X' ⊗ Y' ⟶ X ⊗ Y) ((e.tens f).symm.hom) (e.symm.hom ⊗ₘ f.symm.hom) :=
  congrArg Iso.hom (Iso.tens_symm e f)

end

meta def dict : Parse.Dict where
  category := ``Stage
  tensorInst := ``Tensor
  obj := ``Obj
  pair := ``Obj.tens
  pair' := ``Tensor.obj
  unit := ``Stage.unit
  unit' := ``Tensor.unit
  hom := ``Hom
  iso := ``Iso
  id := ``Obj.id
  comp := ``Hom.comp
  tensor := ``Hom.tens
  tensor' := ``Tensor.map
  iHom := ``Iso.hom
  iInv? := none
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
  u _ := 2
  v _ := 1
  bridgeCat := ``Bridge.instCategoryObj
  bridgeMon := ``Bridge.instMonoidalCategoryObj
  bridgeSym := ``Bridge.instSymmetricCategoryObj
  ext := ``ext
  undo inv := if inv then ``undoInv else ``undo
  eComp := ``compose
  eTensor := ``tensor
  eSymm inv := if inv then some ``symmInv else none
  eRefl inv := if inv then ``reflInv else ``refl
  eTrans inv := if inv then ``transInv else ``trans
  eITensor inv := if inv then ``iTensorInv else ``iTensor

elab "string_diagram" : tactic => Parse.eval dict false

/-- Like `string_diagram`, additionally tries matching atoms with
reducible defeq (can be slower); still needs uniform tensor shape. -/
elab "string_diagram!" : tactic => Parse.eval dict true

end OAI.NumberTheory.BSD.Cat.Wire.StageTactic

/-! Smoke tests -/

open OAI.NumberTheory.ShaFiniteness Stage Obj

variable {C : Stage} [C.Tensor] (W X Y Z : C.Obj)

example : (X ⊗ₒ Y).id = X.id ⊗ₕ Y.id := by
  string_diagram

example :
    (X.braid Y).symm = Y.braid X := by
  string_diagram

example (e : X ≅ₒ Y) :
    e.symm.trans e = .refl _ := by
  string_diagram

example :
    (((Iso.refl _).trans X.unitLeft).trans X.unitRight.symm).symm =
      (X.braid C.unit) := by
  string_diagram

example (f : X ⟶ₒ Y) (g : W ≅ₒ Z) :
    (Y.braid W).hom ∘ₒ f ⊗ₕ g.symm.hom = g.symm.hom ⊗ₕ f ∘ₒ (X.braid Z).hom := by
  string_diagram

example (a : W ⟶ₒ W) (b : X ⟶ₒ X) (c : Y ⟶ₒ Y ⊗ₒ Y) :
    (a ⊗ₕ b) ⊗ₕ c =
    (W.assoc X _).symm.hom ∘ₒ a ⊗ₕ b ⊗ₕ (Y ⊗ₒ Y).id ∘ₒ (W.assoc X _).hom ∘ₒ
      (W.id ⊗ₕ X.id) ⊗ₕ c := by
  string_diagram

example (e : X ≅ₒ Y) (f : W ≅ₒ Z) :
    let i := e.tens f
    i.trans ((e.tens (.refl _)).symm.trans (((Iso.refl _).tens f).symm.symm.symm)) =
      (Iso.refl _).symm := by
  string_diagram

example (e : C.unit ≅ₒ X) (f : Y ⟶ₒ Y) (g : W ⟶ₒ W) :
    (e.hom ⊗ₕ f ⊗ₕ g) ∘ₒ (e.symm.hom ⊗ₕ Y.id ⊗ₕ g) =
    X.id ⊗ₕ f ⊗ₕ (g ∘ₒ g) := by
  string_diagram
