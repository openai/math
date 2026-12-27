module

public import Mathlib.CategoryTheory.Preadditive.Opposite
public import Mathlib.CategoryTheory.Linear.Basic

/-!
# Opposite of a linear category
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory
open _root_.CategoryTheory

variable {C : Type*} [Category* C] [Preadditive C] {R : Type*} [Semiring R] [Linear R C]

instance (priority := low) : Linear R Cᵒᵖ where
  homModule X Y := fast_instance% _root_.AddEquiv.module R
    { opEquiv X Y with map_add' := unop_add C }
  smul_comp _ _ _ r f g := Quiver.Hom.unop_inj (Linear.comp_smul _ _ _ g.unop r f.unop)
  comp_smul _ _ _ f r g := Quiver.Hom.unop_inj (Linear.smul_comp _ _ _ r g.unop f.unop)

@[simp] theorem unop_smul {X Y : Cᵒᵖ} (r : R) (f : X ⟶ Y) :
    (r • f).unop = r • f.unop := rfl

@[simp] theorem op_smul {X Y : C} (r : R) (f : X ⟶ Y) :
    (r • f).op = r • f.op := rfl

end OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory
