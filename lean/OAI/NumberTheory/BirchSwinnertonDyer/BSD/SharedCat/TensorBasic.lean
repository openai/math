module

public import Mathlib.CategoryTheory.Monoidal.Preadditive
public import Mathlib.CategoryTheory.Limits.Constructions.EpiMono

/-!
# Exact tensor products
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat

open CategoryTheory Limits MonoidalCategory

variable (C : Type*) [Category* C] [MonoidalCategory C]

/-- The tensor product is right exact in each variable. -/
class TensorRightExact : Prop where
  leftColim (X : C) : PreservesFiniteColimits (tensorLeft X)
  rightColim (X : C) : PreservesFiniteColimits (tensorRight X)

variable {C} in
/-- Tensoring with `X` is left exact on both sides. -/
class TensorFlat (X : C) : Prop where
  leftLim : PreservesFiniteLimits (tensorLeft X)
  rightLim : PreservesFiniteLimits (tensorRight X)

/-- The tensor product is exact in each variable. -/
class TensorExact : Prop extends TensorRightExact C where
  flat (X : C) : TensorFlat X

attribute [instance] TensorFlat.leftLim TensorFlat.rightLim
  TensorRightExact.leftColim TensorRightExact.rightColim
attribute [instance] TensorExact.flat

namespace TensorExact

attribute [local instance] preservesBinaryBiproducts_of_preservesBinaryCoproducts in
instance (priority := low) [TensorRightExact C] [Preadditive C] [HasFiniteProducts C] :
    MonoidalPreadditive C :=
  haveI : HasZeroObject C := hasZeroObject_of_hasTerminal_object
  haveI : HasBinaryBiproducts C := HasBinaryBiproducts.of_hasBinaryProducts
  haveI (X : C) : (tensorLeft X).Additive :=
    Functor.additive_of_preservesBinaryBiproducts _
  haveI (X : C) : (tensorRight X).Additive :=
    Functor.additive_of_preservesBinaryBiproducts _
  { whiskerLeft_zero := fun {X _ _} => (tensorLeft X).map_zero _ _
    zero_whiskerRight := fun {X _ _} => (tensorRight X).map_zero _ _
    whiskerLeft_add := fun {X _ _} _ _ => (tensorLeft X).map_add
    add_whiskerRight := fun {X _ _} _ _ => (tensorRight X).map_add }

variable {C}

instance (X : C) [TensorFlat X] {Y Z : C} (f : Y ⟶ Z) [Mono f] : Mono (X ◁ f) :=
  (tensorLeft X).map_mono _

instance (X : C) [TensorFlat X] {Y Z : C} (f : Y ⟶ Z) [Mono f] : Mono (f ▷ X) :=
  (tensorRight X).map_mono _

instance {W X Y Z : C} [TensorFlat X] [TensorFlat Y] (f : W ⟶ X) (g : Y ⟶ Z)
    [Mono f] [Mono g] : Mono (f ⊗ₘ g) := by
  rw [tensorHom_def]
  infer_instance

variable [TensorRightExact C]

instance (X : C) {Y Z : C} (f : Y ⟶ Z) [Epi f] : Epi (X ◁ f) :=
  (tensorLeft X).map_epi _

instance (X : C) {Y Z : C} (f : Y ⟶ Z) [Epi f] : Epi (f ▷ X) :=
  (tensorRight X).map_epi _

instance {W X Y Z : C} (f : W ⟶ X) (g : Y ⟶ Z) [Epi f] [Epi g] : Epi (f ⊗ₘ g) := by
  rw [tensorHom_def]
  infer_instance

end TensorExact
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat
