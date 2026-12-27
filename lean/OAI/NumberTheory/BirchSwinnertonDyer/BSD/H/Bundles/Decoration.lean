module

public import Mathlib.CategoryTheory.Monoidal.Preadditive
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# Labels and decorations for the envelope construction
-/

@[expose] public section

noncomputable section

universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

namespace BSD.H.Bundles

variable (R : Type u) [SmallCategory R] [Preadditive R] [HasBinaryBiproducts R]
    [MonoidalCategory R] [SymmetricCategory R] [MonoidalPreadditive R]

attribute [local instance] preservesBinaryBiproduct_of_preservesBiproduct

/-- Symbols are objects of the label category together with a mark.
A specified relation of structural isomorphisms will witness invariance of degrees.
It is not required to be symmetric or transitive, nor closed under tensoring.
We require only capture of elementary rebracketings, swaps, unitors,
one distributivity comparison, one shear, and closure under adjoining
a symbol on the left in a direct sum.
-/
structure Decoration where
  Mark : R → Type u
  add {X Y} : Mark X → Mark Y → Mark (X ⊞ Y)
  mul {X Y} : Mark X → Mark Y → Mark (X ⊗ Y)
  one : Mark (𝟙_ R)
  Structural {X Y} : Mark X → Mark Y → (X ≅ Y) → Prop
  refl {X} (x : Mark X) : Structural x x (Iso.refl _)
  lift {X Y Z} (x : Mark X) {y : Mark Y} {z : Mark Z} {i : Y ≅ Z} :
    Structural y z i → Structural (add x y) (add x z) (biprod.mapIso (Iso.refl _) i)
  comm {X Y} (x : Mark X) (y : Mark Y) :
    Structural (add x y) (add y x) (biprod.braiding _ _)
  assoc {X Y Z} (x : Mark X) (y : Mark Y) (z : Mark Z) :
    Structural (add (add x y) z) (add x (add y z)) (biprod.associator _ _ _)
  shear {X} (x : Mark X) :
    Structural (add x x) (add x x) (Biprod.unipotentUpper (𝟙 X))
  left {X} (x : Mark X) : Structural (mul one x) x (λ_ X)
  right {X} (x : Mark X) : Structural (mul x one) x (ρ_ X)
  braid {X Y} (x : Mark X) (y : Mark Y) :
    Structural (mul x y) (mul y x) (β_ _ _)
  alpha {X Y Z} (x : Mark X) (y : Mark Y) (z : Mark Z) :
    Structural (mul (mul x y) z) (mul x (mul y z)) (α_ _ _ _)
  distrib {X Y Z} (x : Mark X) (y : Mark Y) (z : Mark Z) :
    Structural (mul (add x y) z) (add (mul x z) (mul y z)) ((tensorRight Z).mapBiprod X Y)

/-- No decorations; *all* isomorphisms are structural. -/
def Decoration.trivial : Decoration R where
  Mark _ := PUnit
  add _ _ := ⟨⟩
  mul _ _ := ⟨⟩
  one := ⟨⟩
  Structural _ _ _ := True
  refl := by intros; trivial
  lift := by intros; trivial
  comm := by intros; trivial
  assoc := by intros; trivial
  shear := by intros; trivial
  left := by intros; trivial
  right := by intros; trivial
  braid := by intros; trivial
  alpha := by intros; trivial
  distrib := by intros; trivial

end BSD.H.Bundles

end OAI.NumberTheory.BirchSwinnertonDyer
