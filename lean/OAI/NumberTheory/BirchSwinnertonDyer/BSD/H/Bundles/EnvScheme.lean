module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles.Decoration
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles.Degree
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.LengthDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.Defs

/-!
# Expression degrees
-/

@[expose] public section

noncomputable section

universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

namespace BSD.H.Bundles

open SharedCat

variable {R G : Type u}
    [SmallCategory R] [Preadditive R] [HasBinaryBiproducts R]
    [MonoidalCategory R] [SymmetricCategory R] [MonoidalPreadditive R]
    [SmallCategory G] [Abelian G] [Length G]
    (D : Decoration R) (F : R ⥤ G)

/-- Extend cuts on two labels into the sum. -/
def sumCut {X Y : R} (a : Subobject (F.obj X)) (b : Subobject (F.obj Y)) :
    Subobject (F.obj (X ⊞ Y)) :=
  a.push (F.map biprod.inl) ⊔ b.push (F.map biprod.inr)

/-- Graph of a generic map between symbols. -/
def graphCut {X Y : R} (f : F.obj X ⟶ F.obj Y) : Subobject (F.obj (X ⊞ Y)) :=
  imageSubobject (F.map biprod.inl + f ≫ F.map biprod.inr)

/-- Degree on the subobjects of each expression, compatible with the direct sum
and invariant under structural isomorphisms.

For realization as arithmetic bundles we will require a tensor
compatibility too (`Scheme.Framed`).
-/
structure Scheme [F.Additive] where
  degree {X : R} (x : D.Mark X) : Degree (Subobject (F.obj X))
  sum {X Y : R} (x : D.Mark X) (y : D.Mark Y) (a b) :
    degree (D.add x y) (sumCut F a b) = degree x a + degree y b
  invariant {X Y : R} {x : D.Mark X} {y : D.Mark Y} {i : X ≅ Y} :
    D.Structural x y i → ∀ a, degree y (a.push (F.map i.hom)) = degree x a

variable [MonoidalCategory G] [F.LaxMonoidal]

open Functor.LaxMonoidal

/-- Extend one cut as a cylinder to a product, first-input version. -/
def leftCut {X : R} (Y : R) (a : Subobject (F.obj X)) :
    Subobject (F.obj (X ⊗ Y)) :=
  imageSubobject (a.arrow ▷ F.obj Y ≫ μ F X Y)

/-- Extend one cut as a cylinder to a product, second-input version. -/
def rightCut (X : R) {Y : R} (b : Subobject (F.obj Y)) :
    Subobject (F.obj (X ⊗ Y)) :=
  imageSubobject (F.obj X ◁ b.arrow ≫ μ F X Y)

end BSD.H.Bundles

end OAI.NumberTheory.BirchSwinnertonDyer
