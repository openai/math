module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles.Envelope.Interval.IntervalCategory
public import Mathlib.Algebra.Order.Monoid.Prod

/-!
# Seed from the presentation construction
-/

@[expose] public section

noncomputable section

universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

namespace BSD.H.Bundles

namespace Envelope

open SharedCat

variable {R G : Type u}
    [SmallCategory R] [Preadditive R] [HasBinaryBiproducts R]
    [MonoidalCategory R] [SymmetricCategory R] [MonoidalPreadditive R]
    [SmallCategory G] [Abelian G] [Length G]
    {D : Decoration R} {F : R ⥤ G} [F.Additive]
    {s : Scheme D F}

abbrev Weight := ℝ ×ₗ ℝ
abbrev rankPart (v : Weight) := (ofLex v).1
abbrev degreePart (v : Weight) := (ofLex v).2

/--
Interface at the end of the presentations/Serre quotient construction.
We will use this to construct the arithmetic category.
-/
structure Seed (s : Scheme D F) where
  C₀ : Type u
  [cat : SmallCategory C₀]
  [abelian : Abelian C₀]

  j₀ : Interval s ⥤ C₀
  η₀ : C₀ ⥤ G
  point : Interval.generic s ≅ j₀ ⋙ η₀
  [left_j₀ : PreservesFiniteLimits j₀]
  [left_η₀ : PreservesFiniteLimits η₀]
  [right_η₀ : PreservesFiniteColimits η₀]
  span₀ {X A} (f : X ⟶ j₀.obj A) :
    ∃ (B : Interval s) (p : j₀.obj B ⟶ X) (g : B ⟶ A), Epi p ∧ p ≫ f = j₀.map g

  weight₀ : Len C₀ Weight
  faithful₀ : weight₀.Faithful
  rank₀ (X : C₀) : rankPart (weight₀ X) = len (η₀.obj X)
  degree₀ (A : Interval s) : degreePart (weight₀ (j₀.obj A)) = A.d

attribute [instance] Seed.cat Seed.abelian Seed.left_j₀ Seed.left_η₀ Seed.right_η₀

end Envelope
end BSD.H.Bundles

end OAI.NumberTheory.BirchSwinnertonDyer
