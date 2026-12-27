module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.PredBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.LengthDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.Defs

/-!
# Realization as subobjects — definitions

A `Chart` realizes predicate data via an additive functor to an abelian category.
`Ranked` is the key assumption for our existence theorem (`Realize.lean`).
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits BSD.SharedCat

universe t v u w

namespace BSD.H2.Pred

noncomputable section

variable {L : Type u} [Category.{v} L] [Preadditive L]
  {X : L → Type w} [∀ A, PartialOrder (X A)]
  (P : Pred X)

/-- An order isomorphism identifying carry conditions with ordinary inclusion
for subobjects of the images. Intended for `F` additive. -/
structure Chart {C : Type*} [Category C] [Abelian C] (F : L ⥤ C) where
  sub {A} : X A ≃o Subobject (F.obj A)
  carry_iff {A B} {x : X A} {f : A ⟶ B} {y : X B} :
    P.carry x f y ↔ (sub x).push (F.map f) ≤ sub y

/-- Realization as generators in a length category (with no tensor structure
required here). -/
structure Model (l : ∀ {A}, X A → ℝ) where
  C : Type t
  [cat : SmallCategory C]
  [ab : Abelian C]
  [length : Length C]
  F : L ⥤ C
  [additive : F.Additive]
  chart : P.Chart F
  size_sub {A} (x : X A) : size (chart.sub x) = l x
  generates (Y : C) :
    ∃ (A : L) (Z : C) (i : Z ⟶ F.obj A) (p : Z ⟶ Y), Mono i ∧ Epi p

attribute [instance] Model.cat Model.ab Model.length Model.additive

variable [∀ A, BoundedOrder (X A)]

/-- Bounded predicates with strictly monotone length and sorting. -/
structure Ranked (l : ∀ {A}, X A → ℝ) : Prop extends P.Bounded where
  strictMono {A} : StrictMono (l (A := A))
  len_bot (A) : l (⊥ : X A) = 0
  sorts {A B} (x : X A) (f : A ⟶ B) (y : X B) :
    ∃ k i, P.Sorts x f y k i ∧ l k + l i = l x + l y

end

end BSD.H2.Pred

end OAI.NumberTheory.BirchSwinnertonDyer
