module

public import OAI.NumberTheory.Langlands.AG.ExactBasic

/-!
# Cohomological δ-functors

Property that a family of additive functors admits natural connecting morphisms,
yielding long exact sequences. Typically used for abelian categories.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section
namespace OAI.NumberTheory.Langlands.AG

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]

/-- Data of long exact sequences. -/
structure LESData (H : ℕ → C ⥤ D) where
  add (n : ℕ) : (H n).Additive
  /-- Connecting morphisms. -/
  δ {A B C₀ : C} {f : A ⟶ B} {g : B ⟶ C₀} (s : SEPair f g) (n : ℕ) :
    (H n).obj C₀ ⟶ (H (n+1)).obj A
  naturality {A B C₀ : C} {f : A ⟶ B} {g : B ⟶ C₀}
    {A' B' C₀' : C} {f' : A' ⟶ B'} {g' : B' ⟶ C₀'}
    (s : SEPair f g) (s' : SEPair f' g') (n : ℕ)
    (a : A ⟶ A') (b : B ⟶ B') (c : C₀ ⟶ C₀')
    (hf : a ≫ f' = f ≫ b) (hg : b ≫ g' = g ≫ c) :
    (H n).map c ≫ δ s' n = δ s n ≫ (H (n+1)).map a
  mono {A B C₀ : C} {f : A ⟶ B} {g : B ⟶ C₀} (s : SEPair f g) :
    Mono ((H 0).map f)
  exact₁ {A B C₀ : C} {f : A ⟶ B} {g : B ⟶ C₀} (s : SEPair f g) (n : ℕ) :
    ExactPair (δ s n) ((H (n+1)).map f)
  exact₂ {A B C₀ : C} {f : A ⟶ B} {g : B ⟶ C₀} (s : SEPair f g) (n : ℕ) :
    ExactPair ((H n).map f) ((H n).map g)
  exact₃ {A B C₀ : C} {f : A ⟶ B} {g : B ⟶ C₀} (s : SEPair f g) (n : ℕ) :
    ExactPair ((H n).map g) (δ s n)

/-- Admits natural long exact sequences. -/
def LES (H : ℕ → C ⥤ D) : Prop := Nonempty (LESData H)

/-- Choose long exact sequences when they exist. -/
def LES.data {H : ℕ → C ⥤ D} (h : LES H) : LESData H := Classical.choice h

end OAI.NumberTheory.Langlands.AG
