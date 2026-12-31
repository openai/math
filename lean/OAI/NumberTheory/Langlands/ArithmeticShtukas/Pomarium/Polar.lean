module

public import OAI.NumberTheory.Langlands.TriCat.TriShift
public import OAI.NumberTheory.Langlands.LatticeModifications.Tree.Defs

/-!
# Row factorization principle on bright objects
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pomarium

open CategoryTheory

open LatticeModifications Tree

variable {V : Ac.{0}}

/-- Brightness to one unit below L. -/
def Bright (L : ℚ) (N : Node ((↑) : ℚ → ℝ) V) (A : N.Act) : Prop :=
  ∀ r, L - 1 ≤ r → N.Pure r A

/-- Descent at a bright tail. -/
structure Polar (L : ℚ) (N : Node ((↑) : ℚ → ℝ) V) : Prop where
  calm {A B} : Bright L N A → Bright L N B →
    ∀ k : ℤ, k < 0 → ∀ f : A ⟶ N.Act.shift B k, f = 0
  faithful {A B} : Bright L N A → Bright L N B →
    ∀ f g : A ⟶ B, (∀ r, L ≤ r → N.map r f = N.map r g) → f = g
  grid {A B C} : Bright L N A → Bright L N B → Bright L N C →
    ∀ {M : Type} (f : M → (A ⟶ B)) (g : M → (A ⟶ C)),
      (∀ r, L ≤ r → N.Good f r) →
      (∀ r, L ≤ r → Factors (N.row f r) (N.row g r)) →
      ∃ h, ∀ m, f m ≫ h = g m

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pomarium
