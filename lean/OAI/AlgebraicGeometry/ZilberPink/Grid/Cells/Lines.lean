module

public import OAI.AlgebraicGeometry.ZilberPink.Grid.Cells.System

/-!
This follows the Hodge grid (§§L1–3) and wire calculus (§F) of the Zilber–Pink
manuscript and uses the formalization of *Arithmetic estimates*.
-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Grid
open OAI.NumberTheory.Transcendence.PeriodBounds

/-! Walking the integer grid. -/

namespace Lines

variable {i j : ℤ × ℤ}

def Step (i j : ℤ × ℤ) :=
  j = (i.1+1,i.2) ∨ j = (i.1,i.2+1)

theorem Step.le (s : Step i j) : i ≤ j := by
  rcases s with rfl|rfl <;> simp [Prod.le_def]

theorem walk (Q : ℤ × ℤ → Prop) (le : i ≤ j)
    (base : Q i)
    (step : ∀ x y, i ≤ x → Step x y → y ≤ j → Q x → Q y) :
    Q j := by
  have f (u : ℤ) (l : i.1 ≤ u) (r : u ≤ j.1) : Q (u,i.2) := by
    induction u, l using Int.leInduction with
    | base => exact base
    | succ v l ih =>
      exact step (v,i.2) _ ⟨l,le_rfl⟩ (.inl rfl) ⟨r,le.2⟩ (ih (by omega))
  have g (u : ℤ) (l : i.2 ≤ u) (r : u ≤ j.2) : Q (j.1,u) := by
    induction u, l using Int.leInduction with
    | base => exact f _ le.1 le_rfl
    | succ v l ih =>
      exact step (j.1,v) _ ⟨le.1,l⟩ (.inr rfl) ⟨le_rfl,r⟩ (ih (by omega))
  exact g _ le.2 le_rfl

end Lines

end OAI.AlgebraicGeometry.ZilberPink.Grid
