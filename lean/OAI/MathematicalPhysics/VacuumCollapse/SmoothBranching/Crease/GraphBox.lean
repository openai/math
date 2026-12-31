module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManBase

/-!
# Lipschitz boundary charts
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Crease

set_option autoImplicit false

public section

open Set
open scoped ContDiff NNReal

variable {N : Mfd 4}

/-- A boundary presented as a Lipschitz graph. -/
structure GraphBox (P M : Set N) where
  e : OpenPartialHomeomorph N (ℝ × V 3)
  sub : e.source ⊆ P
  cd : ∀ {y}, y ∈ e.source → CdAt N (line ×ᵐ flat 3) ∞ e y
  cd_symm : ∀ {b}, b ∈ e.target → CdAt (line ×ᵐ flat 3) N 1 e.symm b
  Ω : Set (V 3)
  u : V 3 → ℝ
  K : ℝ≥0
  openΩ : IsOpen Ω
  lip : LipschitzOnWith K u Ω
  proj : ∀ {y}, y ∈ e.source → (e y).2 ∈ Ω
  graph : ∀ {a}, a ∈ Ω → (u a, a) ∈ e.target
  sep : ∀ {y}, y ∈ e.source →
    (y ∈ M ↔ (e y).1 < u (e y).2) ∧ (y ∈ frontier M ↔ (e y).1 = u (e y).2)

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Crease
