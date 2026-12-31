module

public import Mathlib.Analysis.Normed.Module.Basic

/-!
# Lipschitz domains via local common cone condition

We allow open or closed domains (or arbitrary treatment of the boundary).
The formulation makes stability under complement, intersections with common
inward direction, and uniform quantitative control convenient.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Uniform inward cone condition at `x` in direction `v`, with size parameter `δ`.
Every small shift in directions near `v` takes the closure locally into the interior. -/
def InwardAt (s : Set E) (x v : E) (δ : ℝ) : Prop :=
  ∀ y ∈ closure s, dist y x ≤ δ →
  ∀ w, dist w v ≤ δ →
  ∀ t ∈ Ioc (0 : ℝ) δ, y + t • w ∈ interior s

/-- A strictly inward direction. -/
def Inward (s : Set E) (x v : E) : Prop :=
  ∃ δ > (0 : ℝ), InwardAt s x v δ

/-- Locally Lipschitz domain. Not required open, closed, connected, bounded or nonempty. -/
def LipDomain (s : Set E) : Prop :=
  ∀ x ∈ closure s, ∃ v, Inward s x v

/-- Family of sets with uniform quantitative common cone condition.
Allows empty members. -/
def CommonCones (family : Set (Set E)) (δ : ℝ) : Prop :=
  ∀ x, ∃ v, ‖v‖ ≤ 1 ∧ ∀ s ∈ family, InwardAt s x v δ

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
