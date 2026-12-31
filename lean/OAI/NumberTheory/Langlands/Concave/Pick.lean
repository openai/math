module

public import OAI.NumberTheory.Langlands.Concave
import Mathlib.Tactic.Linarith

/-!
# Choosing an objective finite at a specified point
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Concave

variable {X : Type*} [PseudoMetricSpace X]

/-- Constant (finite) objective. -/
def constant [Nonempty X] (r : ℝ) : Concave X where
  dom := Set.univ
  val _ := r
  nonempty := Set.univ_nonempty
  concave := ⟨fun _ _ _ _ _ _ _ => trivial, fun _ _ _ _ _ _ _ => by linarith⟩
  isClosed a := by
    by_cases h : a ≤ r <;> simp [h]

open Classical in
/-- Choose an objective finite at x, satisfying P if possible. -/
def pickAt (x : X) (P : Concave X → Prop) : Concave X :=
  letI : Nonempty X := ⟨x⟩
  if h : ∃ f : Concave X, x ∈ f.dom ∧ P f then h.choose else constant 0

theorem pickAt_mem (x : X) (P : Concave X → Prop) : x ∈ (pickAt x P).dom := by
  unfold pickAt
  split
  · rename_i h
    exact h.choose_spec.1
  · trivial

theorem pickAt_spec (x : X) {P : Concave X → Prop}
    (h : ∃ f : Concave X, x ∈ f.dom ∧ P f) : P (pickAt x P) := by
  unfold pickAt
  split
  · exact h.choose_spec.2
  · contradiction

end OAI.NumberTheory.Langlands.Concave
