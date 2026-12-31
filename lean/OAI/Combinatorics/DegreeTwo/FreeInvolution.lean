module

public import Mathlib.Logic.Function.Basic
public import Mathlib.Logic.Relation
import Mathlib.Data.Nat.Find

/-!
# Free involutions on graphs of maximum degree two

If the graph is connected and the involution never interchanges adjacent vertices,
every vertex has two distinct neighbors.

Choose a vertex minimizing the distance to its image. A shortest path to the image
and its translate supply two distinct neighbors. Both neighbors also minimize that
distance. The degree bound then lets us propagate the conclusion across the graph.
-/

public section

namespace OAI.Combinatorics.DegreeTwo

open Relation

variable {α : Type*} (r : α → α → Prop)

/-- Relation powers. -/
private def Steps : ℕ → α → α → Prop
  | 0 => Eq
  | n + 1 => Comp r (Steps n)

private lemma steps_last {n : ℕ} {x y : α} :
    Steps r (n + 1) x y ↔ Comp (Steps r n) r x y := by
  suffices Steps r (n + 1) = Comp (Steps r n) r by rw [this]
  induction n with
  | zero => simp [Steps]
  | succ n ih => exact (congrArg (Comp r) ih).trans comp_assoc.symm

private lemma steps_exists {x y : α} (h : ReflTransGen r x y) : ∃ n, Steps r n x y := by
  induction h with
  | refl => exact ⟨0, rfl⟩
  | tail _ h ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨n + 1, (steps_last r).2 ⟨_, hn, h⟩⟩

private lemma steps_reverse {n} {x y : α} (f : α → α)
    (hf : ∀ {x y}, r x y → r (f y) (f x)) (h : Steps r n x y) :
    Steps r n (f y) (f x) := by
  induction n generalizing x with
  | zero => cases h; rfl
  | succ n ih =>
    obtain ⟨z, h₁, h₂⟩ := h
    exact (steps_last r).2 ⟨_, ih h₂, hf h₁⟩

/-- In a connected graph of degree at most two with a free involution without edge
inversions, each vertex has degree two. -/
theorem exists_neighbors_of_free_involution
    (hs : ∀ {x y}, r x y → r y x)
    (hc : ∀ x y, ReflTransGen r x y)
    (deg : ∀ {x a b c}, r x a → r x b → r x c → a ≠ b → c = a ∨ c = b)
    (f : α → α) (fi : Function.Involutive f)
    (fm : ∀ {x y}, r x y → r (f x) (f y))
    (free : ∀ x, x ≠ f x)
    (sep : ∀ x, ¬r x (f x)) (x : α) :
    ∃ a b, r x a ∧ r x b ∧ a ≠ b := by
  classical
  -- Minimize distance to mate globally.
  let P (n : ℕ) := ∃ x, Steps r n x (f x)
  have ex : ∃ n, P n := by
    obtain ⟨n, h⟩ := steps_exists r (hc x (f x))
    exact ⟨n, x, h⟩
  obtain ⟨n, ⟨z, start⟩, min⟩ : ∃ n, P n ∧ ∀ m < n, ¬P m :=
    ⟨Nat.find ex, Nat.find_spec ex, fun _ => Nat.find_min ex⟩
  rcases n with _ | _ | n
  · exact (free _ start).elim
  · obtain ⟨_, h, h'⟩ := start
    cases h'
    exact (sep _ h).elim
  let shortest (y : α) := Steps r (n + 2) y (f y)
  -- Rotate the path (or its reverse through the involution).
  have two {y} (path : shortest y) : ∃ a b, r y a ∧ r y b ∧ a ≠ b ∧ shortest a ∧ shortest b := by
    obtain ⟨a, ha, p⟩ := path
    obtain ⟨m, q, end_edge⟩ := (steps_last r).1 p
    have hb := hs (fm end_edge)
    rw [fi] at hb
    refine ⟨a, f m, ha, hb, ?_, (steps_last r).2 ⟨_, p, fm ha⟩, (steps_last r).2 ⟨_, ?_, fm hb⟩⟩
    · rintro rfl
      apply min n (by omega)
      exact ⟨f m, by rw [fi]; exact q⟩
    · exact steps_reverse r f (fun h => hs (fm h)) ⟨_, ha, q⟩
  have x_short : shortest x := by
    induction hc z x with
    | refl => exact start
    | tail _ edge ih =>
      obtain ⟨a, b, ha, hb, hab, sa, sb⟩ := two ih
      rcases deg ha hb edge hab with h | h <;> rw [h] <;> assumption
  obtain ⟨a, b, ha, hb, hab, -⟩ := two x_short
  exact ⟨a, b, ha, hb, hab⟩

end OAI.Combinatorics.DegreeTwo
