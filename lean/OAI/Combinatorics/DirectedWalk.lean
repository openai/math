module

public import Mathlib.Data.List.Basic

/-!
# Directed walks in product order

The last edge of the list is traversed first, as when a product of linear maps acts on a
vector. Walks are stable under list concatenation and relabeling.
-/

@[expose] public section

namespace OAI.Combinatorics

variable {V J : Type*}

/-- The list, traversed tail-first, walks from x to y. -/
def IsDirectedWalk (src dst : J → V) : List J → V → V → Prop
  | [], x, y => x = y
  | j :: l, x, y => dst j = y ∧ IsDirectedWalk src dst l x (src j)

namespace IsDirectedWalk

variable {s t : J → V} {l l' : List J} {x y z : V} {j : J}

@[simp] theorem iff_nil : IsDirectedWalk s t [] x y ↔ x = y := .rfl

@[simp] theorem iff_cons : IsDirectedWalk s t (j :: l) x y ↔ t j = y ∧ IsDirectedWalk s t l x (s j) :=
  .rfl

theorem nil : IsDirectedWalk s t [] x x := iff_nil.mpr rfl

theorem cons (h : IsDirectedWalk s t l x (s j)) :
    IsDirectedWalk s t (j :: l) x (t j) :=
  iff_cons.mpr ⟨rfl,h⟩

theorem single : IsDirectedWalk s t [j] (s j) (t j) :=
  nil.cons

theorem append (h : IsDirectedWalk s t l y z) (h' : IsDirectedWalk s t l' x y) :
    IsDirectedWalk s t (l ++ l') x z := by
  induction l generalizing z with
  | nil =>
    cases iff_nil.mp h
    exact h'
  | cons j l ih =>
    obtain ⟨rfl, hl⟩ := iff_cons.mp h
    exact (ih hl).cons

variable {V' J' : Type*} {s' t' : J' → V'}

theorem mapOn (h : IsDirectedWalk s t l x y) (f : J → J') (g : V → V')
    (hs : ∀ j ∈ l, s' (f j) = g (s j))
    (ht : ∀ j ∈ l, t' (f j) = g (t j)) :
    IsDirectedWalk s' t' (l.map f) (g x) (g y) := by
  induction l generalizing y with
  | nil =>
    cases iff_nil.mp h
    exact nil
  | cons j l ih =>
    obtain ⟨rfl, hl⟩ := iff_cons.mp h
    refine iff_cons.mpr ⟨ht j List.mem_cons_self, ?_⟩
    rw [hs j List.mem_cons_self]
    exact ih hl (fun j' hj => hs j' (List.mem_cons_of_mem _ hj))
      (fun j' hj => ht j' (List.mem_cons_of_mem _ hj))

theorem relabel (h : IsDirectedWalk s t l x y) (g : V → V') :
    IsDirectedWalk (fun j => g (s j)) (fun j => g (t j)) l (g x) (g y) := by
  simpa only [List.map_id] using h.mapOn (s' := (fun j => g (s j)))
    (t' := (fun j => g (t j))) id g (fun _ _ => rfl) (fun _ _ => rfl)

theorem range (x : ℕ → V) (n : ℕ) :
    IsDirectedWalk x (fun i => x (i+1)) (List.range n).reverse (x 0) (x n) := by
  induction n with
  | zero => exact nil
  | succ n ih =>
    simp only [List.range_succ, List.reverse_append, List.reverse_singleton,
      List.cons_append, List.nil_append]
    exact ih.cons

end IsDirectedWalk

end OAI.Combinatorics
