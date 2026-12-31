module

public import OAI.NumberTheory.Langlands.Fock.Basic
public import Mathlib.Data.Finset.Sum

/-! Width lanes and grades. -/

@[expose] public section
namespace OAI.NumberTheory.Langlands.Fock

abbrev Lane := ℕ ⊕ ℕ
abbrev Grade := Finset Lane

namespace Lane

/-- Left singleton grades. -/
@[instance_reducible]
def left : ℕ ↪ Grade :=
  ⟨fun i => {.inl i}, fun _ _ h => Sum.inl.inj (Finset.singleton_inj.mp h)⟩

/-- Right singleton grades. -/
@[instance_reducible]
def right : ℕ ↪ Grade :=
  ⟨fun i => {.inr i}, fun _ _ h => Sum.inr.inj (Finset.singleton_inj.mp h)⟩

/-- Left/right pairs. -/
@[instance_reducible]
def both : ℕ × ℕ ↪ Grade :=
  ⟨fun p => Finset.disjSum {p.1} {p.2}, by
    rintro ⟨i,j⟩ ⟨i',j'⟩ h
    simpa using h⟩

theorem both_cut (i j : ℕ) : Cut (left i) (right j) (both (i,j)) := by
  change Cut {.inl i} {.inr j} (Finset.disjSum {i} {j})
  constructor
  · simp
  · rintro (k | k) <;> simp

theorem right_mem (j : ℕ) : .inr j ∈ right j :=
  Finset.mem_singleton_self _

theorem both_mem (i j : ℕ) : .inr j ∈ both (i,j) :=
  (both_cut i j).right (right_mem _)

/-- Passive probe set. -/
@[instance_reducible]
def slots (u : Grade) : Finset ℕ := u.toRight

theorem mem_slots {u : Grade} {j : ℕ} : j ∈ slots u ↔ .inr j ∈ u := Finset.mem_toRight

/-- Active probe set at right lane `j`. -/
@[instance_reducible]
def others (u : Grade) (j : ℕ) : Finset ℕ :=
  if (slots u).card = 1 then ∅ else (slots u).erase j

theorem slots_empty : slots ∅ = ∅ := rfl
theorem slots_left (i) : slots (left i) = ∅ := rfl
theorem slots_right (j) : slots (right j) = {j} := rfl
theorem slots_both (i j) : slots (both (i,j)) = {j} := rfl
theorem others_right (j) : others (right j) j = ∅ := rfl
theorem others_both (i j) : others (both (i,j)) j = ∅ := rfl

theorem others_eq {u : Grade} {j : ℕ} (h : .inr j ∈ u) :
    others u j = (slots u).erase j := by
  rw [others]
  split
  next hj =>
    obtain ⟨k,e⟩ := Finset.card_eq_one.mp hj
    have := mem_slots.mpr h
    rw [e, Finset.mem_singleton] at this
    simp [e, this]
  next => rfl

theorem split {u : Grade} {j : ℕ} (h : .inr j ∈ u) :
    Cut (others u j) {j} (slots u) := by
  rw [others_eq h]
  constructor
  · simp
  · intro x
    by_cases e : x = j
    · simp [e, mem_slots.mpr h]
    · simp [e]

end Lane

open Lane
variable {u v w : Grade} {j : ℕ}

theorem Cut.pass (p : Cut u v w) : Cut (slots u) (slots v) (slots w) := by
  constructor
  · exact Finset.disjoint_left.mpr fun _ h k =>
      Finset.disjoint_left.mp p.disjoint (mem_slots.mp h) (mem_slots.mp k)
  · intro x
    rw [mem_slots, mem_slots, mem_slots, p.mem]

theorem Cut.active (p : Cut u v w) (h : .inr j ∈ v) :
    Cut (slots u) (others v j) (others w j) := by
  rw [others_eq h, others_eq (p.right h)]
  constructor
  · exact p.pass.disjoint.mono_right (Finset.erase_subset _ _)
  · intro x
    by_cases e : x = j
    · have k : .inr j ∉ u := Finset.disjoint_right.mp p.disjoint h
      simp [e, mem_slots, k]
    · simp [e, p.pass.mem]

end OAI.NumberTheory.Langlands.Fock
