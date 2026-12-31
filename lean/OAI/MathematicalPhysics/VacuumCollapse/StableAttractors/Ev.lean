module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCur
public import Mathlib.Data.Set.Finite.List

/-!
# Moving restricted quantifiers across `Ev`

Transfer of bounded quantifiers, and moving ordinary finite quantifiers.
In particular, testing bounds for each (ordinary) derivative word individually
gives simultaneous bounds for words of bounded length.
-/

public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev

set_option autoImplicit false

variable {α : Type*}

section
variable {s : Set α} {p : ℋ (α → Prop)}

theorem forall_imp {r : ℋ (α → Prop)} :
    Ev (∀ x, p x → r x) ↔ ∀ x : ℋ α, Ev (p x) → Ev (r x) := by
  simp only [forall_iff, imp_iff]

theorem exists_and {r : ℋ (α → Prop)} :
    Ev (∃ x, p x ∧ r x) ↔ ∃ x : ℋ α, Ev (p x) ∧ Ev (r x) := by
  simp only [exists_iff, and_iff]

theorem forall_mem_finite (hs : s.Finite) : Ev (∀ x ∈ s, p x) ↔ ∀ x ∈ s, Ev (p x) :=
  Filter.eventually_all_finite hs

theorem exists_mem_finite (hs : s.Finite) : Ev (∃ x ∈ s, p x) ↔ ∃ x ∈ s, Ev (p x) :=
  Ultrafilter.eventually_exists_mem_iff (P := fun x i => @p i x) hs

theorem exists_mem_const (hs : s.Finite) {x : ℋ α} (hx : Ev (x ∈ s)) :
    ∃ y ∈ s, Ev (x = y) :=
  (exists_mem_finite hs).mp (hx.mono fun h => ⟨_, h, rfl⟩)

theorem forall_words [Finite α] {q : ℋ (List α → Prop)} {n : ℕ}
    (h : ∀ w : List α, w.length ≤ n → Ev (q w)) : Ev (∀ w : List α, w.length ≤ n → q w) :=
  (forall_mem_finite (List.finite_length_le α n)).mpr h

end

variable [Finite α] {p : ℋ (α → Prop)}

theorem forall_finite : Ev (∀ x, p x) ↔ ∀ x : α, Ev (p x) :=
  Filter.eventually_all

theorem exists_finite : Ev (∃ x, p x) ↔ ∃ x : α, Ev (p x) :=
  Ultrafilter.eventually_exists_iff (P := fun x i => @p i x)

theorem exists_const (x : ℋ α) : ∃ y : α, Ev (x = y) :=
  exists_finite.mp (Ev.all ⟨_, rfl⟩)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev
