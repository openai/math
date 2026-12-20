module
public import Mathlib.Order.Filter.Basic

/-! Dependent choice (dependent type, no recursion) on a filter. -/

public section
namespace Filter.Eventually

variable {α : Type*} {β : α → Sort*} {p : ∀ i, β i → Prop} {l : Filter α}

/-- Eventual dependent choice, with an explicit fallback. -/
theorem depChoice' (b : ∀ i, β i) (h : ∀ᶠ i in l, ∃ x, p i x) :
    ∃ f : ∀ i, β i, ∀ᶠ i in l, p i (f i) := by
  classical
  refine ⟨fun i => if e : ∃ x, p i x then e.choose else b i, ?_⟩
  filter_upwards [h] with i hi
  rw [dite_eq_left hi]
  exact hi.choose_spec

/-- Eventual dependent choice for nonempty types. -/
theorem depChoice [∀ i, Nonempty (β i)] (h : ∀ᶠ i in l, ∃ x, p i x) :
    ∃ f : ∀ i, β i, ∀ᶠ i in l, p i (f i) :=
  h.depChoice' (fun _ => Classical.ofNonempty)

end Filter.Eventually
