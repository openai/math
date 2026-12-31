module

public import Mathlib.Algebra.BigOperators.Pi

/-!
# Finite sums: induction for additive relations

A two-input version of `Finset.sum_induction` (via `Finset.sum_hom_rel`).
Typical use: pairing values with costs.

Works for functions, with pointwise operations. To switch from a pointwise
sum under a lambda to a sum of functions, first try `rw [← Finset.sum_fn]`.
Count all lambda arguments, including implicit ones; for two or three
arguments use `sum_fn₂` or `sum_fn₃`.
-/

public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

variable {ι A B : Type*} [AddCommMonoid A] [AddCommMonoid B]
  {s : Finset ι} {f : ι → A} {g : ι → B}

theorem sum_induction₂ (p : A → B → Prop)
    (add : ∀ {a a' b b'}, p a b → p a' b' → p (a+a') (b+b'))
    (zero : p 0 0)
    (h : ∀ i ∈ s, p (f i) (g i)) :
    p (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  rw [← s.sum_attach f, ← s.sum_attach g]
  exact Finset.sum_hom_rel zero fun i _ _ => add (h _ i.property)

/-- Map a finite sum by an operation additive on a domain. -/
theorem map_sum_on [IsLeftCancelAdd B] (p : A → Prop) (L : A → B)
    (add : ∀ {a b}, p a → p b → p (a+b)) (zero : p 0)
    (lin : ∀ {a b}, p a → p b → L (a+b) = L a + L b)
    (h : ∀ i ∈ s, p (f i)) :
    L (∑ i ∈ s, f i) = ∑ i ∈ s, L (f i) := by
  have h0 : L 0 = 0 := add_eq_left.mp (by simpa only [add_zero] using (lin zero zero).symm)
  refine (sum_induction₂ (fun x y => p x ∧ L x = y) ?_ ⟨zero, h0⟩
    (fun i hi => ⟨h i hi, rfl⟩)).2
  rintro a b _ _ ⟨ha, rfl⟩ ⟨hb, rfl⟩
  exact ⟨add ha hb, lin ha hb⟩

variable {α : Type*} {β : α → Type*} {γ : (a : α) → β a → Type*}

theorem sum_fn₂ [∀ a b, AddCommMonoid (γ a b)]
    (s : Finset ι) (f : ι → ∀ a b, γ a b) :
    (∑ i ∈ s, f i) = fun a b => ∑ i ∈ s, f i a b := by simp only [← Finset.sum_apply]

theorem sum_fn₃ {δ : (a : α) → (b : β a) → γ a b → Type*}
    [∀ a b c, AddCommMonoid (δ a b c)]
    (s : Finset ι) (f : ι → ∀ a b c, δ a b c) :
    (∑ i ∈ s, f i) = fun a b c => ∑ i ∈ s, f i a b c := by simp only [← Finset.sum_apply]

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
