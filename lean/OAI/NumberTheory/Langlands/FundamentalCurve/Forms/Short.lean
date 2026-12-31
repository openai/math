module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! # Sums with bounded length -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Forms

variable {A B : Type*} [AddCommMonoid A] [AddCommMonoid B]

/-- Sums from a generating set, length at most n. -/
inductive Short (P : A → Prop) : ℕ → A → Prop where
  | zero {n} : Short P n 0
  | of {x} : P x → Short P 1 x
  | add {n m} {x y} : Short P n x → Short P m y → Short P (n+m) (x+y)

namespace Short

variable {P P' : A → Prop} {Q : B → Prop} {n m : ℕ} {x : A}

theorem weaken (h : Short P n x) (hn : n ≤ m) : Short P m x := by
  obtain ⟨_, rfl⟩ := Nat.exists_eq_add_of_le hn
  simpa only [add_zero] using (add h zero)

theorem mono (h : Short P n x) (hp : ∀ ⦃x⦄, P x → P' x) : Short P' n x := by
  induction h with
  | zero => exact .zero
  | of h => exact .of (hp h)
  | add _ _ ih₁ ih₂ => exact .add ih₁ ih₂

theorem map {F : Type*} [FunLike F A B] [AddMonoidHomClass F A B]
    (h : Short P n x) (f : F) (hp : ∀ ⦃x⦄, P x → Q (f x)) : Short Q n (f x) := by
  induction h with
  | zero => rw [map_zero]; exact .zero
  | of h => exact .of (hp h)
  | add _ _ ih₁ ih₂ => rw [map_add]; exact .add ih₁ ih₂

theorem sum {ι : Type*} {s : Finset ι} {f : ι → A} {n : ι → ℕ}
    (h : ∀ i ∈ s, Short P (n i) (f i)) :
    Short P (∑ i ∈ s, n i) (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; rw [Finset.sum_empty]; exact .zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact .add (h i (Finset.mem_insert_self ..)) (ih fun _ h' => h _ (Finset.mem_insert_of_mem h'))

end Short
end OAI.NumberTheory.Langlands.FundamentalCurve.Forms
