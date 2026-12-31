module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Saturation.Index

/-!
# Transfinite chain recursion
-/

@[expose] public section

noncomputable section

open Set Function Cardinal

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Saturation

/-- Construct an increasing sequence when we know how to take one more
step given any valid initial segment. -/
theorem chain {J α : Type*} [LinearOrder J] [WellFoundedLT J]
    [Preorder α] [Nonempty α]
    (p : J → α → Prop)
    (step : ∀ j (f : Iio j → α), (∀ i : Iio j, p i (f i)) → Monotone f →
      ∃ a, p j a ∧ ∀ i : Iio j, f i ≤ a) :
    ∃ f : J → α, (∀ j, p j (f j)) ∧ Monotone f := by
  classical
  choose! go hg using step
  let F (j) (recFn : ∀ i, i < j → α) := go j (fun i => recFn _ i.2)
  let f := wellFounded_lt.fix F
  have h (j) : p j (f j) ∧ ∀ i : Iio j, f i ≤ f j := by
    induction j using WellFoundedLT.induction with
    | ind j ih =>
      rw [show f j = go j (fun i => f i) from wellFounded_lt.fix_eq F j]
      apply hg _ _ (fun i => (ih i i.2).1)
      intro i k e
      rcases lt_or_eq_of_le e with e|rfl
      · exact (ih k k.2).2 ⟨i, e⟩
      · exact le_rfl
  refine ⟨f, fun j => (h j).1, ?_⟩
  intro i j e
  rcases lt_or_eq_of_le e with e|rfl
  · exact (h j).2 ⟨i, e⟩
  · exact le_rfl

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Saturation
