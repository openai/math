module

public import Mathlib.Order.Interval.Set.Basic
import Mathlib.Tactic.Choose

/-!
# A common iterator for transfinite attachments
-/

public section

namespace OAI.NumberTheory.Langlands.BlochKato.Price


open Set

/-- Extend successively through a list of requests.

`stage s x` describes a state `x` suitable after carrying out the initial
segment `s` of requests. “Extends” is represented by `ext`. Hypotheses:

* Chain upper bound (including getting started): given a chain, can find a
  state extending them all.
* At request t can extend to meet the request stably, i.e., ensure
  it's met at the end.

Then get a final state meeting all requests. -/
theorem in_order
    {T : Type*} [LinearOrder T] (wf : WellFounded ((· < ·) : T → T → Prop))
    {X : Type*} (stage : Set T → X → Prop) (ext : X → X → Prop) (goal : T → X → Prop)
    (trans : ∀ {x y z}, ext x y → ext y z → ext x z)
    (upper : ∀ (s : Set T), (∀ i ∈ s, Iic i ⊆ s) →
      ∀ d : s → X, (∀ i, stage (Iic i.1) (d i)) →
        (∀ i j, i < j → ext (d i) (d j)) →
        ∃ x, stage s x ∧ ∀ i, ext (d i) x)
    (step : ∀ t x, stage (Iio t) x →
      ∃ y, stage (Iic t) y ∧ ext x y ∧ ∀ z, stage univ z → ext y z → goal t z) :
    ∃ z, stage univ z ∧ ∀ t, goal t z := by
  have : Nonempty X := by
    obtain ⟨x, _⟩ := upper ∅ (by simp) isEmptyElim isEmptyElim isEmptyElim
    exact ⟨x⟩
  let P t y := ∀ z, stage univ z → ext y z → goal t z
  have advance (t : T) (d : ∀ u : T, u < t → X)
      (ok : ∀ u h, stage (Iic u) (d u h))
      (chain : ∀ u h v g, u < v → ext (d u h) (d v g)) :
      ∃ y, stage (Iic t) y ∧ (∀ u h, ext (d u h) y) ∧ P t y := by
    obtain ⟨x, h, e⟩ := upper (Iio t) (fun i hi j hj => lt_of_le_of_lt hj hi)
      (fun i => d i.1 i.2) (fun _ => ok ..) (fun _ _ => chain _ _ _ _)
    obtain ⟨y, g, l, p⟩ := step t x h
    exact ⟨y, g, fun u h => trans (e ⟨u, h⟩) l, p⟩
  choose! A ha using advance
  let x : T → X := wf.fix A
  have run (t) : stage (Iic t) (x t) ∧ (∀ u, u < t → ext (x u) (x t)) ∧ P t (x t) := by
    induction t using wf.induction with
    | h t ih =>
      unfold x
      rw [wf.fix_eq A t]
      exact ha t _ (fun u h => (ih u h).1)
        (fun u _ v g => (ih v g).2.1 u)
  obtain ⟨z, g, l⟩ := upper univ (fun _ _ => subset_univ _)
    (fun i => x i.1) (fun _ => (run _).1)
    (fun u v => (run v.1).2.1 u.1)
  exact ⟨z, g, fun t => (run t).2.2 z g (l ⟨t, trivial⟩)⟩

end OAI.NumberTheory.Langlands.BlochKato.Price
