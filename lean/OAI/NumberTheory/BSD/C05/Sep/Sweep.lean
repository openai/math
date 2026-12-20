module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic

/-!
# Sweeps and deletion estimates

Apply state updates, each controlled by a position. A sweep restricted to
a set of positions `t` only applies the corresponding updates. If each update
pays for its own movement with a drop in energy, and is nonexpansive, the
energy budget pays for the sum of distances to the restricted sweeps
obtained by omitting one position at a time.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BSD.Sep

open Finset

variable {A P X : Type*} [DecidableEq P]

structure Sweep (A P X : Type*) where
  pos : A → P
  step : A → X → X

namespace Sweep

variable (s : Sweep A P X)

private def run (t : Finset P) (x : X) : List A → X
  | [] => x
  | a::l =>
      let y := run t x l
      if s.pos a ∈ t then s.step a y else y

private lemma run_cons (t : Finset P) (x : X) (a : A) (l : List A) :
    s.run t x (a::l) =
      if s.pos a ∈ t then s.step a (s.run t x l) else s.run t x l := by
  rw [run]

/-- Perform every update at a selected position, in some fixed order. -/
def final [Fintype A] (t : Finset P) (x : X) : X :=
  s.run t x (univ.toList)

lemma preserved [Fintype A] {t : Finset P} {x : X} (pred : X → Prop) (hx : pred x)
    (hs : ∀ a, s.pos a ∈ t → ∀ y, pred y → pred (s.step a y)) :
    pred (s.final t x) := by
  suffices ∀ l, pred (s.run t x l) from this _
  intro l
  induction l with
  | nil => rwa [run]
  | cons a l ih =>
    rw [run_cons]
    split
    · exact hs _ ‹_› _ ih
    · exact ih

lemma established [Fintype A] {t : Finset P} (x : X) (pred : X → Prop)
    (hs : ∀ a, s.pos a ∈ t → ∀ y, pred y → pred (s.step a y))
    (a : A) (ha : s.pos a ∈ t) (new : ∀ y, pred (s.step a y)) :
    pred (s.final t x) := by
  suffices ∀ l, a ∈ l → pred (s.run t x l) from this univ.toList (by simp)
  intro l h
  induction l with
  | nil => simp at h
  | cons b l ih =>
    rw [run_cons]
    rcases List.mem_cons.mp h with rfl|h
    · rw [ite_eq_left ha]
      exact new _
    · split
      · exact hs _ ‹_› _ (ih h)
      · exact ih h

variable (d : X → X → ℝ) (E : X → ℝ)
variable (diag : ∀ x, d x x = 0)
variable (tri : ∀ x y z, d x z ≤ d x y + d y z)
variable (contract : ∀ a x y, d (s.step a x) (s.step a y) ≤ d x y)
variable (drop : ∀ a x, E (s.step a x) + d (s.step a x) x ≤ E x)

include diag tri contract drop

lemma deletion [Fintype A] (t : Finset P) (x : X) :
    E (s.final t x) + ∑ i ∈ t, d (s.final t x) (s.final (t.erase i) x) ≤ E x := by
  unfold final
  generalize (univ : Finset A).toList = l
  induction l with
  | nil => simp [run, diag]
  | cons a l ih =>
    by_cases ha : s.pos a ∈ t
    · simp only [run_cons, ha, ite_true]
      refine le_trans (add_le_add_right (c := ∑ i ∈ t,
        ((if i = s.pos a then d (s.step a (s.run t x l)) (s.run t x l) else 0)
          + d (s.run t x l) (s.run (t.erase i) x l))) ?_ _) ?_
      · refine sum_le_sum (fun i _ => ?_)
        simp only [mem_erase, ha, and_true, ne_eq, eq_comm (a := s.pos a)]
        by_cases h : i = s.pos a
        · rw [ite_eq_right (not_not_intro h), ite_eq_left h]
          exact tri ..
        · rw [ite_eq_left h, ite_eq_right h, zero_add]
          exact contract ..
      · rw [sum_add_distrib, sum_eq_single_of_mem _ ha, ite_eq_left rfl, ← add_assoc]
        · exact (add_le_add_left (drop ..) _).trans ih
        · exact fun _ _ h => ite_eq_right h
    · simpa only [run_cons, mem_erase, ha, and_false, ite_false] using ih

end Sweep
end OAI.NumberTheory.BSD.Sep
