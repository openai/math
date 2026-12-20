module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.FrobeniusGraphDetection.Shift
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Data.Finset.NoncommProd
public import Mathlib.Algebra.CharP.Algebra

/-!
# The total twist

Our sign convention for this twist: `unitShift` on each of the negative
slots and its inverse on the positive.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Detection

open Module
open scoped TensorProduct

variable {k C ι : Type} [Field k] [CommRing C] [Algebra k C] {q : ℕ}

namespace Stage

variable (s : Stage k C q)

def unitShift (i : Pos q) : End k (s.W ι) := 1 + s.lower i

lemma unit_apply (i) (w : s.W ι) :
    s.unitShift i w = w + s.lower i w := rfl

lemma unit_comm (i j) : Commute (s.unitShift (ι := ι) i) (s.unitShift j) :=
  (Commute.one_left _).add_left ((Commute.one_right _).add_right (s.lower_comm i j))

lemma unit_pow (i) : s.unitShift (ι := ι) i ^ q = 1 := by
  obtain ⟨p, n, hp, cp, rfl⟩ := s.q_power
  rcases subsingleton_or_nontrivial (End k (s.W ι)) with h|h
  · exact Subsingleton.elim ..
  have : Fact p.Prime := ⟨hp⟩
  have : CharP (End k (s.W ι)) p := charP_of_injective_algebraMap (algebraMap k _).injective _
  rw [unitShift, add_pow_char_pow_of_commute _ _ (Commute.one_left _),
    s.lower_nil, one_pow, add_zero]

def twPol (i : Pos q) : ℕ := if i = 0 then q - 1 else 1

def undo (i : Pos q) : End k (s.W ι) := s.unitShift i ^ (if i = 0 then 1 else q - 1)

def twist (I : Finset (Pos q)) : End k (s.W ι) :=
  I.noncommProd (fun i => s.unitShift i ^ twPol i) (fun i _ j _ _ => (s.unit_comm i j).pow_pow _ _)

lemma twist_empty : s.twist (ι := ι) ∅ = 1 :=
  Finset.noncommProd_empty ..

lemma twist_insert {I : Finset (Pos q)} {i} (h : i ∉ I) :
    s.twist (ι := ι) (insert i I) = s.unitShift i ^ twPol i * s.twist I :=
  Finset.noncommProd_insert_of_notMem _ _ _ _ h

lemma undo_twist (i) (w : s.W ι) :
    s.undo i (s.twist Finset.univ w) = s.twist (Finset.univ.erase i) w := by
  have ht := s.twist_insert (ι := ι) (Finset.notMem_erase i Finset.univ)
  rw [Finset.insert_erase (Finset.mem_univ _)] at ht
  rw [ht, End.mul_apply, ← End.mul_apply, undo, ← pow_add,
    show (if i = 0 then 1 else q - 1) + twPol i = q by
      unfold twPol
      have := s.pos
      split <;> omega, unit_pow, End.one_apply]

/-- The twist is unseen on graphs: spectators disappear and all active
slots get the same action. -/
lemma twist_cancel {N : Type} [AddCommGroup N] [Module k N]
    (f : U k C q ι →ₗ[k] N) (P : Pos q → Prop) [DecidablePred P] (j : Pos q)
    (on : ∀ i, P i → ∀ z x, f (scale (s.factor i z) x) = f (scale (s.factor j z) x))
    (off : ∀ i, ¬P i → ∀ z x, f (scale (s.factor i z) x) = 0)
    (total : (∑ i, if P i then twPol i else 0) = q)
    (w : s.W ι) (a : s.D) :
    f (s.twist Finset.univ w a) = f (w a) := by
  let count (i : Pos q) (m : ℕ) := if P i then m else 0
  let g : s.W ι → N := fun x => f (x a)
  have move (i) (x : s.W ι) :
      g (s.unitShift i x) = g ((s.unitShift j ^ count i 1) x) := by
    by_cases hi : P i
    · simp [g, count, hi, unit_apply, lower_apply, on i hi]
    · simp [g, count, hi, unit_apply, lower_apply, off i hi]
  have block (i) (m n : ℕ) (x : s.W ι) :
      g ((s.unitShift (ι := ι) j ^ m * s.unitShift (ι := ι) i ^ n) x) =
        g ((s.unitShift j ^ (m + count i n)) x) := by
    induction n generalizing m with
    | zero => simp [count]
    | succ n ih =>
      rw [pow_succ', ← mul_assoc, ((s.unit_comm j i).pow_left m).eq, mul_assoc,
        End.mul_apply, move, ← End.mul_apply, ← mul_assoc, ← pow_add, ih]
      congr 3
      dsimp [count]; split <;> omega
  have go (I : Finset (Pos q)) (m : ℕ) :
      g ((s.unitShift j ^ m) (s.twist I w)) =
        g ((s.unitShift j ^ (m + ∑ i ∈ I, count i (twPol i))) w) := by
    induction I using Finset.induction_on generalizing m with
    | empty => simp [twist_empty]
    | @insert i I hi ih =>
      rw [twist_insert _ hi, End.mul_apply, ← End.mul_apply, block, ih,
        Finset.sum_insert hi, add_assoc]
  have e := go Finset.univ 0
  simp [count, total, unit_pow] at e
  exact e

end Stage
end OAI.AlgebraicGeometry.FunctionFieldBSD.Detection
