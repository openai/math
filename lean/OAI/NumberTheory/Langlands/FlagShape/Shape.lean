module

public import Mathlib.Algebra.BigOperators.Fin

/-!
# Combinatorics of flag shapes

Our flags are descending, with shape the list of ranks of successive quotients.
We allow zero ranks for uniformity.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FlagShape

variable {m : ℕ}

lemma sum_last {M : Type*} [AddCommMonoid M] (f : Fin m → M) :
    Fin.partialSum f (Fin.last m) = ∑ i, f i := by
  exact (congrArg List.sum (List.take_of_length_le (by simp))).trans List.sum_ofFn

variable (w : Fin m → ℕ)

lemma monotone : Monotone (Fin.partialSum w) :=
  Fin.monotone_iff_le_succ.mpr fun i => by rw [Fin.partialSum_succ]; omega

lemma le (i : Fin (m + 1)) : Fin.partialSum w i ≤ ∑ j, w j := by
  rw [← sum_last]
  exact monotone _ (Fin.le_last _)

/-- Rank of the i-th term. -/
def rem (i : Fin (m + 1)) := (∑ j, w j) - Fin.partialSum w i

lemma add_rem (i : Fin (m + 1)) : Fin.partialSum w i + rem w i = ∑ j, w j :=
  Nat.add_sub_of_le (le w i)

lemma rem_succ (i : Fin m) : rem w i.castSucc = w i + rem w i.succ := by
  have h := add_rem w i.succ
  rw [Fin.partialSum_succ] at h
  have g := add_rem w i.castSucc
  omega

@[simp] lemma rem_zero : rem w 0 = ∑ i, w i := by simp [rem]

@[simp] lemma rem_last : rem w (Fin.last m) = 0 := by simp [rem, sum_last]

lemma weight_le (i : Fin m) : w i ≤ ∑ j, w j := by
  have h := le w i.succ
  rw [Fin.partialSum_succ] at h
  omega

/-- Dimension of the flag variety. -/
def dim := ∑ i, w i * rem w i.succ

lemma dim_nil (w : Fin 0 → ℕ) : dim w = 0 := by simp [dim]

variable (v : Fin (m+1) → ℕ)

lemma sum_tail : ∑ j, v j = v 0 + ∑ j, Fin.tail v j := Fin.sum_univ_succ v

lemma rem_tail (i : Fin (m+1)) : rem v i.succ = rem (Fin.tail v) i := by
  rw [rem, sum_tail, Fin.partialSum_succ', Nat.add_sub_add_left]
  rfl

lemma dim_succ :
    dim v = v 0 * (∑ j, Fin.tail v j) + dim (Fin.tail v) := by
  rw [dim, Fin.sum_univ_succ, rem_tail, rem_zero]
  simp only [rem_tail]
  rfl

lemma dim_twice : 2 * dim w = ∑ i, w i * ((∑ j, w j) - w i) := by
  induction m with
  | zero => simp [dim]
  | succ m ih =>
    let t := Fin.tail w
    let n := ∑ j, t j
    have hsum : ∑ i, t i * (w 0 + n - t i) = n * w 0 + 2 * dim t := by
      rw [ih, show n * w 0 = ∑ i, t i * w 0 from Finset.sum_mul ..,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Nat.add_sub_assoc (weight_le t i), Nat.mul_add]
    rw [sum_tail w, Fin.sum_univ_succ, dim_succ, Nat.add_sub_cancel_left]
    change 2 * (w 0 * n + dim t) = w 0 * n + ∑ i, t i * (w 0 + n - t i)
    rw [hsum, Nat.mul_comm n]
    omega

end OAI.NumberTheory.Langlands.FlagShape
