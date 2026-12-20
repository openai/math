module

public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Data.Matrix.Basis
public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.GroupTheory.QuotientGroup.Defs

/-!
# The six blocks calculation

Consider a two term complex `A → B` with four r-row blocks, given
by six monomials: multiples of the four block inclusions and, in
the fourth block, of the cyclic shift and of a first-coordinate
projector. On suitable top cohomology, every trace-zero matrix on B
is accounted for by a homotopy. We give a direct matrix calculation
with an abstract subgroup of coboundaries.
-/

@[expose] public section
namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Endpoint.Steiner

open Matrix
attribute [local instance] Fin.instAddMonoidWithOne

abbrev Blocks := Option (Fin 3)
abbrev Six := Blocks ⊕ Bool
abbrev Rows (r : ℕ) := Blocks × Fin r

variable {r : ℕ} [NeZero r]

def mask : Six → Rows r → Fin r → Bool
  | .inl b, v, i => decide (v = (b, i))
  | .inr false, v, i => decide (v = (none, i + 1))
  | .inr true, v, i => decide (v = (none, i) ∧ i = 0)

variable {R : Type*} [CommRing R]

def presentation (r : ℕ) [NeZero r] (x : Six → R) : Matrix (Rows r) (Fin r) R :=
  of fun v i ↦ ∑ e, if mask e v i then x e else 0

lemma presentation_some (x : Six → R) (c : Fin 3) (i j : Fin r) :
    presentation r x (some c, i) j =
      if i = j then x (.inl (some c)) else 0 := by
  simp [presentation, Fintype.sum_sum_type, mask, ite_and]

/-- Cell relations generate all trace-zero relations. -/
private lemma cells {V : Type*} [AddCommGroup V]
    (A : Fin r → Fin r → V) (B : Rows r → Rows r → V)
    (hit : ∀ e i j v w,
      (∀ z, mask e z i = true ↔ z = v) →
      (∀ s, mask e w s = true ↔ s = j) → B v w = A i j)
    (miss : ∀ e i v w,
      (∀ z, mask e z i = true ↔ z = v) →
      (∀ s, mask e w s = false) → B v w = 0)
    (v w : Rows r) : B v w = if v = w then A 0 0 else 0 := by
  have block (b : Blocks) (i j : Fin r) : B (b, i) (b, j) = A i j :=
    hit (.inl b) _ _ _ _ (by simp [mask]) (by simp [mask, eq_comm])
  have step (i j : Fin r) : A (i + 1) (j + 1) = A i j := by
    rw [← block none (i + 1)]
    exact hit (.inr false) i j _ _ (by simp [mask]) (by simp [mask, eq_comm])
  have repeat_step (i j : Fin r) (k : ℕ) : A (i + Nat.cast k) (j + Nat.cast k) = A i j := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.cast_succ, ← add_assoc, ← add_assoc, step, ih]
  rcases v with ⟨b, i⟩
  rcases w with ⟨c, j⟩
  by_cases h : c = b
  · subst c
    rw [block, ← repeat_step i j (-i).val]
    simp only [Fin.cast_val_eq_self, add_neg_cancel, Prod.mk.injEq, true_and]
    split
    · subst j; simp
    · rename_i hij
      have hne : j + -i ≠ 0 := by simpa [← sub_eq_add_neg, sub_eq_zero] using Ne.symm hij
      rw [← block none]
      apply miss (.inr true) 0 _ _ (by simp [mask])
      simp [mask, hne]
  · rw [ite_eq_right (by simp [Ne.symm h])]
    apply miss (.inl b) i _ _ (by simp [mask])
    simp [mask, h]

variable (x : Six → R) (B T H : AddSubgroup R)

private lemma entry_mul (z s : R) (e : Six)
    (h : ∀ f, x f * s - (if f = e then z else 0) ∈ B)
    (v : Rows r) (i : Fin r) :
    presentation r x v i * s - (if mask e v i then z else 0) ∈ B := by
  simp only [presentation, of_apply, Finset.sum_mul]
  rw [show (if mask e v i then z else 0) =
    ∑ f, if mask f v i then (if f = e then z else 0) else 0 from by
      rw [Finset.sum_eq_single e]
      · simp
      · intro f _ hn
        simp [hn]
      · simp]
  rw [← Finset.sum_sub_distrib]
  refine B.sum_mem fun f _ ↦ ?_
  split
  · exact h f
  · simp

private abbrev SqPair (r : ℕ) (R : Type*) :=
  Matrix (Fin r) (Fin r) R × Matrix (Rows r) (Rows r) R

private lemma rel_cell
    (surj : ∀ z ∈ T, ∀ e : Six, ∃ s ∈ H,
      ∀ f, x f * s - (if f = e then z else 0) ∈ B)
    {V : Type*} [AddCommGroup V] (Q : SqPair r R →+ V)
    (kill : ∀ a b (u : Matrix (Fin r) (Rows r) R), u ∈ H.matrix →
      u * presentation r x - a ∈ B.matrix → presentation r x * u - b ∈ B.matrix →
      Q (a, b) = 0)
    (z : R) (hz : z ∈ T) (v w : Rows r) :
    Q (0, single v w z) = if v = w then -Q (single 0 0 z, 0) else 0 := by
  have rel (e : Six) (i : Fin r) (v w : Rows r)
      (col : ∀ a, mask e a i = true ↔ a = v)
      (a : Matrix (Fin r) (Fin r) R)
      (ha : ∀ i' j, a i' j = if i = i' ∧ mask e w j then z else 0) :
      Q (0, single v w z) = -Q (a, 0) := by
    obtain ⟨s, hs, h⟩ := surj z hz e
    rw [eq_neg_iff_add_eq_zero, ← map_add, Prod.mk_add_mk, zero_add, add_zero]
    apply kill _ _ (single i w s)
    · intro j u
      rw [single_apply]; split
      · exact hs
      · exact H.zero_mem
    · intro i' j
      rw [sub_apply, ha]
      by_cases hi : i' = i
      · subst i'
        rw [single_mul_apply_same, mul_comm]
        simpa only [true_and] using! entry_mul x B z s e h w j
      · rw [single_mul_apply_of_ne _ _ _ _ _ hi]
        simp [Ne.symm hi]
    · intro v' w'
      rw [sub_apply, single_apply]
      by_cases hw : w' = w
      · subst w'
        rw [mul_single_apply_same]
        simpa only [col, and_true, @eq_comm _ v v'] using! entry_mul x B z s e h v' i
      · rw [mul_single_apply_of_ne _ _ _ _ _ hw]
        simp [Ne.symm hw]
  refine cells (fun i j ↦ -Q (single i j z, 0)) (fun v w ↦ Q (0, single v w z)) ?_ ?_ v w
  · intro e i j v w h k
    exact rel e i v w h _ fun i' j' ↦ by simp [single_apply, k, @eq_comm _ j j']
  · intro e i v w h k
    exact (rel e i v w h 0 (by simp [k])).trans (show -Q 0 = 0 by simp)

private def relGroup (r : ℕ) [NeZero r] (x : Six → R) (B H : AddSubgroup R) :
    AddSubgroup (SqPair r R) where
  carrier := {z | ∃ u ∈ H.matrix,
    u * presentation r x - z.1 ∈ B.matrix ∧ presentation r x * u - z.2 ∈ B.matrix}
  add_mem' := by
    rintro y z ⟨u, hu, l, r⟩ ⟨v, hv, l', r'⟩
    refine ⟨u + v, H.matrix.add_mem hu hv, ?_, ?_⟩
    · rw [Matrix.add_mul, Prod.fst_add, add_sub_add_comm]
      exact B.matrix.add_mem l l'
    · rw [Matrix.mul_add, Prod.snd_add, add_sub_add_comm]
      exact B.matrix.add_mem r r'
  zero_mem' := ⟨0, by simp⟩
  neg_mem' := by
    rintro y ⟨u, hu, l, r⟩
    refine ⟨-u, H.matrix.neg_mem hu, ?_, ?_⟩
    · rw [Matrix.neg_mul, Prod.fst_neg, ← neg_sub']
      exact B.matrix.neg_mem l
    · rw [Matrix.mul_neg, Prod.snd_neg, ← neg_sub']
      exact B.matrix.neg_mem r

lemma top_relation
    (surj : ∀ z ∈ T, ∀ e : Six, ∃ s ∈ H,
      ∀ f, x f * s - (if f = e then z else 0) ∈ B)
    (b : Matrix (Rows r) (Rows r) R) (hb : b ∈ T.matrix) (ht : b.trace = 0) :
    ∃ u ∈ H.matrix, u * presentation r x ∈ B.matrix ∧ b - presentation r x * u ∈ B.matrix := by
  let Q := QuotientAddGroup.mk' (relGroup r x B H)
  let q₀ := Q.comp (AddMonoidHom.inl _ _)
  let q₁ := Q.comp (AddMonoidHom.inr _ _)
  let d := -(q₀.comp (singleLinearMap R 0 0).toAddMonoidHom)
  have cell (v w : Rows r) :
      q₁ (single v w (b v w)) = if v = w then d (b v w) else 0 :=
    rel_cell x B T H surj Q
      (fun a b u hu l r ↦ (QuotientAddGroup.eq_zero_iff _).2 ⟨u, hu, l, r⟩)
      _ (hb v w) _ _
  have hz : q₁ b = 0 := by
    rw [matrix_eq_sum_single b]
    simp_rw [map_sum, cell]
    simpa [trace, map_sum] using congrArg d ht
  have hw : (0, b) ∈ relGroup r x B H := (QuotientAddGroup.eq_zero_iff _).1 hz
  obtain ⟨u, hu, l, r⟩ := hw
  exact ⟨u, hu, by simpa using l, by simpa using B.matrix.neg_mem r⟩

end OAI.AlgebraicGeometry.FunctionFieldBSD.Endpoint.Steiner
