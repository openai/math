module

public import OAI.NumberTheory.ABC.Decoder.Group
public import Mathlib.Algebra.Group.Pointwise.Set.Basic

/-!
# Efficient words for larger masks

Construct each mask as a product of short elementary moves. There
are two components:

* A unitriangular element is a product of one transvection per root,
  with parameter the corresponding entry, by taking rows in
  descending order.
* A transvection at a root of height `w` with parameter in
  `[0, M^w]` can be written as a word of length `8^w` (we allow
  padding) in simple-root transvections with parameter in
  `[-M, M]`. Here we recurse directly using the base-`M` quotient
  and remainder. Write the parameter as `q*M + 1*r`, and realize the
  two products as two commutators. We do not optimize the word length.

We use powers of sets for word length control.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ABC.Transport.BoxAux

open scoped Pointwise
open Decoder OAI.LinearAlgebra

variable {s : ℕ}

section
variable {R : Type*} [CommRing R]

theorem elem_commutator (r : Root s) (k : r.Mid) (x y : R) :
    (r.left k).elem x * (r.right k).elem y *
      ((r.left k).elem x)⁻¹ * ((r.right k).elem y)⁻¹ =
    r.elem (x * y) := by
  rw [mul_inv_eq_iff_eq_mul, mul_inv_eq_iff_eq_mul]
  apply Unitriangular.toMatrix_injective
  simp only [Unitriangular.toMatrix_mul, Root.mat_elem, Matrix.transvection,
    Root.left_i, Root.left_j,
    Root.right_i, Root.right_j, mul_add, mul_one, add_mul, one_mul,
    Matrix.single_mul_single_same, ne_eq, k.property.2.ne', not_false_eq_true,
    Matrix.single_mul_single_of_ne, add_zero, r.lt.ne']
  ac_rfl

theorem mem_pow_card_root (S : Set (G s R)) (g : G s R)
    (h : ∀ r : Root s, r.elem (Decoder.entry g r) ∈ S) :
    g ∈ S ^ Fintype.card (Root s) := by
  -- Induct over the entries to include, prepending an entry on a maximal row.
  let part (t : Finset (Root s)) : G s R :=
    G.ofEntry fun r => if r ∈ t then Decoder.entry g r else 0
  suffices hall : ∀ t, part t ∈ S ^ t.card by
    simpa [part] using hall Finset.univ
  intro t
  induction t using Finset.induction_on_max_value Root.i with
  | empty =>
    simp only [Finset.card_empty, pow_zero, Set.mem_one]
    apply entry_ext
    intro r
    simp [part]
  | insert r t hr hmax ih =>
    rw [Finset.card_insert_of_notMem hr, pow_succ']
    refine ⟨_, h r, _, ih, entry_ext ?_⟩
    intro q
    rw [entry_mul, Finset.sum_eq_zero, add_zero]
    · by_cases he : r = q
      · subst q; simp [part, Root.entry_elem, hr]
      · simp [part, Root.entry_elem, he, Ne.symm he]
    · intro k _
      rw [Root.entry_elem]
      split
      · subst r
        have hn : q.right k ∉ t := fun ht => k.property.1.not_ge (hmax _ ht)
        simp [part, hn]
      · exact zero_mul _
end

private theorem simple_of_step_one (r : Root s) (h : r.step = 1) :
    ∃ i, r = Root.simple i := by
  unfold Root.step at h
  refine ⟨⟨r.i.val, by omega⟩, Root.ext (Fin.ext rfl) (Fin.ext ?_)⟩
  change _ = r.i.val + 1
  omega

private theorem split_right (r : Root s) (h : 1 < r.step) :
    ∃ k : r.Mid, (r.right k).step = 1 := by
  unfold Root.step at h
  refine ⟨⟨⟨r.j.val - 1, by omega⟩, ?_, ?_⟩, ?_⟩
  · change r.i.val < r.j.val - 1
    omega
  · change r.j.val - 1 < r.j.val
    omega
  · change r.j.val - (r.j.val - 1) = 1
    omega

/-- Simple-root letters of size at most `M`. -/
def letters (s M : ℕ) : Set (G s ℤ) :=
  {z | ∃ (i : Fin s) (t : ℤ), t.natAbs ≤ M ∧ z = simple i t}

theorem one_letters (s M : ℕ) [NeZero s] : 1 ∈ letters s M :=
  ⟨0, 0, Nat.zero_le _, (simple_zero _).symm⟩

theorem inv_letters_pow {M n : ℕ} {z : G s ℤ} (h : z ∈ letters s M ^ n) :
    z⁻¹ ∈ letters s M ^ n := by
  have hs : (letters s M)⁻¹ ⊆ letters s M := by
    rintro x ⟨i, t, ht, hz⟩
    exact ⟨i, -t, by simpa using ht, by rw [simple_neg, ← hz, inv_inv]⟩
  refine Set.pow_subset_pow_left hs ?_
  simpa only [inv_pow, Set.inv_mem_inv] using h

/-- Using two factors at cost `m` each produces their commutator at cost `4*m`. -/
private theorem comm_cost (r : Root s) (k : r.Mid) {M m : ℕ} {x y : ℤ}
    (hx : (r.left k).elem x ∈ letters s M ^ m)
    (hy : (r.right k).elem y ∈ letters s M ^ m) :
    r.elem (x * y) ∈ letters s M ^ (4 * m) := by
  rw [← elem_commutator r k, show 4 * m = m + m + m + m by omega,
    pow_add, pow_add, pow_add]
  exact Set.mul_mem_mul
    (Set.mul_mem_mul (Set.mul_mem_mul hx hy) (inv_letters_pow hx)) (inv_letters_pow hy)

theorem elem_cost [NeZero s] {M : ℕ} (hM : 0 < M)
    (w : ℕ) (r : Root s) (hw : r.step ≤ w) (n : ℕ) (hn : n ≤ M ^ r.step) :
    r.elem (n : ℤ) ∈ letters s M ^ (8 ^ w : ℕ) := by
  induction w generalizing r n with
  | zero => have := r.step_pos; omega
  | succ w ih =>
    rcases (Nat.succ_le_of_lt r.step_pos).eq_or_lt with he | he
    · obtain ⟨i, rfl⟩ := simple_of_step_one r he.symm
      apply Set.subset_pow (one_letters ..) (pow_ne_zero _ (by decide))
      exact ⟨i, n, by simpa using hn, rfl⟩
    -- Split off the last column step and make two products via commutators.
    obtain ⟨k, hright⟩ := split_right r he
    have hpair (x y : ℕ) (hx : x ≤ M ^ (r.left k).step) (hy : y ≤ M) :
        r.elem ((x * y : ℕ) : ℤ) ∈ letters s M ^ (4 * 8 ^ w : ℕ) := by
      rw [Nat.cast_mul]
      exact comm_cost r k
        (ih _ (by have := r.step_left_lt k; omega) _ hx)
        (ih _ (by omega) _ (by simpa only [hright, pow_one] using hy))
    have hq : n / M ≤ M ^ (r.left k).step := Nat.div_le_of_le_mul (by
      rw [← pow_succ', ← hright, r.step_add]
      exact hn)
    rw [show n = n / M * M + 1 * (n % M) by rw [one_mul, Nat.div_add_mod'],
      Nat.cast_add, Root.elem_add,
      show (8 : ℕ) ^ (w + 1) = 4 * 8 ^ w + 4 * 8 ^ w by rw [pow_succ]; omega,
      pow_add]
    exact Set.mul_mem_mul (hpair _ _ hq le_rfl)
      (hpair 1 _ (Nat.one_le_pow _ _ hM) (Nat.mod_lt _ hM).le)

/-- Extract prefix masks once membership in a power has been shown.
Allowing trailing identities makes later inductions easier. -/
theorem prefixes {α : Type*} [Monoid α] (S : Set α) (hone : 1 ∈ S)
    {x : α} {n : ℕ} (h : x ∈ S ^ n) :
    ∃ F : ℕ → α, F 0 = 1 ∧ F n = x ∧
      (∀ k, F k ∈ S ^ n) ∧ ∀ k, ∃ z ∈ S, F (k + 1) = F k * z := by
  induction n generalizing x with
  | zero =>
    simp only [pow_zero, Set.mem_one] at h
    refine ⟨fun _ => 1, rfl, h.symm, fun _ => Set.one_mem_pow hone, fun _ => ?_⟩
    exact ⟨1, hone, (one_mul _).symm⟩
  | succ n ih =>
    rw [pow_succ'] at h
    obtain ⟨a, ha, b, hb, rfl⟩ := h
    obtain ⟨F, h0, hn, he, hs⟩ := ih hb
    let F' : ℕ → α
      | 0 => 1
      | k + 1 => a * F k
    refine ⟨F', rfl, congrArg (a * ·) hn, ?_, ?_⟩
    · rintro (_ | k)
      · exact Set.one_mem_pow hone
      rw [pow_succ']
      exact Set.mul_mem_mul ha (he k)
    · rintro (_ | k)
      · exact ⟨a, ha, by simp [F', h0]⟩
      obtain ⟨z, hz, hF⟩ := hs k
      exact ⟨z, hz, by simp [F', hF, mul_assoc]⟩

end OAI.NumberTheory.ABC.Transport.BoxAux
