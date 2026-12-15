module

public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Data.Fin.Tuple.NatAntidiagonal
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni

import Mathlib.Tactic.LinearCombination

@[expose] public section
noncomputable section

open Finset Real
open scoped BigOperators

namespace OAI.Combinatorics

/-- Weak compositions of `d` into `n` parts. -/
abbrev WeakComposition (n d : ℕ) := {f : Fin n → ℕ // ∑ i, f i = d}

namespace WeakComposition

variable {n d : ℕ}

lemma le (k : WeakComposition n d) (i : Fin n) : k.val i ≤ d :=
  (single_le_sum (f := k.val) (by intros; omega) (mem_univ i)).trans_eq k.property

/-- Enumerate tuples with Mathlib's antidiagonal, keeping the sum equation available
as the subtype property. -/
instance : Fintype (WeakComposition n d) :=
  Fintype.subtype (Finset.Nat.antidiagonalTuple n d) fun _ => Finset.Nat.mem_antidiagonalTuple

private lemma sum_single (j : Fin n) (v : ℕ) :
    ∑ i, (Pi.single j v : Fin n → ℕ) i = v := by
  simp [Pi.single_apply]

instance [NeZero n] : Nonempty (WeakComposition n d) :=
  ⟨⟨Pi.single 0 d, sum_single ..⟩⟩

def more (j : Fin n) (k : WeakComposition n d) : WeakComposition n (d+1) :=
  ⟨k.1 + Pi.single j 1, by simp only [Pi.add_apply, sum_add_distrib, k.2, sum_single]⟩

lemma more_injective (j : Fin n) : Function.Injective (more (d := d) j) := by
  intro k l h
  apply Subtype.ext
  exact add_right_cancel (congrArg Subtype.val h :
    k.1 + Pi.single j 1 = l.1 + Pi.single j 1)

lemma more_range (j : Fin n) (k : WeakComposition n (d+1)) (h : k.val j ≠ 0) :
    k ∈ Set.range (more j) := by
  have hle : Pi.single j 1 ≤ k.1 := by
    intro i
    by_cases hi : i = j
    · subst i
      rw [Pi.single_eq_same]
      exact Nat.pos_of_ne_zero h
    simp [hi]
  obtain ⟨f, hf⟩ := exists_add_of_le hle
  rw [add_comm _ f] at hf
  have hd := k.property
  simp only [hf, Pi.add_apply, sum_add_distrib, sum_single] at hd
  exact ⟨⟨f, add_right_cancel hd⟩, Subtype.ext hf.symm⟩

lemma sum_val (k : WeakComposition n d) : ∑ j, (k.val j : ℝ) = d := by
  exact_mod_cast k.property

lemma sum_val_add_one (k : WeakComposition n d) : ∑ j, ((k.val j : ℝ) + 1) = d + n := by
  simp [sum_add_distrib, sum_val]

lemma sum_more (F : WeakComposition n (d+1) → ℝ) :
    ∑ k : WeakComposition n d, ∑ j, ((k.val j : ℝ) + 1) * F (more j k)
    = ((d : ℝ) + 1) * ∑ k, F k := by
  have h (j : Fin n) :
      ∑ k : WeakComposition n d, ((k.val j : ℝ) + 1) * F (more j k)
      = ∑ k : WeakComposition n (d+1), (k.val j : ℝ) * F k := by
    apply Fintype.sum_of_injective (more j) (more_injective j)
    · intro k hk
      have hk' : k.val j = 0 := not_ne_iff.mp fun h => hk (more_range _ _ h)
      simp [hk']
    · intro k
      simp [more]
  rw [sum_comm]
  simp_rw [h]
  rw [sum_comm]
  simp_rw [← sum_mul, sum_val]
  rw [mul_sum, Nat.cast_add, Nat.cast_one]

/-- Pólya urn step: if we increment part `j` with probability proportional to
`kⱼ + 1` then uniformity is preserved as degree increases by one. -/
lemma expect_more [NeZero n] (F : WeakComposition n (d+1) → ℝ) :
    𝔼 k : WeakComposition n d, ∑ j, ((k.val j : ℝ) + 1) * F (more j k)
    = ((d : ℝ) + n) * 𝔼 k, F k := by
  have hc := sum_more (n := n) (d := d) (fun _ => 1)
  simp [sum_val_add_one] at hc
  rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card, sum_more, ← mul_div_assoc]
  rw [div_eq_div_iff (by positivity) (by positivity)]
  linear_combination - (∑ k, F k) * hc

lemma expect_step (d : ℕ) (i : Fin n) (F G : ℕ → ℝ)
    (h : ∀ k : ℕ, (k+1 : ℝ) * (F (k+1) - F k) = G k) :
    𝔼 k : WeakComposition n (d+1), F (k.val i) =
      (𝔼 k : WeakComposition n d, F (k.val i)) + (𝔼 k : WeakComposition n d, G (k.val i)) / (d + n) := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr i.pos
  have : NeZero n := ⟨i.pos.ne'⟩
  apply mul_left_cancel₀ (show (d : ℝ) + n ≠ 0 by positivity)
  rw [← expect_more, mul_add, mul_div_cancel₀ _ (by positivity),
    mul_expect, ← expect_add_distrib]
  apply expect_congr rfl
  intro k _
  rw [← sum_val_add_one k, sum_mul, ← sub_eq_iff_eq_add', ← sum_sub_distrib,
    sum_eq_single_of_mem i (mem_univ i)]
  · simp [more, ← mul_sub, h]
  · intro j _ hji
    simp [more, hji]

lemma expect_zero (i : Fin n) (F : ℕ → ℝ) :
    𝔼 k : WeakComposition n 0, F (k.val i) = F 0 := by
  have : NeZero n := ⟨i.pos.ne'⟩
  have z (k : WeakComposition n 0) : k.val i = 0 := by
    exact Nat.eq_zero_of_le_zero (k.le i)
  simp_rw [z]
  exact Fintype.expect_const _

/-- Each part of a uniform weak composition has mean `d / n`. -/
lemma expect_val (d : ℕ) (i : Fin n) :
    𝔼 k : WeakComposition n d, (k.val i : ℝ) = d / n := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr i.pos
  have : NeZero n := ⟨i.pos.ne'⟩
  induction d with
  | zero => rw [expect_zero]; simp
  | succ d ih =>
    rw [expect_step d i _ (fun x => (x : ℝ) + 1)]
    · rw [expect_add_distrib, ih, Fintype.expect_const]
      push_cast
      field_simp
    · intro k; push_cast; ring

/-- The second moment of one part of a uniform weak composition. -/
lemma expect_sq (d : ℕ) (i : Fin n) :
    𝔼 k : WeakComposition n d, (k.val i : ℝ)^2 = d / n + 2*d*((d : ℝ)-1)/(n*(n+1)) := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr i.pos
  have : NeZero n := ⟨i.pos.ne'⟩
  induction d with
  | zero =>
    rw [expect_zero i (fun x => (x : ℝ)^2)]
    simp
  | succ d ih =>
    rw [expect_step d i (fun x => (x : ℝ)^2) (fun x => 2*(x : ℝ)^2 + 3*x + 1)]
    · rw [expect_add_distrib, expect_add_distrib, ← mul_expect, ← mul_expect,
        expect_val, Fintype.expect_const, ih]
      push_cast
      field_simp
      ring
    · intro k; push_cast; ring

/-- The second moment is at most `μ + 2 μ²`, where `μ = d / n`. -/
lemma expect_sq_le (d : ℕ) (i : Fin n) :
    𝔼 k : WeakComposition n d, (k.val i : ℝ)^2 ≤ d / n + 2 * ((d : ℝ) / n)^2 := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr i.pos
  rw [expect_sq]
  field_simp
  nlinarith [show (0 : ℝ) ≤ d * n by positivity]

lemma harmonic_sub_le (d : ℕ) (i : Fin n) :
    (harmonic (d+n) : ℝ) - harmonic n ≤ 𝔼 k : WeakComposition n d, (harmonic (k.val i) : ℝ) := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr i.pos
  have : NeZero n := ⟨i.pos.ne'⟩
  induction d with
  | zero =>
    rw [expect_zero i (fun x => harmonic x)]
    simp
  | succ d ih =>
    rw [expect_step d i (fun x => harmonic x) (fun _ => 1)]
    · rw [Fintype.expect_const, Nat.succ_add, harmonic_succ]
      push_cast
      rw [add_sub_right_comm, ← one_div]
      exact add_le_add ih (one_div_le_one_div_of_le (by positivity) (by linarith))
    · intro k
      rw [harmonic_succ]
      push_cast
      rw [add_sub_cancel_left, mul_inv_cancel₀ (by positivity)]

private def fee (x : ℕ) : ℝ := (x + 1) * harmonic x - x

private lemma expect_fee (d : ℕ) (i : Fin n) :
    𝔼 k : WeakComposition n d, fee (k.val i) =
      (d / n + 1) * ((harmonic (d+n) : ℝ) - harmonic n) := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr i.pos
  have : NeZero n := ⟨i.pos.ne'⟩
  induction d with
  | zero =>
    rw [expect_zero]
    simp [fee]
  | succ d ih =>
    rw [expect_step d i fee (fun x => fee x + (x+1 : ℝ))]
    · rw [expect_add_distrib, expect_add_distrib, expect_val, Fintype.expect_const,
        ih, Nat.succ_add, harmonic_succ]
      push_cast
      field_simp
      ring
    · intro k
      unfold fee
      rw [harmonic_succ]
      push_cast
      field_simp
      ring

lemma expect_mul_harmonic_le (d : ℕ) (i : Fin n) :
    𝔼 k : WeakComposition n d, (k.val i : ℝ) * harmonic (k.val i) ≤
      (d / n) * (log (d / n + 1) + 1) := by
  have h (x : ℕ) : (x : ℝ) * harmonic x = fee x - harmonic x + x := by
    unfold fee; ring
  simp_rw [h]
  rw [expect_add_distrib, expect_sub_distrib, expect_fee, expect_val]
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr i.pos
  have hn' : d + n ≠ 0 := Nat.ne_of_gt (Nat.add_pos_right d i.pos)
  have hH : (harmonic (d+n) : ℝ) - harmonic n ≤ log ((d : ℝ) / n + 1) := by
    have A := strictAnti_eulerMascheroniSeq'.antitone (show n ≤ d+n by omega)
    rw [eulerMascheroniSeq', eulerMascheroniSeq', ite_eq_right hn', ite_eq_right i.pos.ne'] at A
    push_cast at A
    rw [div_add_one hn.ne', log_div (by positivity) hn.ne']
    linear_combination A
  linear_combination harmonic_sub_le d i + ((d : ℝ) / n) * hH

/-- Bound the expectation of `k log k` for one part of a uniform weak composition. -/
lemma expect_mul_log_le (d : ℕ) (i : Fin n) :
    𝔼 k : WeakComposition n d, (k.val i : ℝ) * log (k.val i) ≤
      (d / n) * (log (d / n + 1) + 1 - eulerMascheroniConstant) := by
  calc
    _ ≤ 𝔼 k : WeakComposition n d, ((k.val i : ℝ) * harmonic (k.val i) -
        (k.val i : ℝ) * eulerMascheroniConstant) := by
      apply expect_le_expect
      intro k _
      by_cases h : k.val i = 0
      · simp [h]
      · rw [← mul_sub]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have A := eulerMascheroniConstant_lt_eulerMascheroniSeq' (k.val i)
        rw [eulerMascheroniSeq', ite_eq_right h] at A
        linear_combination A.le
    _ ≤ _ := by
      rw [expect_sub_distrib, ← expect_mul _ _ eulerMascheroniConstant, expect_val,
        mul_sub]
      exact sub_le_sub_right (expect_mul_harmonic_le d i) _

end WeakComposition
end OAI.Combinatorics
