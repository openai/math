module

public import Mathlib.Data.Rat.Floor
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Int.Interval
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
Centered finite dyadic expansion; resolving endpoint errors.
-/

@[expose] public section
noncomputable section

namespace OAI.Geometry.Langlands.EF.Template

def trunc (c : ℚ) (k : ℤ) : ℤ := ⌊c / 2 ^ k⌋

private theorem rem_bounds (c : ℚ) (k : ℤ) :
    0 ≤ c - 2 ^ k * trunc c k ∧ c - 2 ^ k * trunc c k < 2 ^ k := by
  have hp : 0 < (2 : ℚ) ^ k := zpow_pos (by decide) _
  have u : (trunc c k : ℚ) ≤ c / 2 ^ k := Int.floor_le _
  have v : c / 2 ^ k < (trunc c k : ℚ) + 1 := Int.lt_floor_add_one _
  rw [le_div_iff₀ hp] at u
  rw [div_lt_iff₀ hp] at v
  constructor <;> linarith

def digit (c : ℚ) (k : ℤ) : ℤ := trunc c k - 2 * trunc c (k + 1)

theorem abs_digit (c : ℚ) (k : ℤ) : |digit c k| ≤ 1 := by
  have hp : 0 < (2 : ℚ) ^ k := zpow_pos (by decide) _
  obtain ⟨a, b⟩ := rem_bounds c k
  obtain ⟨d, e⟩ := rem_bounds c (k + 1)
  rw [zpow_add_one₀ (by decide : (2 : ℚ) ≠ 0)] at d e
  have h : -2 < (digit c k : ℚ) ∧ (digit c k : ℚ) < 2 := by
    unfold digit
    push_cast
    constructor <;> apply lt_of_mul_lt_mul_left _ hp.le <;> linarith
  norm_cast at h
  rw [abs_le]
  omega

variable {I : Type} [Fintype I]

private def partialSum (c : I → ℚ) (a : I → ℤ) (z : ℚ) (k : ℤ) : ℚ :=
  z + 2 ^ k * ∑ i, (trunc (c i) k : ℚ) * a i

private theorem telescope (c : I → ℚ) (a : I → ℤ) (z : ℚ) (k l : ℤ) (h : k + 1 ≤ l) :
    ∑ j ∈ Finset.Ioo k l, (2 : ℚ) ^ j * ∑ i, (digit (c i) j : ℚ) * a i =
      partialSum c a z (k + 1) - partialSum c a z l := by
  induction l, h using Int.leInduction with
  | base =>
    rw [show Finset.Ioo k (k + 1) = ∅ by ext; simp; omega]
    simp
  | succ l h ih =>
    rw [show Finset.Ioo k (l + 1) = insert l (Finset.Ioo k l) by ext; simp; omega]
    rw [Finset.sum_insert (by simp), ih]
    simp only [digit, Int.cast_sub, Int.cast_mul, Int.cast_ofNat, sub_mul,
      Finset.sum_sub_distrib]
    simp only [show ∀ i, (2 : ℚ) * trunc (c i) (l + 1) * a i =
      2 * ((trunc (c i) (l + 1) : ℚ) * a i) from fun _ => mul_assoc .., ← Finset.mul_sum]
    unfold partialSum
    rw [zpow_add_one₀ (show (2 : ℚ) ≠ 0 by decide) l]
    ring

private theorem partial_bound (c : I → ℚ) (a : I → ℤ) (z d err : ℚ)
    (h : |d - (∑ i, c i * a i) - z| ≤ err) (k : ℤ) :
    |d - partialSum c a z k| ≤ err + 2 ^ k * ∑ i, |(a i : ℚ)| := by
  have e : d - partialSum c a z k =
      (d - (∑ i, c i * a i) - z) + ∑ i, (c i - 2 ^ k * trunc (c i) k) * a i := by
    simp only [partialSum, sub_mul, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum]
    ring
  rw [e]
  refine (abs_add_le ..).trans (add_le_add h ((Finset.abs_sum_le_sum_abs ..).trans ?_))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [abs_mul, abs_of_nonneg (rem_bounds (c i) k).1]
  exact mul_le_mul_of_nonneg_right (rem_bounds (c i) k).2.le (abs_nonneg _)

/-- Reconstruct exactly with two bounded endpoint corrections. -/
theorem ends (M : ℕ) (hM : 0 < M)
    (c : I → ℚ) (a : I → ℤ) (d : ℤ) (hd : |d| ≤ 1)
    (z : ℤ)
    (h : |(d : ℚ) - (∑ i, c i * a i) - 2 ^ M * z| ≤ 2 ^ (-(M : ℤ))) :
    ∃ lo hi : ℤ,
      |lo| ≤ 2 + 2 * ∑ i, |a i| ∧ |hi| ≤ 2 + 2 * ∑ i, |a i| ∧
      (d : ℚ) = (2 : ℚ) ^ (-(M : ℤ)) * lo + 2 ^ M * hi +
        ∑ k ∈ Finset.Ioo (-(M : ℤ)) M, 2 ^ k * ∑ i, (digit (c i) k : ℚ) * a i := by
  let lo : ℤ := 2 ^ M * (d - 2 ^ M * z) - 2 * ∑ i, trunc (c i) (- (M : ℤ) + 1) * a i
  let hi : ℤ := z + ∑ i, trunc (c i) M * a i
  have ge : 1 ≤ (2 : ℚ) ^ M := one_le_pow₀ (by decide)
  have pos : 0 < (2 : ℚ) ^ (-(M : ℤ)) := zpow_pos (by decide) _
  have small : (2 : ℚ) ^ (-(M : ℤ)) ≤ 1 := by
    rw [zpow_neg, zpow_natCast]
    exact inv_le_one_of_one_le₀ ge
  have upper : (2 : ℚ) ^ M * hi = partialSum c a (2 ^ M * z) M := by
    simp [partialSum, hi, mul_add]
  have lower : (2 : ℚ) ^ (-(M : ℤ)) * lo =
      d - partialSum c a (2 ^ M * z) (-(M : ℤ) + 1) := by
    rw [partialSum, zpow_add_one₀ (by decide : (2 : ℚ) ≠ 0)]
    simp only [lo]
    push_cast
    rw [mul_sub, ← mul_assoc, zpow_neg, zpow_natCast, inv_mul_cancel₀ (ne_of_gt (by linarith))]
    ring
  have ab (b : ℚ) {a : ℚ} (ha : 0 ≤ a) : a * |b| = |a * b| := by rw [abs_mul, abs_of_nonneg ha]
  refine ⟨lo, hi, ?_, ?_, ?_⟩
  · suffices |(lo : ℚ)| ≤ 2 + 2 * ∑ i, |(a i : ℚ)| by exact_mod_cast this
    apply le_of_mul_le_mul_left _ pos
    rw [ab _ pos.le, lower]
    refine (partial_bound c a _ _ _ h _).trans ?_
    rw [zpow_add_one₀ (by decide : (2 : ℚ) ≠ 0)]
    linarith only [pos]
  · suffices |(hi : ℚ)| ≤ 2 + 2 * ∑ i, |(a i : ℚ)| by exact_mod_cast this
    have p : 0 < (2 : ℚ) ^ M := zero_lt_one.trans_le ge
    apply le_of_mul_le_mul_left _ p
    rw [ab _ p.le, upper]
    have u := partial_bound c a _ _ _ h M
    rw [zpow_natCast] at u
    have hd' : |(d : ℚ)| ≤ 1 := by exact_mod_cast hd
    have v : 0 ≤ (2 : ℚ) ^ M * ∑ i, |(a i : ℚ)| :=
      mul_nonneg p.le (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    rw [abs_le] at hd' u ⊢
    constructor <;> linarith only [hd', u, ge, small, v]
  · rw [lower, upper, telescope c a (2 ^ M * z) _ _ (by omega)]
    ring

end OAI.Geometry.Langlands.EF.Template
