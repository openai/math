module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sums.Basic
public import Mathlib.Data.Nat.Factorization.PrimePow

/-!
# Higher prime powers

They form a square-root-size set, so their terms in the prime
estimates are negligible to the precision available even if known
only to satisfy the growth bound.

For rate estimates on sums aggregated by norm, see
`OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sums.Sparse`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sums

open Filter

/-- Encode p^(2h+r) by p^h and r. -/
private lemma encode {n : ℕ} (hn : IsPrimePow n) (hc : ¬ n.Prime) :
    ∃ m r : ℕ, 1 ≤ m ∧ m ^ 2 ≤ n ∧ r < 2 ∧ n = m ^ 2 * m.minFac ^ r := by
  obtain ⟨p, k, hp, hk, rfl⟩ := hn
  have hp : p.Prime := Nat.prime_iff.mpr hp
  have hk1 : k ≠ 1 := by rintro rfl; simp [hp] at hc
  refine ⟨p ^ (k/2), k % 2, Nat.one_le_pow _ _ hp.pos, ?_, by omega, ?_⟩
  · rw [← pow_mul]
    exact Nat.pow_le_pow_right hp.pos (by omega)
  · rw [← pow_mul, hp.pow_minFac (by omega), ← pow_add]
    congr 1
    omega

lemma count_higher (X : ℝ) :
    ({n : ℕ | (n : ℝ) ≤ X ∧ IsPrimePow n ∧ ¬ n.Prime}.ncard : ℝ) ≤
      Real.sqrt X * 2 := by
  let s := (Finset.Ioc 0 ⌊Real.sqrt X⌋₊).product (Finset.range 2)
  let val (i : ℕ × ℕ) := i.1 ^ 2 * i.1.minFac ^ i.2
  have h : {n : ℕ | (n : ℝ) ≤ X ∧ IsPrimePow n ∧ ¬ n.Prime} ⊆ (s.image val : Set ℕ) := by
    rintro n ⟨hn, hp, hc⟩
    obtain ⟨m, r, hm, hmn, hr, rfl⟩ := encode hp hc
    have hmx : (m : ℝ) ≤ Real.sqrt X :=
      Real.le_sqrt_of_sq_le (le_trans (by exact_mod_cast hmn) hn)
    exact Finset.mem_image.mpr
      ⟨(m, r), Finset.mem_product.mpr
        ⟨Finset.mem_Ioc.mpr ⟨hm, Nat.le_floor hmx⟩, Finset.mem_range.mpr hr⟩, rfl⟩
  refine (Nat.cast_le.mpr (Set.ncard_le_ncard h)).trans ?_
  rw [Set.ncard_coe_finset]
  refine (Nat.cast_le.mpr Finset.card_image_le).trans ?_
  simpa [s] using mul_le_mul_of_nonneg_right
    (Nat.floor_le (Real.sqrt_nonneg X)) (by norm_num : (0:ℝ) ≤ 2)

variable {d : ℕ → ℂ} {α : ℝ}

lemma Growth.small_sparse (hg : Growth d α) {C : ℝ} (hC : 0 < C)
    (h : ∀ X : ℝ, 2 ≤ X →
      ({n : ℕ | 2 ≤ n ∧ (n : ℝ) ≤ X ∧ d n ≠ 0}.ncard : ℝ) ≤ C * Real.sqrt X) :
    Small d α := by
  classical
  obtain ⟨D, _, hd⟩ := hg
  intro K hK ε hε
  obtain ⟨A, hA, ha⟩ := atom_local α D hK
  obtain ⟨B, hB, hb⟩ := points_size hK
  refine ⟨(C * Real.sqrt B * A) / ε, by positivity, fun X hX => ?_⟩
  have hx : 0 < X := by positivity
  have hl : 0 ≤ Real.log X := Real.log_nonneg (by linarith)
  let s := (finite_points hx hK).toFinset.filter (fun n => d n ≠ 0)
  have hs (n : ℕ) : n ∈ s ↔ n ∈ points X K ∧ d n ≠ 0 := by simp [s]
  have hc : (s.card : ℝ) ≤ C * Real.sqrt (B*X) := by
    refine le_trans (Nat.cast_le.mpr ?_) (h _ (hX.trans (le_mul_of_one_le_left hx.le hB)))
    rw [← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard (fun n hn =>
      let hn' := (hs n).mp hn
      ⟨hn'.1.1, hb X hx n hn'.1, hn'.2⟩)
      ((finite_initial _).subset fun _ hn => ⟨hn.1, hn.2.1⟩)
  calc
    _ = ∑ n ∈ s, weight n * ‖d n‖ := by
      rw [mass_eq d hx hK]
      refine (Finset.sum_subset (Finset.filter_subset ..) ?_).symm
      intro n hn hn'
      have : d n = 0 := not_ne_iff.mp (fun he => hn' (Finset.mem_filter.mpr ⟨hn, he⟩))
      simp [this]
    _ ≤ ∑ _n ∈ s, A * X ^ α * Real.log X / X := by
      refine Finset.sum_le_sum fun n hn => ?_
      have hn' := ((hs n).mp hn).1
      exact ha X hX n hn' _ (hd n hn'.1)
    _ ≤ C * Real.sqrt (B*X) * (A * X ^ α * Real.log X / X) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hc (by positivity)
    _ = C * Real.sqrt B * A * X ^ (α - 1/2) * Real.log X := by
      rw [Real.sqrt_mul (by positivity),
        show α - 1/2 = α + 1/2 - 1 by ring, Real.rpow_sub_one hx.ne',
        Real.rpow_add hx, ← Real.sqrt_eq_rpow]
      ring
    _ ≤ _ := absorb_log hx (by positivity) hε

lemma Growth.small_higher (hd : Growth d α)
    (hs : ∀ᶠ n in cofinite, d n ≠ 0 → IsPrimePow n ∧ ¬ n.Prime) :
    Small d α := by
  let s := {n | ¬ (d n ≠ 0 → IsPrimePow n ∧ ¬ n.Prime)}
  have hf : s.Finite := eventually_cofinite.mp hs
  refine hd.small_sparse (C := s.ncard + 2) (by positivity) fun X hX => ?_
  let t := {n : ℕ | (n : ℝ) ≤ X ∧ IsPrimePow n ∧ ¬ n.Prime}
  have ht : t.Finite :=
    (Set.finite_Iic ⌊X⌋₊).subset fun _ hn => Nat.le_floor hn.1
  have h : {n : ℕ | 2 ≤ n ∧ (n : ℝ) ≤ X ∧ d n ≠ 0} ⊆ s ∪ t := by
    rintro n ⟨-, hn, hne⟩
    exact or_iff_not_imp_left.mpr fun hn' => ⟨hn, not_not.mp hn' hne⟩
  refine (Nat.cast_le.mpr
    ((Set.ncard_le_ncard h (hf.union ht)).trans (Set.ncard_union_le s t))).trans ?_
  rw [Nat.cast_add, add_mul, mul_comm 2]
  exact add_le_add (le_mul_of_one_le_right (by positivity)
    (Real.le_sqrt_of_sq_le (by linarith))) (count_higher X)

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sums
