module

public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.Analysis.Complex.Basic
import Mathlib.RingTheory.Polynomial.IsIntegral


public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

open Polynomial NumberField

namespace Round

variable {K : Type*} [Field K] [NumberField K]


/-- A fixed covering radius suffices for adjusting coefficients. -/
lemma covering (K : Type*) [Field K] [NumberField K] :
    ∃ B : ℝ, 0 < B ∧ ∀ x : K, ∃ y, IsIntegral ℤ y ∧
      ∀ σ : K →+* ℂ, ‖σ (x - y)‖ ≤ B := by
  have : Finite (K →+* ℂ) := Finite.of_surjective (fun σ : K →ₐ[ℚ] ℂ ↦ σ.toRingHom)
    fun σ ↦ ⟨{ σ with commutes' := fun q ↦ map_ratCast σ q }, rfl⟩
  let e := integralBasis K
  obtain ⟨B, hB⟩ := (Set.finite_range (fun σ : K →+* ℂ ↦ ∑ i, ‖σ (e i)‖)).bddAbove
  refine ⟨max B 1, by positivity, fun x ↦ ⟨∑ i, ⌊e.repr x i⌋ • e i, ?_, fun σ ↦ ?_⟩⟩
  · refine (integralClosure ℤ K).sum_mem (fun i _ ↦ (integralClosure ℤ K).zsmul_mem ?_ _)
    rw [show e i = _ from integralBasis_apply K i]
    exact (RingOfIntegers.basis K i).property
  · apply le_trans _ ((hB (Set.mem_range_self σ)).trans (le_max_left B _))
    nth_rw 1 [← e.sum_repr x]
    rw [← Finset.sum_sub_distrib, map_sum]
    refine (norm_sum_le ..).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [← Int.cast_smul_eq_zsmul ℚ, ← sub_smul, map_rat_smul,
      ← Rat.cast_smul_eq_qsmul ℝ, norm_smul]
    apply mul_le_of_le_one_left (norm_nonneg _)
    rw [Real.norm_eq_abs]
    exact_mod_cast (show |e.repr x i - ⌊e.repr x i⌋| ≤ 1 by
      rw [abs_of_nonneg (Int.fract_nonneg _)]
      exact (Int.fract_lt_one _).le)

lemma nat_clears {R : Type*} [Field R] [CharZero R] {x : R} (hx : IsAlgebraic ℚ x) :
    ∃ d : ℕ, 0 < d ∧ IsIntegral ℤ (d * x) := by
  obtain ⟨d, hd, hi⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ R).mpr hx).exists_integral_multiple
  refine ⟨d.natAbs, Int.natAbs_pos.mpr hd, ?_⟩
  rcases Int.natAbs_eq d with h|h <;> rw [h] at hi
  · simpa [nsmul_eq_mul] using hi
  · simpa [nsmul_eq_mul] using hi.neg

lemma choose_power (t d : ℕ) (hd : 0 < d) :
    ∃ n, t < n ∧ ∀ i, n - i ≤ t → d ^ (n - i) ∣ n.choose i := by
  have h : t < t.factorial * d ^ t * (t + 1) :=
    (Nat.lt_succ_self t).trans_le (Nat.le_mul_of_pos_left _ (Nat.mul_pos t.factorial_pos (by positivity)))
  refine ⟨_, h, fun i hi ↦ ?_⟩
  generalize hn : t.factorial * d ^ t * (t + 1) = n at *
  cases hj : n - i with
  | zero => simp
  | succ j =>
    obtain (_|n) := n
    · omega
    rw [← Nat.choose_symm (show i ≤ n+1 by omega), hj]
    apply (Nat.dvd_of_mul_dvd_mul_right (Nat.succ_pos j))
    rw [← Nat.add_one_mul_choose_eq]
    apply dvd_mul_of_dvd_left
    rw [← hn]
    apply dvd_mul_of_dvd_left
    rw [mul_comm]
    exact mul_dvd_mul (Nat.dvd_factorial (by omega) (by omega)) (pow_dvd_pow d (by omega))

lemma high_power (x : K) (t : ℕ) :
    ∃ n, t < n ∧ ∀ i, n - t ≤ i → IsIntegral ℤ (((X - C x) ^ n).coeff i) := by
  obtain ⟨d, hd, hx⟩ := nat_clears (Algebra.IsAlgebraic.isAlgebraic (-x))
  obtain ⟨n, hn, h⟩ := choose_power t d hd
  refine ⟨n, hn, fun i hi ↦ ?_⟩
  obtain ⟨m, hm⟩ := h i (by omega)
  rw [sub_eq_add_neg, ← map_neg, coeff_X_add_C_pow, hm, Nat.cast_mul,
    Nat.cast_pow, ← mul_assoc, ← mul_pow]
  rw [mul_comm] at hx
  exact (hx.pow _).mul (isIntegral_natCast (R := ℤ) _)

omit [NumberField K] in
/-- Fix the top (already integral) coefficients. Work downwards; we maintain a
lower bound on the norm of the polynomial outside the radius. -/
lemma adjust (x : K) {a B D : ℝ}
    (hB : ∀ y : K, ∃ z, IsIntegral ℤ z ∧ ∀ σ : K →+* ℂ, ‖σ (y - z)‖ ≤ B)
    (hD : 0 < D) (hDB : D + B ≤ D * a)
    (k : ℕ) (p : K[X]) (hp : p.Monic) (hne : p.natDegree ≠ 0)
    (hk : k ≤ p.natDegree)
    (hint : ∀ i, k ≤ i → IsIntegral ℤ (p.coeff i))
    (hlow : ∀ (σ : K →+* ℂ) z, a ≤ ‖z - σ x‖ → D * ‖z - σ x‖ ^ k ≤ ‖p.eval₂ σ z‖) :
    ∃ q : K[X], q.Monic ∧ q.natDegree ≠ 0 ∧ (∀ i, IsIntegral ℤ (q.coeff i)) ∧
      ∀ (σ : K →+* ℂ) z, q.eval₂ σ z = 0 → ‖z - σ x‖ < a := by
  induction k generalizing p with
  | zero =>
    refine ⟨p, hp, hne, fun i ↦ hint i i.zero_le, fun σ z hz ↦ ?_⟩
    by_contra! h
    exact hD.not_ge (by simpa [hz] using hlow σ z h)
  | succ k ih =>
    obtain ⟨y, hy, hyB⟩ := hB (p.coeff k)
    let e := C (p.coeff k - y) * (X - C x) ^ k
    have he : e.natDegree ≤ k :=
      (natDegree_C_mul_le ..).trans (by simp [natDegree_pow])

    have hep : e.natDegree < p.natDegree := by omega
    have hn := natDegree_sub_eq_left_of_natDegree_lt hep
    refine ih (p - e) (hp.sub_of_left (degree_lt_degree hep)) (by omega) (by omega) ?_ ?_
    · intro i hi
      rw [coeff_sub]
      rcases hi.eq_or_lt with rfl|hi
      · dsimp only [e]
        rw [coeff_C_mul, sub_eq_add_neg X, ← map_neg, coeff_X_add_C_pow]
        simpa using hy
      rw [coeff_eq_zero_of_natDegree_lt (he.trans_lt hi), sub_zero]
      exact hint i hi
    · intro σ z hz
      have bound : ‖e.eval₂ σ z‖ ≤ B * ‖z - σ x‖ ^ k := by
        simpa [e, eval₂_pow] using
          mul_le_mul_of_nonneg_right (hyB σ) (show 0 ≤ ‖z - σ x‖ ^ k by positivity)
      rw [eval₂_sub]
      apply le_trans _ (norm_sub_norm_le ..)
      apply le_sub_iff_add_le.mpr
      apply (add_le_add le_rfl bound).trans
      apply le_trans _ (hlow σ z hz)
      rw [← add_mul, pow_succ', ← mul_assoc]
      gcongr
      exact hDB.trans (by gcongr)

/-- Integral polynomial whose roots are all close to the target. -/
lemma polynomial (x : K) {a : ℝ} (ha : 1 < a) :
    ∃ q : K[X], q.Monic ∧ q.natDegree ≠ 0 ∧ (∀ i, IsIntegral ℤ (q.coeff i)) ∧
      ∀ (σ : K →+* ℂ) z, q.eval₂ σ z = 0 → ‖z - σ x‖ < a := by
  obtain ⟨B, hB, hcov⟩ := covering K
  let D := B / (a - 1)
  have hD : 0 < D := div_pos hB (sub_pos.mpr ha)
  have hDB : D + B ≤ D * a := by
    have h : D * (a - 1) = B := div_mul_cancel₀ _ (sub_pos.mpr ha).ne'
    linarith
  obtain ⟨t, ht⟩ := pow_unbounded_of_one_lt D ha
  obtain ⟨n, hn, hx⟩ := high_power x t
  have hdeg : ((X - C x) ^ n).natDegree = n := by simp [natDegree_pow]
  refine adjust x hcov hD hDB (n - t) _ ((monic_X_sub_C x).pow n)
    (by omega) (by omega) hx ?_
  intro σ z hz
  rw [eval₂_pow, eval₂_sub, eval₂_X, eval₂_C, norm_pow]
  calc
    _ ≤ ‖z - σ x‖ ^ t * ‖z - σ x‖ ^ (n - t) := by
      have ha₀ := zero_lt_one.trans ha
      gcongr
      exact ht.le.trans (by gcongr)
    _ = _ := by rw [← pow_add, Nat.add_sub_of_le hn.le]

end Round

theorem roundAlgInt_numberField {K Ω : Type*} [Field K] [NumberField K]
    [Field Ω] [IsAlgClosed Ω] (ι : K →+* Ω) (x : K) {a : ℝ} (ha : 1 < a) :
    ∃ y, IsIntegral ℤ y ∧ ∀ σ : Ω →+* ℂ, ‖σ y - σ (ι x)‖ < a := by
  obtain ⟨q, hq, hd, hi, hc⟩ := Round.polynomial x ha
  have hd' : (q.map ι).natDegree ≠ 0 := by rwa [hq.natDegree_map]
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_root (q.map ι)
    (natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero hd')).ne'
  refine ⟨y, IsIntegral.of_aeval_monic_of_isIntegral_coeff (hq.map ι) hd'
    (hy.eq_zero.symm ▸ isIntegral_zero) ?_, fun σ ↦ hc (σ.comp ι) _ ?_⟩
  · intro i
    rw [coeff_map]
    exact (hi i).map ι.toIntAlgHom
  · rw [← eval₂_map, eval₂_at_apply, hy.eq_zero, map_zero]

open IntermediateField in
theorem roundAlgInt {Ω : Type*} [Field Ω] [CharZero Ω] [IsAlgClosed Ω]
    {x : Ω} (hx : IsAlgebraic ℚ x) {a : ℝ} (ha : 1 < a) :
    ∃ y, IsIntegral ℤ y ∧ ∀ σ : Ω →+* ℂ, ‖σ y - σ x‖ < a := by
  have := adjoin.finiteDimensional hx.isIntegral
  have : NumberField ℚ⟮x⟯ := ⟨⟩
  exact roundAlgInt_numberField ℚ⟮x⟯.val.toRingHom (AdjoinSimple.gen ℚ x) ha

theorem round_algInt (x : AlgebraicClosure ℚ) :
    ∃ y, IsIntegral ℤ y ∧ ∀ σ : AlgebraicClosure ℚ →+* ℂ, ‖σ x - σ y‖ ≤ 2 := by
  have : Algebra.IsAlgebraic ℚ (AlgebraicClosure ℚ) := AlgebraicClosure.isAlgebraic ℚ
  obtain ⟨y, hy, hc⟩ := roundAlgInt (Algebra.IsAlgebraic.isAlgebraic x) one_lt_two
  exact ⟨y, hy, fun σ ↦ by rw [norm_sub_rev]; exact (hc σ).le⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
