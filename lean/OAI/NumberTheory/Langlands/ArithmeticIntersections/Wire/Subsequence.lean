module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Growth test for the transposition lower bound

Interpolating the wire table gives `tₖ ≥ 2vₖ - vₖ₊₁ - O(1)`; if
`vₖ ≍ √(2^k)`, the RHS has the same growth frequently.
-/

@[expose] public section

open Filter
open scoped Topology

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Wire

lemma frequently_ratio (f : ℕ → ℝ) {C a : ℝ}
    (ha : 1 < a) (h : ∀ᶠ n in atTop, 0 < f n ∧ f n ≤ C) :
    ∃ᶠ n in atTop, f (n+1) ≤ a * f n := by
  by_contra hf
  rw [not_frequently] at hf
  obtain ⟨N,hN⟩ := eventually_atTop.1 (h.and hf)
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (C / f N) ha
  refine (hk.not_ge ((le_div_iff₀ (hN N le_rfl).1.1).2
    (le_trans ?_ (hN (N+k) (by omega)).1.2)))
  clear hk
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_assoc, ← Nat.add_assoc]
    exact (mul_le_mul_of_nonneg_left ih (by linarith)).trans
      (le_of_not_ge (hN (N+k) (by omega)).2)

lemma frequently_lower {t v : ℕ → ℝ} {c C d L : ℝ} (hc : 0 < c) (hL : 0 < L)
    (hv : ∀ᶠ k in atTop,
      c * √(2^k*L) ≤ v k ∧ v k ≤ C * √(2^k*L))
    (ht : ∀ᶠ k in atTop, 2 * v k - v (k+1) - d ≤ t k) :
    ∃ᶠ k in atTop, c/4 * √(2^k*L) ≤ t k := by
  let f := fun k ↦ v k / √(2^k*L)
  have h : ∃ᶠ k in atTop, f (k+1) ≤ ((3/2)/√2) * f k := by
    apply frequently_ratio _ (C := C)
    · rw [lt_div_iff₀ (by positivity)]
      nlinarith [Real.sq_sqrt (by norm_num : (2 : ℝ) ≥ 0)]
    filter_upwards [hv] with k hk
    exact ⟨div_pos ((mul_pos hc (by positivity)).trans_le hk.1) (by positivity),
      (div_le_iff₀ (by positivity)).2 hk.2⟩
  have hl : Tendsto (fun k : ℕ ↦ c * √(2^k*L)) atTop atTop :=
    (Real.tendsto_sqrt_atTop.comp
        ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num)).atTop_mul_const hL)).const_mul_atTop hc
  refine (((h.and_eventually hv).and_eventually ht).and_eventually
    (hl.eventually (eventually_ge_atTop (4*d)))).mono ?_
  rintro k ⟨⟨⟨hr,hv'⟩,ht'⟩,hl'⟩
  unfold f at hr
  rw [pow_succ', mul_assoc, Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)] at hr
  field_simp at hr
  linarith

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Wire
