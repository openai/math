module
public import OAI.NumberTheory.HeckeWeil.Flats.Euc.Scatter

/-! Iterate translation contraction. -/

set_option autoImplicit false
@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats.Euc

open OAI.NumberTheory.Transcendence.Schanuel.TensorPrice

namespace Box

open Finset
open scoped BigOperators
open Filter

variable [Laws] {k : ℕ} {A ρ τ : ℝ}

/-- Iterate `Gain` on a `k`-ary tree of fixed depth `j` over support-size fraction `1/r`; `n`
large and divisible ensures concentration and that we can partition translations evenly. -/
lemma stage (k0 : 0 < k) (pos : 0 < A)
    (rho : 0 < ρ) (tau : 0 < τ) (gain : Gain k ρ τ)
    (j r : ℕ) (r0 : 0 < r) :
    ∀ᶠ n : ℕ in atTop, ∀ b, ∀ p : Price ℚ (Word n b), Smooth A p →
      ∀ m, n = r * (k ^ j * m) → ∀ x, wt x ≤ k ^ j * m →
        shift (hop p) x ≤ ρ ^ j * A ^ 2 / r := by
  induction j generalizing r with
  | zero =>
    filter_upwards [eventually_gt_atTop 0] with n np b p h m e x wx
    apply expect_le univ_nonempty
    intro y _
    apply (h _ _).trans
    rw [H_step, pow_zero, one_mul]
    field_simp
    exact_mod_cast (Nat.mul_le_mul_right r wx).trans (le_of_eq (by rw [mul_comm, ← e]))
  | succ j ih =>
    let w := ρ ^ j * A ^ 2 / (r * k : ℕ)
    have w0 : 0 < w := by unfold w; positivity
    filter_upwards [ih (r * k) (by positivity), calm pos (mul_pos tau w0)]
      with n step calm b p h m e x wx
    rw [pow_succ', mul_assoc] at wx
    rw [pow_succ', mul_assoc k, ← mul_assoc] at e
    obtain ⟨a, d, rfl⟩ := partition x _ _ wx
    apply (gain p bit w w0 (calm b p h) a (fun i => step b p h m e _ (d i))).trans
    apply le_of_eq
    unfold w
    rw [pow_succ' ρ, Nat.cast_mul]
    field_simp

/-- Iterate until we beat `1`. -/
lemma small_mean (k0 : 0 < k) (pos : 0 < A) (fail : ¬Flat k) :
    ∃ q : ℕ, 0 < q ∧ ∀ᶠ n in atTop, q ∣ n →
      ∀ b, ∀ p : Price ℚ (Word n b), Smooth A p →
        ∃ x, (𝔼 y, p.d x y) ≤ 1 := by
  obtain ⟨ρ, τ, hr, ht, g⟩ := gain fail k0
  obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one (one_div_pos.mpr (sq_pos_of_pos pos)) hr.2
  refine ⟨k ^ j, by positivity, ?_⟩
  filter_upwards [stage k0 pos hr.1 ht g j 1 Nat.zero_lt_one]
    with n stage dvd b p h
  obtain ⟨m, rfl⟩ := dvd
  have t : (𝔼 x, 𝔼 y, hop p x y) ≤ 1 := by
    rw [pairs]
    apply expect_le univ_nonempty
    intro a _
    apply (stage b p h m (by simp) a (max_wt _)).trans
    simpa using ((lt_div_iff₀ (sq_pos_of_pos pos)).mp hj).le
  obtain ⟨x, _, tx⟩ := exists_le_of_expect_le univ_nonempty t
  refine ⟨x, ?_⟩
  have e := expect_le_expect (s := univ) (fun y _ =>
    show 2 * p.d x y ≤ 1 + hop p x y by unfold hop; linarith [sq_nonneg (p.d x y - 1)])
  rw [← mul_expect, expect_add_distrib, Fintype.expect_const] at e
  linarith

end Box
end OAI.NumberTheory.HeckeWeil.Flats.Euc
