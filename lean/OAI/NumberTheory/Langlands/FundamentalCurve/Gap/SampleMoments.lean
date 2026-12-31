module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Gap.Sample
public import OAI.Probability.Langlands.BipolarFourth

/-!
# Moments for two-sign samples
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

namespace FundamentalCurve.Gap

open Probability.Langlands

open scoped BigOperators

variable {I S : Type*} [Fintype I] [DecidableEq I] {n : ℕ}

theorem row_four (i : I) (q : Fin n → ℝ) :
    (𝔼 x, (row x i q)^4) ≤ 3 * (∑ k, (q k)^2)^2 :=
  bipolar_sum_four_le (Prod.mk_right_injective i) q

theorem row_two (i j : I) (q r : Fin n → ℝ) :
    (𝔼 x, row x i q * row x j r) = if i = j then q ⬝ᵥ r else 0 := by
  split
  · rename_i h
    subst j
    exact expect_bipolar_sums_mul (Prod.mk_right_injective i) q r
  rename_i h
  simp only [row, Finset.mul_sum, Finset.sum_mul, Finset.expect_sum_comm]
  have hh (k l : Fin n) (x : I × Fin n → Bool) :
      bipolar (x (i,k)) * q k * (bipolar (x (j,l)) * r l) =
        bipolar (x (i,k)) * bipolar (x (j,l)) * (q k * r l) := by ring
  simp_rw [hh, ← Finset.expect_mul, expect_bipolar_mul]
  simp [h]

private def single (i : I) (q : Fin n → ℝ) (ik : I × Fin n) :=
  if i = ik.1 then q ik.2 else (0 : ℝ)

private theorem single_dot (i j : I) (q r : Fin n → ℝ) :
    single i q ⬝ᵥ single j r = if i = j then q ⬝ᵥ r else 0 := by
  simp [single, dotProduct, Fintype.sum_prod_type, ite_mul, mul_ite, Finset.sum_ite_irrel]

theorem row_sq_sq (i j : I) (h : i ≠ j) (q : Fin n → ℝ) :
    (𝔼 x, (row x i q)^2 * (row x j q)^2) = (q ⬝ᵥ q)^2 := by
  have hb (x : I × Fin n → Bool) (k : I) : row x k q =
      ∑ p, bipolar (x (id p)) * single k q p := by
    simp [row, single, Fintype.sum_prod_type, mul_ite, Finset.sum_ite_irrel]
  simp only [sq, hb, ← mul_assoc, expect_bipolar_sums_four Function.injective_id]
  simp only [single_dot, ite_eq_left, ite_eq_right h, add_zero, zero_mul]
  have h0 (p : I × Fin n) :
      single i q p * single i q p * single j q p * single j q p = 0 := by
    by_cases hi : i = p.1
    · subst i
      simp [single, Ne.symm h]
    simp [single,hi]
  simp [h0]

theorem expect_sample (f : Sample I n → ℝ) :
    (𝔼 ω, f ω) = 𝔼 y, 𝔼 x, f (x,y) := by
  rw [← Finset.univ_product_univ, Finset.expect_product, Finset.expect_comm]

namespace Match

variable (M : Match I S)

def read (x : I × Fin n → Bool) (t : I → Fin n → ℝ) : ℝ :=
  (∑ i ∈ M.A, row x i (t i)) / √M.r

theorem cov_read (t u : I → Fin n → ℝ) :
    (𝔼 x, M.read x t * M.read x u) =
      (∑ i ∈ M.A, t i ⬝ᵥ u i) / M.r := by
  simp only [read, div_mul_div_comm, ← Finset.expect_div, ← sq, Real.sq_sqrt (Nat.cast_nonneg _)]
  congr 1
  simp_rw [Finset.sum_mul, Finset.mul_sum, Finset.expect_sum_comm, row_two]
  simp

omit [Fintype I] [DecidableEq I] in
theorem charge_eq (ω : Sample I n) (q : Fin n → ℝ) (s : S) :
    M.charge ω q s =
      M.read ω.1 (fun i => row ω.2 (M.p s i) q • q) := by
  unfold charge read
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [row, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => by ring

theorem cov_charge (h : M.A.Nonempty) (q r : Fin n → ℝ) (s : S) :
    (𝔼 ω, M.charge ω q s * M.charge ω r s) = (q ⬝ᵥ r)^2 := by
  rw [expect_sample]
  simp only [charge_eq,cov_read, ← Finset.expect_div, Finset.expect_sum_comm,
    smul_dotProduct,dotProduct_smul, smul_eq_mul, ← mul_assoc]
  have hr : (M.A.card : ℝ) ≠ 0 := by exact_mod_cast h.card_pos.ne'
  simp [← Finset.expect_mul, row_two, dotProduct_comm r q, Match.r, hr, sq]

omit [Fintype I] [DecidableEq I] in
theorem dot_eq (ω : Sample I n) (s : S) :
      M.dot ω s = M.read ω.1 (fun i k => bipolar (ω.2 (M.p s i,k))) / √n := by
  rw [read, div_div, dot, Real.sqrt_mul (Nat.cast_nonneg _)]
  rfl

theorem dot_sq (h : M.A.Nonempty) (hn : 0 < n) (s : S) :
    (𝔼 ω : Sample I n, (M.dot ω s)^2) = 1 := by
  have hr : (M.A.card : ℝ) ≠ 0 := by exact_mod_cast h.card_pos.ne'
  rw [expect_sample]
  simp_rw [dot_eq, div_pow, Real.sq_sqrt (Nat.cast_nonneg _), ← Finset.expect_div, sq, cov_read]
  simp [dotProduct, ← sq, Match.r, hr, hn.ne']

end Match

end OAI.NumberTheory.Langlands.FundamentalCurve.Gap
