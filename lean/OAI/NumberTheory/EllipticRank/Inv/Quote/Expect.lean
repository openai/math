module

public import Mathlib.Basic.Real.Basic

public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Analysis.Convex.Combination

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Inv.Palette

open scoped BigOperators

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem abs_expect_bound [Nonempty ι] {f : ι → ℝ} {r : ℝ} (h : ∀ i, |f i| ≤ r) :
    |𝔼 i, f i| ≤ r :=
  (Finset.abs_expect_le ..).trans (Finset.expect_le Finset.univ_nonempty (fun i _ => h i))

theorem expect_prod (f : ι × κ → ℝ) :
    𝔼 p, f p = 𝔼 i, 𝔼 j, f (i,j) := by
  simpa using Finset.expect_product Finset.univ Finset.univ f

variable {X : ι → Type*} [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)] [DecidableEq ι]

/-- Can resample one coordinate. -/
theorem expect_update (f : (∀ i, X i) → ℝ) (i) :
    𝔼 x, f x = 𝔼 x, 𝔼 y, f (Function.update x i y) := by
  let e (p : (∀ i, X i) × X i) := (Function.update p.1 i p.2, p.1 i)
  have inv : Function.Involutive e := by intro p; simp [e]
  have h := Fintype.expect_equiv inv.toPerm (fun p => f (Function.update p.1 i p.2))
    (fun p => f p.1) (fun _ => rfl)
  simpa [expect_prod] using h.symm

theorem expect_coord (i : ι) (f : X i → ℝ) :
    (𝔼 x : ∀ i, X i, f (x i)) = 𝔼 y, f y := by
  rw [expect_update _ i]; simp

/-- Average of finite differences. -/
theorem expect_delta (n : ℕ) (f : ℕ → ℝ) :
    (n : ℝ) * (𝔼 i : Fin n, (f (i+1 : ℕ) - f i)) = f n - f 0 := by
  rw [show (n : ℝ) = (Finset.univ (α := Fin n)).card by simp,
    Finset.card_mul_expect,
    Fin.sum_univ_eq_sum_range (fun i => f (i+1) - f i),Finset.sum_range_sub]

omit [DecidableEq ι] in
theorem expect_mem [Nonempty ι] {Y : Type*} {s : Set (Y → ℝ)}
    (c : Convex ℝ s) {f : ι → Y → ℝ} (h : ∀ i, f i ∈ s) :
    (𝔼 i, f i) ∈ s := by
  have e : 𝔼 i, f i = ∑ i, (Fintype.card ι : ℝ)⁻¹ • f i := by
    ext y
    simp [Fintype.expect_eq_sum_div_card,← Finset.mul_sum,div_eq_inv_mul]
  have p : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [e]
  exact c.sum_mem (fun _ _ => inv_nonneg_of_nonneg p.le) (by simp [p.ne']) (fun i _ => h i)

end OAI.NumberTheory.EllipticRank.Inv.Palette
