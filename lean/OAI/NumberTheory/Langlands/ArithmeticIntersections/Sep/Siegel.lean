module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Stretch.DoubleCube
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.GramBound
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Exchange
import Mathlib.NumberTheory.NumberField.House

/-!
# Stretched box argument

In row space over the number field at infinity, compress orthogonally
to square coordinates adapted to an ordered row basis. If the
archimedean volume is "too small" compared to a list of increasing
radii, we find an integral vector violating a row-exchange bound.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep

open Filter
open scoped BigOperators Matrix Classical Topology
set_option autoImplicit false

open Matrix NumberField
namespace Stretch

open LinearAlgebra.Langlands

variable {m n : Type} [Fintype m] [Fintype n] [LinearOrder m]

/-- Choose square coordinates for an embedded row space, adapted to the rows of Z. -/
lemma compress {P : Matrix m n ℂ} (hp : Wide P)
    {Z : Matrix m m ℂ} (hz : Wide Z) :
    ∃ (T : Matrix m m ℂ) (Q : Matrix m n ℂ),
      Wide T ∧ logGram T = logGram P ∧ Q * Qᴴ = 1 ∧ T * Q = P ∧
      (Z * T).BlockTriangular OrderDual.toDual := by
  obtain ⟨L, Q, e, hl, _, hq⟩ := exists_RowQR (hz.mul hp).li
  let T := Z⁻¹ * L
  have hd := isUnit_iff_ne_zero.mpr hz.det_ne
  have ep : T * Q = P := by
    rw [show T = Z⁻¹ * L from rfl, Matrix.mul_assoc, ← e, ← Matrix.mul_assoc,
      nonsing_inv_mul _ hd, Matrix.one_mul]
  rw [← ep] at hp ⊢
  refine ⟨T, Q, hp.left, ?_, hq, rfl, ?_⟩
  · rw [logGram_mul hp.left hp.right, logGram_coisometry hq, add_zero]
  · unfold T
    rwa [← Matrix.mul_assoc, mul_nonsing_inv _ hd, one_mul]

variable {F : Type} [Field F] [NumberField F] [Nonempty m]
local notation "S" => F →+* ℂ

def logBasis (F : Type) [Field F] [NumberField F] : ℝ :=
  Real.log ‖(basisMatrix F).det‖ / Fintype.card (F →+* ℂ)

lemma weighted_cube (T : (S) → Matrix m m ℂ) (ht : ∀ σ, Wide (T σ))
    {r : m → ℝ} (hr : ∀ i, 0 < r i)
    (hd : (𝔼 σ, logGram (T σ)) +
      Fintype.card m * (Real.log (4 * Fintype.card m) + logBasis F) < ∑ i, Real.log (r i)) :
    ∃ y y' : m → F, (y ≠ 0 ∨ y' ≠ 0) ∧
      (∀ i, IsIntegral ℤ (y i)) ∧ (∀ i, IsIntegral ℤ (y' i)) ∧
      ∀ σ i, ‖(mix σ y y' ᵥ* T σ) i‖ ≤ r i / (2 * Fintype.card m) := by
  let d := fun i ↦ 4 * Fintype.card m / r i
  have dpos i : 0 < d i := div_pos (by positivity) (hr _)
  let D := diagonal (fun i ↦ (d i : ℂ))
  have dd : D.det ≠ 0 := by
    rw [det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr (fun i _ ↦ by exact_mod_cast (dpos i).ne')
  have dd' : logGram D =
      Fintype.card m * Real.log (4 * Fintype.card m) - ∑ i, Real.log (r i) := by
    rw [logGram_square, det_diagonal, norm_prod]
    simp_rw [Complex.norm_real, Real.norm_of_nonneg (dpos _).le]
    rw [Real.log_prod (fun i _ ↦ (dpos i).ne')]
    have eq i : Real.log (d i) = Real.log (4 * Fintype.card m) - Real.log (r i) :=
      Real.log_div (by positivity) (hr _).ne'
    simp [eq, Finset.sum_sub_distrib]
  have hd' : Fintype.card m * logBasis F +
      (𝔼 σ, Real.log ‖(T σ * D).det‖) < 0 := by
    simp_rw [← logGram_square, logGram_mul (ht _) (Wide.square'.mpr dd)]
    rw [Finset.expect_add_distrib, Fintype.expect_const, dd']
    linarith
  have hfn : 0 < (Fintype.card (S) : ℝ) := by positivity
  replace hd' := mul_neg_of_pos_of_neg hfn hd'
  rw [mul_add, Fintype.card_mul_expect, mul_left_comm, logBasis,
    mul_div_cancel₀ _ hfn.ne'] at hd'
  obtain ⟨y, y', hy, int, int', h⟩ := double_cube (fun σ ↦ T σ * D)
    (fun σ ↦ ((ht σ).mul (Wide.square'.mpr dd)).det_ne) hd'
  refine ⟨y, y', hy, int, int', fun σ i ↦ ?_⟩
  specialize h σ i
  rw [← vecMul_vecMul, vecMul_diagonal, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (dpos i).le] at h
  unfold d at h
  rw [← mul_div_assoc, div_le_iff₀ (hr _)] at h
  rw [le_div_iff₀ (by positivity)]
  linarith

lemma short_row {P : Matrix m n F} {Z : Matrix m m F} (hp : Wide P) (hz : Wide Z)
    {r : m → ℝ} (hr : ∀ i, 0 < r i) (hm : Monotone r)
    (hd : archGram P +
      Fintype.card m * (Real.log (4 * Fintype.card m) + logBasis F) < ∑ i, Real.log (r i)) :
    ∃ (y : m → F) (k : m), (∀ i, IsIntegral ℤ (y i)) ∧ (y ᵥ* Z⁻¹) k ≠ 0 ∧
      ∀ (σ : S) j, ‖σ ((y ᵥ* P) j)‖ ≤ r k / 2 := by
  choose T Q ht hg hq ep lo using fun σ : S ↦ compress (hp.map σ) (hz.map σ)
  obtain ⟨y, y', ne, int, int', h⟩ := weighted_cube T ht hr (by simpa [hg, archGram] using hd)
  let a := y ᵥ* Z⁻¹
  let a' := y' ᵥ* Z⁻¹
  have ea : a ᵥ* Z = y := by
    rw [vecMul_vecMul, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hz.det_ne), vecMul_one]
  have ea' : a' ᵥ* Z = y' := by
    rw [vecMul_vecMul, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hz.det_ne), vecMul_one]
  let s := Finset.univ.filter (fun i ↦ a i ≠ 0 ∨ a' i ≠ 0)
  have hs : s.Nonempty := by
    by_contra hs
    have zero i : a i = 0 ∧ a' i = 0 := by
      by_contra! h'
      exact hs ⟨i, by simpa [s] using or_iff_not_imp_left.mpr (by simpa using h')⟩
    have : a = 0 := funext (fun i ↦ (zero i).1)
    have : a' = 0 := funext (fun i ↦ (zero i).2)
    rw [← ea, ← ea', ‹a = 0›, this] at ne
    simp at ne
  let k := s.max' hs
  have hk : a k ≠ 0 ∨ a' k ≠ 0 := (Finset.mem_filter.mp (s.max'_mem hs)).2
  let b := r k / (2 * Fintype.card m)
  have bpos : 0 < b := div_pos (hr _) (by positivity)
  have small σ i : ‖(mix σ y y' ᵥ* T σ) i‖ ≤ b := by
    rcases le_or_gt i k with hi|hi
    · exact (h σ i).trans (div_le_div_of_nonneg_right (hm hi) (by positivity))
    suffices (mix σ y y' ᵥ* T σ) i = 0 by simpa [this] using bpos.le
    rw [← ea, ← ea', ← mix_mul, vecMul_vecMul]
    apply Finset.sum_eq_zero
    intro j _
    rcases le_or_gt j k with hj|hj
    · exact mul_eq_zero_of_right _ (lo σ (show j < i from hj.trans_lt hi))
    · have : j ∉ s := fun e ↦ hj.not_ge (s.le_max' _ e)
      simp [s] at this
      simp [mix, this]
  have both j σ : ‖mix σ (y ᵥ* P) (y' ᵥ* P) j‖ ≤ r k / 2 := by
    rw [← mix_mul, ← ep, ← vecMul_vecMul]
    have e : r k / 2 = ∑ _i : m, b := by
      have : (Fintype.card m : ℝ) ≠ 0 := by positivity
      simp only [b, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      field_simp
    rw [e]
    apply norm_sum_le_of_le
    intro i _
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (norm_entry_le_one (hq σ) i j)).trans
      (small σ i)
  rcases hk with hk|hk
  · exact ⟨y, k, int, hk, fun σ j ↦ (split_mix (both j) σ).1⟩
  · exact ⟨y', k, int', hk, fun σ j ↦ (split_mix (both j) σ).2⟩

end Stretch
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep
end
end

/-!
# Independent rows with controlled product of house norms
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep

open scoped Matrix Classical
open Matrix NumberField

set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F]
variable {m n : Type} [Fintype m] [Fintype n] [Nonempty m] [Nonempty n]

omit [Nonempty m] in
private lemma ordered (r : m → ℝ) : ∃ _ : LinearOrder m, Monotone r := by
  let f (i : m) := toLex (r i, Fintype.equivFin m i)
  have hf : Function.Injective f := by
    intro i j h
    exact (Fintype.equivFin m).injective (congrArg (Prod.snd ∘ ofLex) h)
  refine ⟨LinearOrder.lift' f hf, fun i j h ↦ ?_⟩
  change f i ≤ f j at h
  exact Prod.Lex.monotone_fst _ _ h

/-- For independent integral rows, a (full-rank) integral row transformation
produces rows whose total log house cost is bounded by the archimedean log volume
plus `m * (log m + C(F))`. -/
public theorem siegel_rows {P : Matrix m n F} (hp : Wide P)
    (hi : ∀ i j, IsIntegral ℤ (P i j)) :
    ∃ (Z : Matrix m m F) (r : m → ℝ),
      Wide Z ∧ (∀ i j, IsIntegral ℤ (Z i j)) ∧ (∀ i, 1 ≤ r i) ∧
      (∀ (σ : F →+* ℂ) i j, ‖σ ((Z * P) i j)‖ ≤ r i) ∧
      ∑ i, Real.log (r i) ≤ archGram P +
        Fintype.card m * (Real.log (4 * Fintype.card m) + Stretch.logBasis F) := by
  let R (y : m → F) :=
    Finset.univ.sup' Finset.univ_nonempty (fun z : (F →+* ℂ) × n ↦ ‖z.1 ((y ᵥ* P) z.2)‖)
  have leR y (σ : F →+* ℂ) j : ‖σ ((y ᵥ* P) j)‖ ≤ R y :=
    Finset.le_sup' (fun z : (F →+* ℂ) × n ↦ ‖z.1 ((y ᵥ* P) z.2)‖) (Finset.mem_univ (σ, j))
  have lb y (int : ∀ i, IsIntegral ℤ (y i)) (yn : y ≠ 0) : 1 ≤ R y := by
    have h : y ᵥ* P ≠ 0 := by simpa using hp.injective.ne yn
    obtain ⟨j, hj⟩ := Function.ne_iff.mp h
    let x : 𝓞 F := ⟨(y ᵥ* P) j, IsIntegral.sum _ (fun i _ ↦ (int i).mul (hi i j))⟩
    have hx : x ≠ 0 := fun e ↦ hj (congrArg Subtype.val e)
    obtain ⟨σ, hs⟩ := exists_conjugate_one_le_norm hx
    exact hs.trans (leR y σ j)
  have one i j : IsIntegral ℤ ((1 : Matrix m m F) i j) := by
    rw [Matrix.one_apply]
    split
    · exact isIntegral_one
    · exact isIntegral_zero
  obtain ⟨Z, hz, int, hex⟩ := exists_exchange (fun y ↦ ∀ i, IsIntegral ℤ (y i)) one R lb
  let r i := R (Z i)
  have hr i : 1 ≤ r i := lb _ (int i) (hz.row_ne i)
  refine ⟨Z, r, hz, int, hr, fun σ i j ↦ leR (Z i) σ j, ?_⟩
  obtain ⟨ord, hm⟩ := ordered r
  by_contra! hd
  obtain ⟨y, k, hy, hk, h⟩ :=
    Stretch.short_row hp hz (fun i ↦ zero_lt_one.trans_le (hr i)) hm hd
  have ee : (fun a b : m ↦ ord.toDecidableEq a b) =
      (fun a b ↦ Classical.propDecidable (a = b)) := Subsingleton.elim _ _
  rw [ee] at hk
  have hlt : r k < 2 * R y := hex y hy k hk
  have hle : R y ≤ r k / 2 := Finset.sup'_le _ _ (fun _ _ ↦ h _ _)
  linarith

public theorem archGram_lower {P : Matrix m n F} (hp : Wide P)
    (hi : ∀ i j, IsIntegral ℤ (P i j)) :
    0 ≤ archGram P +
      Fintype.card m * (Real.log (4 * Fintype.card m) + Stretch.logBasis F) := by
  obtain ⟨_, _, _, _, hr, _, h⟩ := siegel_rows hp hi
  exact (Finset.sum_nonneg (fun i _ ↦ Real.log_nonneg (hr i))).trans h

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep
