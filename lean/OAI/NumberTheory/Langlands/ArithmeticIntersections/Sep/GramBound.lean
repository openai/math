module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.GramBasic
public import OAI.LinearAlgebra.Langlands.QR

/-!
# Bounds on log row volume
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep

open LinearAlgebra.Langlands

open Filter
open scoped BigOperators Matrix Classical Topology
set_option autoImplicit false

open Matrix

variable {m n p : Type}

lemma norm_mul_entry_le [Fintype n] {A : Matrix m n ℂ} {B : Matrix n p ℂ}
    {x y : ℝ} (hx : ∀ i j, ‖A i j‖ ≤ x) (hy : ∀ i j, ‖B i j‖ ≤ y) (i j) :
    ‖(A * B) i j‖ ≤ Fintype.card n * (x * y) := by
  have h k : ‖A i k * B k j‖ ≤ x * y := by
    rw [norm_mul]
    exact mul_le_mul (hx ..) (hy ..) (norm_nonneg _) ((norm_nonneg _).trans (hx i k))
  simpa [mul_apply] using norm_sum_le_of_le Finset.univ (fun k _ ↦ h k)

lemma norm_entry_le_one [Fintype n] [DecidableEq m]
    {Q : Matrix m n ℂ} (h : Q * Qᴴ = 1) (i j) :
    ‖Q i j‖ ≤ 1 := by
  have hsum : ∑ k, ‖Q i k‖ ^ 2 = 1 := by
    apply Complex.ofReal_injective
    simpa [mul_apply, Complex.mul_conj, ← Complex.sq_norm]
      using congrArg (fun M : Matrix m m ℂ ↦ M i i) h
  have hj : ‖Q i j‖ ^ 2 ≤ 1 := hsum ▸ Finset.single_le_sum
    (fun k _ ↦ sq_nonneg ‖Q i k‖) (Finset.mem_univ j)
  nlinarith

variable [Fintype m] [Fintype n]

lemma logGram_le [Nonempty n] {A : Matrix m n ℂ} (ha : Wide A)
    {x : ℝ} (hx : ∀ i j, ‖A i j‖ ≤ Real.exp x) :
    logGram A ≤ Fintype.card m * (Real.log (Fintype.card n) + x) := by
  let := LinearOrder.lift' _ (Fintype.equivFin m).injective
  obtain ⟨L, Q, hA, hl, hlu, hq⟩ := exists_RowQR ha.li
  have hlw := Wide.square.mpr hlu
  rw [hA, logGram_mul hlw (Wide.of_split hq), logGram_coisometry hq, add_zero, logGram_square]
  have hc : 0 < (Fintype.card n : ℝ) := by positivity
  rw [← Real.log_exp x, ← Real.log_mul hc.ne' (Real.exp_pos _).ne', ← Real.log_pow]
  apply Real.log_le_log (norm_pos_iff.mpr hlw.det_ne)
  rw [det_of_isLowerTriangular L hl, norm_prod, ← @Finset.card_univ m, ← Finset.prod_const]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) (fun i _ ↦ ?_)
  rw [show L = A * Qᴴ from by rw [hA, Matrix.mul_assoc, hq, mul_one]]
  have hqh i j : ‖Qᴴ i j‖ ≤ 1 := by simpa using norm_entry_le_one hq j i
  simpa using norm_mul_entry_le hx hqh i i

lemma logGram_mul_le [Nonempty n] [Fintype p] [Nonempty p]
    {A : Matrix m n ℂ} {B : Matrix n p ℂ} (hab : Wide (A * B))
    {x : ℝ} (hx : ∀ i j, ‖B i j‖ ≤ Real.exp x) :
    logGram (A * B) ≤ logGram A +
      Fintype.card m * (Real.log (Fintype.card p) + (Real.log (Fintype.card n) + x)) := by
  let := LinearOrder.lift' _ (Fintype.equivFin m).injective
  obtain ⟨L, Q, hA, _, hlu, hq⟩ := exists_RowQR hab.left.li
  have hl := Wide.square.mpr hlu
  rw [hA, Matrix.mul_assoc] at hab ⊢
  rw [logGram_mul hl hab.right, logGram_mul hl (Wide.of_split hq), logGram_coisometry hq,
    add_zero, add_le_add_iff_left]
  apply logGram_le hab.right
  intro i j
  rw [Real.exp_add, Real.exp_log (by positivity)]
  simpa using norm_mul_entry_le (norm_entry_le_one hq) hx i j

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep
