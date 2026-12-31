module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.GramBasic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# Log volume, sums and products
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep

open Filter
open scoped BigOperators Matrix Classical Topology
set_option autoImplicit false

open Matrix
open scoped Kronecker

variable {m n p q : Type} [Fintype m] [Fintype n] [Fintype p] [Fintype q]

lemma logGram_block {A : Matrix m n ℂ} {B : Matrix p q ℂ} (ha : Wide A) (hb : Wide B) :
    logGram (fromBlocks A 0 0 B) = logGram A + logGram B := by
  rw [logGram_eq, logGram_eq, logGram_eq, fromBlocks_conjTranspose, fromBlocks_multiply]
  simp only [conjTranspose_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
  rw [det_fromBlocks_zero₂₁, norm_mul, Real.log_mul, add_div]
  · exact norm_ne_zero_iff.mpr ha.gram.det_ne
  · exact norm_ne_zero_iff.mpr hb.gram.det_ne

lemma Wide.kronecker {k : Type} [Field k] {A : Matrix m n k} {B : Matrix p q k}
    (ha : Wide A) (hb : Wide B) : Wide (A ⊗ₖ B) := by
  obtain ⟨C, hC⟩ := ha.split
  obtain ⟨D, hD⟩ := hb.split
  apply of_split (B := C ⊗ₖ D)
  rw [← mul_kronecker_mul, hC, hD, one_kronecker_one]

lemma logGram_kronecker {A : Matrix m n ℂ} {B : Matrix p q ℂ} (ha : Wide A) (hb : Wide B) :
    logGram (A ⊗ₖ B) = Fintype.card p * logGram A + Fintype.card m * logGram B := by
  rw [logGram_eq, logGram_eq, logGram_eq, conjTranspose_kronecker, ← mul_kronecker_mul,
    det_kronecker, norm_mul, norm_pow, norm_pow, Real.log_mul, Real.log_pow, Real.log_pow]
  · ring
  · exact pow_ne_zero _ (norm_ne_zero_iff.mpr ha.gram.det_ne)
  · exact pow_ne_zero _ (norm_ne_zero_iff.mpr hb.gram.det_ne)

omit [Fintype m] [Fintype n] [Fintype p] in
lemma conjTranspose_fromCols (A : Matrix m n ℂ) (B : Matrix m p ℂ) :
    (A.fromCols B)ᴴ = fromRows Aᴴ Bᴴ := by
  ext (i|j) k <;> rfl

omit [Fintype m] [Fintype n] [Fintype p] in
lemma conjTranspose_fromRows (A : Matrix m n ℂ) (B : Matrix p n ℂ) :
    (A.fromRows B)ᴴ = fromCols Aᴴ Bᴴ := by
  ext k (i|j) <;> rfl

lemma wide_graph {k : Type} [Field k] [DecidableEq m] (A : Matrix m n k) :
    Wide (A.fromCols (1 : Matrix m m _)) :=
  .of_split (B := fromRows 0 1) (by rw [fromCols_mul_fromRows]; simp)

lemma logGram_graph [DecidableEq m] [DecidableEq n] (A : Matrix m n ℂ) :
    logGram (A.fromCols (1 : Matrix m m _)) = logGram (Aᴴ.fromCols (1 : Matrix n n _)) := by
  simp only [logGram_eq, conjTranspose_fromCols, conjTranspose_one,
    conjTranspose_conjTranspose, fromCols_mul_fromRows, mul_one]
  rw [add_comm _ 1, add_comm _ (1 : Matrix n n ℂ), det_one_add_mul_comm]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep
