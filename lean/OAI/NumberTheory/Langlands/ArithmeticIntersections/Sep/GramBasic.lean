module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Gram
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Log Gram identities
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep

open Filter
open scoped BigOperators Matrix Classical Topology
set_option autoImplicit false

open Matrix

/-- Full row rank. -/
def Wide {m n k : Type} [Field k] (A : Matrix m n k) : Prop := LinearIndependent k A.row

variable {m n p q : Type}

namespace Wide
variable {k : Type} [Field k]

lemma li {A : Matrix m n k} (h : Wide A) : LinearIndependent k A.row := h

lemma subrows {A : Matrix m n k} (h : Wide A) {f : p → m} (hf : Function.Injective f) :
    Wide (A.submatrix f id) := h.li.comp _ hf

variable [Fintype m]

lemma injective {A : Matrix m n k} (h : Wide A) : Function.Injective (· ᵥ* A) :=
  vecMul_injective_iff.mpr h

lemma square [DecidableEq m] {A : Matrix m m k} : Wide A ↔ IsUnit A :=
  linearIndependent_rows_iff_isUnit

lemma square' [DecidableEq m] {A : Matrix m m k} : Wide A ↔ A.det ≠ 0 := by
  rw [square, isUnit_iff_isUnit_det, isUnit_iff_ne_zero]

lemma det_ne [DecidableEq m] {A : Matrix m m k} (h : Wide A) : A.det ≠ 0 := square'.mp h

lemma one [DecidableEq m] : Wide (1 : Matrix m m k) := square.mpr isUnit_one

variable [Fintype n]

lemma split [DecidableEq m] {A : Matrix m n k} (h : Wide A) :
    ∃ B : Matrix n m k, A * B = 1 := by
  have hi : Function.Injective (toLin' Aᵀ) := fun _ _ e =>
    h.injective (by simpa [mulVec_transpose] using e)
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective _ (LinearMap.ker_eq_bot.mpr hi)
  refine ⟨(LinearMap.toMatrix' g)ᵀ, transpose_injective ?_⟩
  apply toLin'.injective
  simpa [toLin'_mul] using hg

lemma left {A : Matrix m n k} {B : Matrix n p k} (h : Wide (A * B)) : Wide A :=
  vecMul_injective_iff.mp fun _ _ e => h.injective (by simp only [← vecMul_vecMul, e])

lemma mul {A : Matrix m n k} {B : Matrix n p k} (h : Wide A) (h' : Wide B) :
    Wide (A * B) :=
  vecMul_injective_iff.mp fun _ _ e => h.injective (h'.injective (by simpa using e))

lemma of_split [DecidableEq m] {A : Matrix m n k} {B : Matrix n m k} (h : A * B = 1) :
    Wide A :=
  left (h.symm ▸ one : Wide (A * B))

omit [Fintype n] in
lemma right {A : Matrix m m k} {B : Matrix m n k} (h : Wide (A * B)) : Wide B := by
  replace hA := left h
  obtain ⟨C, hc⟩ := hA.split
  have hCA := (mul_eq_one_comm ..).mp hc
  simpa [← Matrix.mul_assoc, hCA] using (of_split hCA).mul h

lemma map {L : Type} [Field L] {A : Matrix m n k} (h : Wide A) (f : k →+* L) :
    Wide (A.map f) := by
  obtain ⟨B, hB⟩ := h.split
  exact of_split (B := B.map f) (by rw [← Matrix.map_mul, hB, Matrix.map_one] <;> simp)

end Wide

variable [Fintype m] [Fintype n] [Fintype p] [Fintype q]

lemma wide_iff_rank {k : Type} [Field k] (A : Matrix m n k) :
    Wide A ↔ Fintype.card m = A.rank := by
  rw [rank_eq_finrank_span_row]
  exact linearIndependent_iff_card_eq_finrank_span

open scoped ComplexOrder in
lemma Wide.gram {A : Matrix m n ℂ} (h : Wide A) : Wide (A * Aᴴ) :=
  (wide_iff_rank _).mpr (by rw [rank_self_mul_conjTranspose]; exact (wide_iff_rank _).mp h)

-- explicit eq-decider avoids pitfalls
lemma logGram_eq [DecidableEq m] (A : Matrix m n ℂ) :
    logGram A = Real.log ‖(A * Aᴴ).det‖ / 2 := by
  unfold logGram
  congr 4

lemma logGram_reindex (A : Matrix m n ℂ) (e : p ≃ m) (f : q ≃ n) :
    logGram (A.submatrix e f) = logGram A := by
  simp only [logGram, conjTranspose_submatrix, submatrix_mul_equiv, det_submatrix_equiv_self]

lemma logGram_coisometry [DecidableEq m] {A : Matrix m n ℂ} (h : A * Aᴴ = 1) : logGram A = 0 := by
  simp [logGram_eq, h]

lemma logGram_square [DecidableEq m] (A : Matrix m m ℂ) :
    logGram A = Real.log ‖A.det‖ := by
  rw [logGram_eq, det_mul, det_conjTranspose, norm_mul, norm_star, ← sq, Real.log_pow]
  ring

lemma logGram_mul {A : Matrix m m ℂ} {B : Matrix m n ℂ} (ha : Wide A) (hb : Wide B) :
    logGram (A * B) = logGram A + logGram B := by
  rw [logGram_square, logGram_eq, logGram_eq, conjTranspose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc B, det_mul, det_mul, det_conjTranspose, norm_mul, norm_mul, norm_star]
  have a := norm_ne_zero_iff.mpr ha.det_ne
  have b := norm_ne_zero_iff.mpr hb.gram.det_ne
  rw [Real.log_mul a (mul_ne_zero b a), Real.log_mul b a]
  ring

lemma logGram_smul {A : Matrix m n ℂ} (ha : Wide A) {c : ℂ} (h : c ≠ 0) :
    logGram (c • A) = Fintype.card m * Real.log ‖c‖ + logGram A := by
  have hw : Wide (c • (1 : Matrix m m ℂ)) := by
    rw [Wide.square', det_smul, det_one, mul_one]
    exact pow_ne_zero _ h
  simpa [logGram_square, det_smul, Real.log_pow] using logGram_mul hw ha

lemma Wide.reindex {k : Type} [Field k] {A : Matrix m n k} (ha : Wide A)
    (e : p ≃ m) (f : q ≃ n) :
    Wide (A.submatrix e f) := by
  rw [wide_iff_rank, rank_submatrix, Fintype.card_congr e]
  exact (wide_iff_rank _).mp ha

omit [Fintype n] in
lemma Wide.smul {k : Type} [Field k] {A : Matrix m n k} (ha : Wide A) {c : k} (hc : c ≠ 0) :
    Wide (c • A) := by
  have hw : Wide (c • (1 : Matrix m m k)) := by
    rw [Wide.square', det_smul, det_one, mul_one]
    exact pow_ne_zero _ hc
  simpa using hw.mul ha

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep
