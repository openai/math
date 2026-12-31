module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.GramBlock
public import Mathlib.Analysis.Matrix.PosDef

/-!
# Hadamard–Fischer inequality for log row volumes
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep

open Filter
open scoped BigOperators Matrix Classical Topology
set_option autoImplicit false

open Matrix
open scoped ComplexOrder

variable {m n p q : Type} [Fintype m] [Fintype n] [Fintype p] [Fintype q]

lemma det_add_one_ge [DecidableEq m] {A : Matrix m m ℂ} (ha : A.PosSemidef) :
    1 ≤ ‖(1 + A).det‖ := by
  have he : ‖A.charpoly.eval (-1)‖ = ‖(1 + A).det‖ := by
    rw [eval_charpoly, map_neg, map_one, show (-1 : Matrix m m ℂ) - A = -(1 + A) by abel]
    rw [det_neg]
    simp
  rw [← he, ha.isHermitian.charpoly_eq, Polynomial.eval_prod, norm_prod]
  apply Finset.one_le_prod₀
  intro i _
  rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  have := ha.eigenvalues_nonneg i
  apply le_trans _ (Complex.abs_re_le_norm _)
  simp
  grind

lemma logGram_add_rows {A : Matrix m n ℂ} {B : Matrix p n ℂ}
    (h : Wide (A.fromRows B)) (T : Matrix p m ℂ) :
    Wide (A.fromRows (T * A + B)) ∧ logGram (A.fromRows (T * A + B)) = logGram (A.fromRows B) := by
  let L : Matrix (m ⊕ p) (m ⊕ p) ℂ := fromBlocks 1 0 T 1
  have hd : L.det = 1 := by simp [L]
  have hw : Wide L := by rw [Wide.square', hd]; exact one_ne_zero
  have he : L * A.fromRows B = A.fromRows (T * A + B) := by
    simp [L, fromBlocks_mul_fromRows]
  rw [← he]
  refine ⟨hw.mul h, ?_⟩
  rw [logGram_mul hw h, logGram_square, hd, norm_one, Real.log_one, zero_add]

omit [Fintype m] [Fintype n] [Fintype p] in
lemma Wide.top {k : Type} [Field k] {A : Matrix m n k} {B : Matrix p n k}
    (h : Wide (A.fromRows B)) : Wide A := h.subrows (f := Sum.inl) Sum.inl_injective

omit [Fintype m] [Fintype n] [Fintype p] in
lemma Wide.bottom {k : Type} [Field k] {A : Matrix m n k} {B : Matrix p n k}
    (h : Wide (A.fromRows B)) : Wide B := h.subrows (f := Sum.inr) Sum.inr_injective

lemma logGram_residual {A : Matrix m n ℂ} {B : Matrix p n ℂ}
    (h : Wide (A.fromRows B)) :
    ∃ T : Matrix p m ℂ,
      Wide (T * A + B) ∧ (T * A + B) * Aᴴ = 0 ∧
      logGram (A.fromRows B) = logGram A + logGram (T * A + B) := by
  have hw := h.top
  obtain ⟨D, hd⟩ := hw.gram.split
  let T := -(B * Aᴴ * D)
  have hr : (T * A + B) * Aᴴ = 0 := by
    unfold T
    rw [Matrix.add_mul, Matrix.mul_assoc, Matrix.neg_mul, Matrix.mul_assoc,
      (mul_eq_one_comm ..).mp hd, Matrix.mul_one, neg_add_cancel]
  obtain ⟨h', e⟩ := logGram_add_rows h T
  refine ⟨T, h'.bottom, hr, ?_⟩
  rw [← e, logGram_eq, logGram_eq, logGram_eq, conjTranspose_fromRows,
    fromRows_mul_fromCols, hr, det_fromBlocks_zero₂₁, norm_mul, Real.log_mul, add_div]
  · exact norm_ne_zero_iff.mpr hw.gram.det_ne
  · exact norm_ne_zero_iff.mpr h'.bottom.gram.det_ne

lemma logGram_le_add {R U : Matrix m n ℂ} (hr : Wide R) (h : R * Uᴴ = 0) :
    logGram R ≤ logGram (R + U) := by
  have h' : U * Rᴴ = 0 := by simpa using congrArg conjTranspose h
  have he : (R + U) * (R + U)ᴴ = R * Rᴴ + U * Uᴴ := by
    simp [Matrix.mul_add, Matrix.add_mul, h, h']
  rw [logGram_eq, logGram_eq, he]
  gcongr
  · exact norm_pos_iff.mpr hr.gram.det_ne
  rw [det_add_mul _ _ (isUnit_iff_ne_zero.mpr hr.gram.det_ne), norm_mul]
  exact le_mul_of_one_le_right (norm_nonneg _) (det_add_one_ge
    ((posSemidef_self_mul_conjTranspose R).inv.conjTranspose_mul_mul_same U))

lemma logGram_pair_le {A : Matrix m n ℂ} {B : Matrix p n ℂ} (h : Wide (A.fromRows B)) :
    logGram (A.fromRows B) ≤ logGram A + logGram B := by
  obtain ⟨T, hw, hT, e⟩ := logGram_residual h
  rw [e, add_le_add_iff_left]
  have h' : (T * A + B) * (-(T * A))ᴴ = 0 := by
    rw [conjTranspose_neg, conjTranspose_mul, Matrix.mul_neg, ← Matrix.mul_assoc,
      hT, Matrix.zero_mul, neg_zero]
  simpa using logGram_le_add hw h'

lemma logGram_submod {A : Matrix m n ℂ} {B : Matrix p n ℂ} {C : Matrix q n ℂ}
    (h : Wide ((A.fromRows B).fromRows C)) (h' : Wide (A.fromRows C)) :
    logGram ((A.fromRows B).fromRows C) + logGram A ≤
    logGram (A.fromRows B) + logGram (A.fromRows C) := by
  obtain ⟨T, _, _, e⟩ := logGram_residual h'
  obtain ⟨hw, e'⟩ := logGram_add_rows h (T.fromCols 0)
  rw [fromCols_mul_fromRows, Matrix.zero_mul, add_zero] at hw e'
  rw [← e', e, add_comm (logGram A), ← add_assoc, add_le_add_iff_right]
  exact logGram_pair_le hw

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep
