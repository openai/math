module

public import OAI.Probability.Langlands.Cov.ResponseAPI
import Mathlib.Analysis.Matrix.Order
import OAI.Probability.Langlands.CovarianceDiagonalization
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Rectangular leakage compression

SR §§31,34,45. If one block selector can be synthesized from a
maximal-response row and small multiples of two other selectors,
then its deficiency is controlled by those of those two.
-/

@[expose] public section
noncomputable section

open OAI.Probability.Langlands

namespace OAI.NumberTheory.Langlands.BlochKato.SR

open Filter
open scoped Topology

open scoped _root_.Matrix ComplexOrder _root_.Matrix.Norms.Frobenius _root_.OAI.NumberTheory.Langlands.Matrix.Norms.Frobenius

variable {ι α : Type}

/-- Rows selecting a list of coordinates. -/
def sel [DecidableEq ι] (e : α → ι) : Matrix α ι ℂ :=
  (1 : Matrix ι ι ℂ).submatrix e id

lemma sel_mul [Fintype ι] [DecidableEq ι] (e : α → ι)
    {β : Type} (M : Matrix ι β ℂ) : sel e * M = M.submatrix e id := by
  simpa only [sel, Matrix.one_mul,Matrix.submatrix_id_id] using
    (Matrix.submatrix_mul 1 M e id id Function.bijective_id).symm

/-- Sum of diagonal entries on a block. -/
def ink (E : Herm ι) [Fintype α] (e : α → ι) : ℝ := ∑ i, (E.val (e i) (e i)).re

lemma ink_nonneg {E : Herm ι} (h : E.val.PosSemidef) [Fintype α] (e : α → ι) :
    0 ≤ ink E e :=
  Finset.sum_nonneg fun _ _ => (Complex.nonneg_iff.mp h.diag_nonneg).1

lemma ink_gap [DecidableEq ι] (E : Herm ι) (d : ℝ) [Fintype α] (e : α → ι) :
    ink (d • 1 - E) e = d * Fintype.card α - ink E e := by
  simp [ink,Finset.sum_sub_distrib,mul_comm]

variable [Fintype ι] [DecidableEq ι]

open scoped MatrixOrder in
private lemma factor {E : Herm ι} (h : E.val.PosSemidef) :
    ∃ X : Matrix ι ι ℂ, E.val = X * Xᴴ := by
  obtain ⟨Y,hy⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h.nonneg
  exact ⟨Yᴴ, by rw [hy, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]⟩


omit [DecidableEq ι] in
private lemma frob [Fintype α] (X : Matrix α ι ℂ) :
    ‖X‖^2 = (X * Xᴴ).trace.re := by
  rw [←real_inner_self_eq_norm_sq,Matrix.real_inner_eq_re_trace,Matrix.trace_mul_comm]

private lemma ink_sq {E : Herm ι} {X : Matrix ι ι ℂ} (h : E.val = X * Xᴴ)
    [Fintype α] (e : α → ι) : ink E e = ‖sel e * X‖^2 := by
  rw [frob,sel_mul,Matrix.trace,Complex.re_sum,ink,h]
  rfl

variable {β γ η : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype η]

/-- Synthesize the first block from a row of nonpositive compression and two
others. In a positive semidefinite deficiency matrix, that row sees
no leakage. -/
lemma pinch {E : Herm ι} {M : Matrix η ι ℂ} (h : E.val.PosSemidef)
    (c : (-(M * E.val * Mᴴ)).PosSemidef)
    {e : α → ι} {j : β → ι} {k : γ → ι}
    (Z : Matrix α η ℂ) {A : Matrix α β ℂ} {B : Matrix α γ ℂ}
    (p : sel e = Z * M + (A * sel j + B * sel k)) :
    ink E e ≤ 2 * ‖A‖^2 * ink E j + 2 * ‖B‖^2 * ink E k := by
  obtain ⟨X,x⟩ := factor h
  have o : M * X = 0 := by
    have z := (Complex.nonneg_iff.mp c.trace_nonneg).1
    rw [x,←Matrix.mul_assoc,Matrix.mul_assoc,←Matrix.conjTranspose_mul,
      Matrix.trace_neg,Complex.neg_re,←frob] at z
    exact norm_eq_zero.mp (by nlinarith)

  rw [ink_sq x,ink_sq x,ink_sq x,p,Matrix.add_mul,Matrix.mul_assoc,o,
    Matrix.mul_zero,zero_add,Matrix.add_mul,Matrix.mul_assoc,Matrix.mul_assoc]
  refine le_trans (pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le ..).trans
    (add_le_add (A.frobenius_norm_mul _) (B.frobenius_norm_mul _))) 2) ?_
  linear_combination sq_nonneg (‖A‖*‖sel j * X‖ - ‖B‖*‖sel k * X‖)

lemma pinch_one {E : Herm ι} {M : Matrix η ι ℂ} (h : E.val.PosSemidef)
    (c : (-(M * E.val * Mᴴ)).PosSemidef)
    {e : α → ι} {j : β → ι}
    (Z : Matrix α η ℂ) {A : Matrix α β ℂ}
    (p : sel e = Z * M + A * sel j) :
    ink E e ≤ 2 * ‖A‖^2 * ink E j := by
  simpa using pinch h c (e := e) (j := j) (k := j) Z (A := A) (B := 0) (by simpa using p)

end OAI.NumberTheory.Langlands.BlochKato.SR

/-!
# Tangents to a response

Derivative and signed secant estimates along the flat in a frame.
-/


namespace OAI.NumberTheory.Langlands.BlochKato.SR

open Filter
open scoped Topology

open scoped _root_.Matrix ComplexOrder _root_.Matrix.Norms.Frobenius _root_.OAI.NumberTheory.Langlands.Matrix.Norms.Frobenius

open Cov

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Analytic part of a reaction, at one frame. -/
structure Tangent (J : Point ι → ℝ) (d : ℝ) (F : Frame ι) (W : Herm ι) : Prop where
  concave (x y : Point ι) : ∀ s ∈ Set.Icc (0 : ℝ) 1,
    (1-s) * J x + s * J y ≤ J (line x y s)
  grad : HasGradientAt (fun H => J (F • Cov.exp (-H))) W 0
  pos : W.val.PosSemidef
  room : (d • 1 - W).val.PosSemidef

namespace Tangent

variable {J : Point ι → ℝ} {d : ℝ} {F : Frame ι} {W : Herm ι}

lemma rate (h : Tangent J d F W) (x : ι → ℝ) :
    HasDerivAt (fun t : ℝ => J (F • diag (t • x)))
      (-(∑ i, (W.val i i).re * x i)) 0 := by
  let b (t : ℝ) := -(t • Herm.diag x)
  have db : HasDerivAt b (-Herm.diag x) 0 := by
    simpa only [one_smul] using!
      ((hasDerivAt_id' (0:ℝ)).smul_const (Herm.diag x)).neg
  have f := h.grad.hasFDerivAt
  rw [show (0 : Herm ι) = b 0 by simp [b]] at f
  have a := f.comp_hasDerivAt _ db
  simpa [Function.comp_def,b,Herm.smul_diag,Herm.inner_eq_trace,Matrix.trace] using a

lemma secant (h : Tangent J d F W) (x : ι → ℝ) :
    J (F • diag x) - J (F • (1 : Point ι)) ≤
      -(∑ i, (W.val i i).re * x i) := by
  apply ge_of_tendsto
    ((h.rate x).tendsto_slope.mono_left (nhdsGT_le_nhdsNE _))
  filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
  rw [slope_def_field,sub_zero,zero_smul,diag_zero,le_div_iff₀ ht.1]
  have e := h.concave (F • diag 0) (F • diag x) t ⟨ht.1.le,ht.2⟩
  rw [line_smul,line_diag,sub_zero,zero_add,diag_zero] at e
  linear_combination e


variable {α : Type} [Fintype α]

lemma gain_nonneg (h : Tangent J d F W) (e : α → ι) :
    0 ≤ ink W e :=
  ink_nonneg h.pos e

lemma gain_le (h : Tangent J d F W) (e : α → ι) :
    ink W e ≤ d * Fintype.card α := by
  rw [←sub_nonneg, ←ink_gap]
  exact ink_nonneg h.room e

lemma shift (h : Tangent J d F W) (x : ι → ℝ) :
    J (F • diag x) - J (F • (1 : Point ι)) + d * ∑ i, x i ≤
      ∑ i, (d - (W.val i i).re) * x i := by
  simp only [sub_mul,Finset.sum_sub_distrib,←Finset.mul_sum]
  linarith [h.secant x]

lemma spar (h : Tangent J d F W) (g : Point ι → ℝ) (x : ι → ℝ)
    (lip : Lip (d * √(∑ i, x i ^ 2)) (J - g))
    {u : ℝ} (hu : 0 ≤ u) :
    g (F • diag (u • x)) - g (F • (1 : Point ι)) +
      u * d * ((∑ i, x i) - (∑ i, x i ^ 2)) ≤
      u * ∑ i, (d - (W.val i i).re) * x i := by
  have m : dist (F • (1 : Point ι)) (F • diag (u • x)) =
      u * √(∑ i, x i ^ 2) := by
    rw [Cov.dist_smul,←diag_zero]
    have k : 0 ≤ (∑ i, x i ^ 2) := by positivity
    rw [←sq_eq_sq₀ (Point.dist_nonneg ..) (mul_nonneg hu (Real.sqrt_nonneg _)),
      dist_diag_sq,mul_pow,Real.sq_sqrt k]
    simp [mul_pow,Finset.mul_sum]
  have a := (abs_le.mp (lip (F • (1 : Point ι)) (F • diag (u • x)))).1
  rw [m,Pi.sub_apply,Pi.sub_apply] at a
  have b := h.shift (u • x)
  simp only [Pi.smul_apply,smul_eq_mul,mul_left_comm _ u,←Finset.mul_sum] at b
  have e := Real.sq_sqrt (show 0 ≤ (∑ i, x i ^ 2) by positivity)
  linear_combination a + b + d*u*e

end Tangent
end OAI.NumberTheory.Langlands.BlochKato.SR
