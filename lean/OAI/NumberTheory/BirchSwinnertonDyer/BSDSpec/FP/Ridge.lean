module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.FP.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.FP.Bisect
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.FP.AF.Matrix
import Mathlib.Analysis.Matrix.PosDef

/-!
# Complex least squares with ridge penalty

FP ridge regression with Gaussian-rational data or approximable data. Here it is useful
to compare to *any* complex competitor with a small penalty;
we need no conditioning assumption on the input matrix.
-/

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.FP

open Finset
open scoped ComplexConjugate

/-- Residual sum of squares plus c² times sum of squares. -/
@[expose] public def penalty (m n : ℕ) (c : ℝ) (A : ℕ → ℕ → ℂ)
    (y v : ℕ → ℂ) : ℝ :=
  (∑ i ∈ range m, ‖(∑ j ∈ range n, A i j * v j) - y i‖ ^ 2) +
    c ^ 2 * ∑ j ∈ range n, ‖v j‖ ^ 2

private def normalEq (m : ℕ) (c : ℝ) (A : ℕ → ℕ → ℂ) (j k : ℕ) : ℂ :=
  (∑ i ∈ range m, conj (A i j) * A i k) + if j = k then (c:ℂ)^2 else 0

/-- Estimated vector. -/
public def ridge (m n : ℕ) (c : ℝ) (A : ℕ → ℕ → ℂ)
    (y : ℕ → ℂ) (j : ℕ) : ℂ :=
  ∑ k ∈ range n, invN n (normalEq m c A) j k *
    ∑ i ∈ range m, conj (A i k) * y i

@[fun_prop] public theorem FE.ridgeC {α : Type} [Code α]
    {m n : α → ℕ} {c : α → ℝ} {A : α → ℕ → ℕ → ℂ}
    {y : α → ℕ → ℂ} {j : α → ℕ}
    (hm : F m) (hn : F n) (hc : FR c)
    (ha : FC (fun x : α × ℕ × ℕ => A x.1 x.2.1 x.2.2))
    (hy : FC (fun x : α × ℕ => y x.1 x.2)) (hj : F j) :
    FC (fun x => ridge (m x) (n x) (c x) (A x) (y x) (j x)) := by
  unfold ridge normalEq
  with_reducible_and_instances fun_prop

section Matrix
open Matrix

variable {M N : Type} [Fintype M] [Fintype N]

private def cost (c : ℝ) (A : Matrix M N ℂ) (y : M → ℂ) (v : N → ℂ) :=
  (∑ i, ‖(A *ᵥ v - y) i‖ ^ 2) + c ^ 2 * ∑ j, ‖v j‖ ^ 2

private theorem add_cost (u v : M → ℂ) :
    (∑ i, ‖(u + v) i‖ ^ 2) =
      (∑ i, ‖u i‖ ^ 2) + (∑ i, ‖v i‖ ^ 2) + 2 * (star v ⬝ᵥ u).re := by
  rw [dotProduct_comm, dotProduct]
  simp only [Pi.add_apply, Complex.sq_norm, Complex.normSq_add, sum_add_distrib, ← mul_sum]
  rw [show (∑ i, u i * (star v) i).re = _ from map_sum Complex.reAddGroupHom _ _]
  rfl

private theorem stationary {c : ℝ} {A : Matrix M N ℂ} {y : M → ℂ} {x : N → ℂ}
    (h : Aᴴ *ᵥ (A *ᵥ x - y) + (c ^ 2) • x = 0)
    (d : N → ℂ) :
    cost c A y x ≤ cost c A y (x + d) := by
  have e : star d ⬝ᵥ (Aᴴ *ᵥ (A *ᵥ x - y) + (c ^ 2) • x) = 0 := by rw [h, dotProduct_zero]
  rw [dotProduct_add, dotProduct_mulVec, ← star_mulVec, dotProduct_smul] at e
  have er := congrArg Complex.re e
  rw [Complex.add_re, Complex.smul_re, smul_eq_mul, Complex.zero_re] at er
  unfold cost
  rw [mulVec_add, add_sub_right_comm, add_cost, add_cost]
  have : 0 ≤ (∑ i, ‖(A *ᵥ d) i‖ ^ 2) + c ^ 2 * ∑ j, ‖d j‖ ^ 2 :=
    add_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (mul_nonneg (sq_nonneg _)
      (sum_nonneg fun _ _ => sq_nonneg _))
  linarith only [er, this]

open scoped ComplexOrder in
private theorem solves [DecidableEq N] {c : ℝ} (hc : c ≠ 0)
    (A : Matrix M N ℂ) (y : M → ℂ) (x v : N → ℂ)
    (hx : x = (Aᴴ * A + (c ^ 2) • (1 : Matrix N N ℂ))⁻¹ *ᵥ (Aᴴ *ᵥ y)) :
    cost c A y x ≤ cost c A y v := by
  let D := Aᴴ * A + (c ^ 2) • (1 : Matrix N N ℂ)
  have hD : D.PosDef := by
    rw [show D = _ from add_comm _ _]
    exact (PosDef.one.smul (sq_pos_of_ne_zero hc)).add_posSemidef
      (posSemidef_conjTranspose_mul_self A)
  have e : D *ᵥ x = Aᴴ *ᵥ y := by
    change x = D⁻¹ *ᵥ _ at hx
    rw [hx, mulVec_mulVec, mul_nonsing_inv D ((isUnit_iff_isUnit_det D).mp hD.isUnit), one_mulVec]
  rw [← add_sub_cancel x v]
  refine stationary ?_ (v - x)
  unfold D at e
  rw [add_mulVec, smul_mulVec, one_mulVec] at e
  rw [mulVec_sub, mulVec_mulVec, sub_add_eq_add_sub, e, sub_self]

end Matrix

open Matrix

private theorem regularize (m n : ℕ) (c : ℝ) (A : ℕ → ℕ → ℂ) :
    let B : Matrix (Fin m) (Fin n) ℂ := Matrix.of fun i j => A i j
    matN n (normalEq m c A) = Bᴴ * B + (c^2) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
  ext j k : 2
  simp [Matrix.mul_apply, normalEq, ← Fin.sum_univ_eq_sum_range, one_apply,
    Fin.ext_iff, Complex.real_smul]

public theorem penalty_ridge_le {m n : ℕ} {c : ℝ} (hc : c ≠ 0)
    (A : ℕ → ℕ → ℂ) (y v : ℕ → ℂ) :
    penalty m n c A y (ridge m n c A y) ≤ penalty m n c A y v := by
  let B : Matrix (Fin m) (Fin n) ℂ := Matrix.of fun i j => A i j
  let u : Fin m → ℂ := fun i => y i
  have e (z : ℕ → ℂ) :
      penalty m n c A y z = cost c B u (fun j => z j) := by
    simp only [penalty, ← Fin.sum_univ_eq_sum_range]
    rfl
  rw [e, e]
  apply solves hc
  have hB :
      Bᴴ * B + (c ^ 2) • (1 : Matrix (Fin n) (Fin n) ℂ) = matN n (normalEq m c A) :=
    (regularize m n c A).symm
  rw [hB, ← matN_invN]
  funext j
  simp only [ridge, ← Fin.sum_univ_eq_sum_range]
  rfl

/-- A sup-budget criterion. If a vector fits to tolerance b
and its entries are at most b/c in modulus, then so does the
ridge estimate with tolerance d b (d need only be a square-root
of the sum of the dimensions). -/
public theorem ridge_fits {m n : ℕ} {c b d : ℝ} {A : ℕ → ℕ → ℂ} {y v : ℕ → ℂ}
    (hc : 0 < c) (hb : 0 ≤ b) (hd : 0 ≤ d) (hd' : m + n ≤ d ^ 2)
    (hr : ∀ i < m, ‖(∑ j ∈ range n, A i j * v j) - y i‖ ≤ b)
    (hv : ∀ j < n, c * ‖v j‖ ≤ b) :
    (∀ i < m, ‖(∑ j ∈ range n, A i j * ridge m n c A y j) - y i‖ ≤ d * b) ∧
      (∀ j < n, c * ‖ridge m n c A y j‖ ≤ d * b) := by
  have e (z) : penalty m n c A y z =
      (∑ i ∈ range m, ‖(∑ j ∈ range n, A i j * z j) - y i‖ ^ 2) +
      (∑ j ∈ range n, (c * ‖z j‖) ^ 2) := by rw [penalty]; simp only [mul_pow, ← mul_sum]
  have h : penalty m n c A y (ridge m n c A y) ≤ (d * b) ^ 2 := by
    refine (penalty_ridge_le hc.ne' A y v).trans ?_
    rw [e, mul_pow]
    apply le_trans _ (mul_le_mul_of_nonneg_right hd' (sq_nonneg b))
    rw [add_mul]
    apply add_le_add
    · simpa using sum_le_sum (s := range m) (fun i hi => pow_le_pow_left₀
        (norm_nonneg _) (hr i (mem_range.mp hi)) 2)
    · simpa using sum_le_sum (s := range n) (fun j hj => pow_le_pow_left₀
        (mul_nonneg hc.le (norm_nonneg _)) (hv j (mem_range.mp hj)) 2)
  rw [e] at h
  constructor
  · intro i hi
    apply le_of_sq_le_sq _ (mul_nonneg hd hb)
    refine le_trans ?_ ((le_add_of_nonneg_right
      (sum_nonneg fun _ _ => sq_nonneg _)).trans h)
    exact single_le_sum (fun i _ => sq_nonneg ‖(∑ j ∈ range n, A i j * ridge m n c A y j) - y i‖)
      (mem_range.mpr hi)
  · intro j hj
    apply le_of_sq_le_sq _ (mul_nonneg hd hb)
    refine le_trans ?_ ((le_add_of_nonneg_left
      (sum_nonneg fun _ _ => sq_nonneg _)).trans h)
    exact single_le_sum (fun j _ => sq_nonneg (c * ‖ridge m n c A y j‖)) (mem_range.mpr hj)

open scoped ComplexOrder in
private theorem det_bound (m n : ℕ) (c : ℝ) (A : ℕ → ℕ → ℂ) :
    (c^2)^n ≤ ‖detN n (normalEq m c A)‖ := by
  let R := matN n (normalEq m c A)
  let B : Matrix (Fin m) (Fin n) ℂ := Matrix.of fun i j => A i j
  have h := posSemidef_conjTranspose_mul_self B
  have e := eval_charpoly (Bᴴ * B) (-((c^2:ℝ):ℂ))
  have hshift : scalar (Fin n) ((c^2:ℝ):ℂ) =
      (c^2) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
    ext i j; simp [scalar_apply, diagonal_apply, one_apply, Complex.real_smul]
  have hR : R = _ := regularize m n c A
  rw [h.isHermitian.charpoly_eq, Polynomial.eval_prod, map_neg, hshift,
    sub_eq_add_neg (-(c^2 • 1)) _, ← neg_add_rev, ← hR, det_neg] at e
  have e' := congrArg (‖·‖) e
  rw [norm_prod, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul] at e'
  change _ ≤ ‖R.det‖
  rw [← e', ← show (∏ _i : Fin n, c^2) = (c^2)^n from by simp]
  refine prod_le_prod₀ (fun _ _ => sq_nonneg c) (fun i _ => ?_)
  rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
    RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_neg, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs]
  exact (neg_le_abs _).trans' (by linarith only [h.eigenvalues_nonneg i])

/-- Ridge regression on approximable entries (no conditioning hypothesis
on them). Regularization parameter in FR, nonzero. -/
public theorem AF.ridgeC {α : Type} [Code α]
    {m n : α → ℕ} {c : α → ℝ} {A : α → ℕ → ℕ → ℂ}
    {y : α → ℕ → ℂ} {j : α → ℕ}
    (hm : F m) (hn : F n) (hc : FR c) (hne : ∀ x, c x ≠ 0)
    (ha : AC (fun x : α × ℕ × ℕ => A x.1 x.2.1 x.2.2))
    (hy : AC (fun x : α × ℕ => y x.1 x.2)) (hj : F j) :
    AC (fun x => ridge (m x) (n x) (c x) (A x) (y x) (j x)) := by
  have h : FR (fun x => (((c x)^2)^(n x))⁻¹) := by
    with_reducible_and_instances fun_prop
  obtain ⟨b,hb,eb⟩ := h.size
  have hA : AC (fun x : α × ℕ × ℕ =>
      normalEq (m x.1) (c x.1) (A x.1) x.2.1 x.2.2) := by
    unfold normalEq
    with_reducible_and_instances fun_prop
  have hi : AC (fun x => (detN (n x) (normalEq (m x) (c x) (A x)))⁻¹) := by
    apply AF.invC _ hb
    · intro x
      apply le_trans _ (det_bound ..)
      exact (inv_le_comm₀ (by positivity)
        (pow_pos (sq_pos_of_ne_zero (hne x)) _)).mpr ((le_abs_self _).trans (eb x))
    · exact AF.det hn hA
  unfold ridge
  apply AF.sum_range hn
  apply AF.mul
  · refine AF.invN' ?_ ?_ ?_ ?_ ?_
    · exact hn.comp .first
    · exact (hA.comp (u := fun x : (α × ℕ) × ℕ × ℕ => (x.1.1,x.2))
        ((F.first.comp F.first).pair F.second) :)
    · exact (hi.comp (β := α × ℕ) .first :)
    · exact hj.comp .first
    · exact .second
  · with_reducible_and_instances fun_prop

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.FP
