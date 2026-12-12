module

public import OAI.Analysis.MatrixConnection
public import OAI.Analysis.MatrixDerivatives
public import Mathlib.RingTheory.Derivation.Lie

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Connection of a local comparison

Differentiation, tensor operations, flatness. Work pointwise on an arbitrary
normed complex base. In our sign convention the covariant derivative on columns
is the ordinary derivative *plus* `connection`.
-/

public section

namespace OAI.Analysis.MatrixConnection

open Matrix
open scoped Matrix.Norms.Elementwise Kronecker
open OAI.Analysis OAI.NumberTheory.Transcendence.MatrixAnalytic

section calculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {n m : Type*} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
  {c : E → Matrix n n ℂ} {d : E → Matrix m m ℂ} {x : E}

lemma connection_const (C : Matrix n n ℂ) (x : E) :
    connection (fun _ => C) x = 0 := by
  apply LinearMap.ext
  intro v
  simp [connection_apply]

-- Typed wrappers to keep `fderiv` rewrites away from the (definitional,
-- but not reducible) diamond in the topology on matrices.
section

omit [DecidableEq n] [DecidableEq m]

lemma fderiv_matrix_comp_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {g : E → Matrix n m ℂ} {f : F → E} {y : F}
    (hg : DifferentiableAt ℂ g (f y)) (hf : DifferentiableAt ℂ f y) (v : F) :
    fderiv ℂ (g ∘ f) y v = fderiv ℂ g (f y) (fderiv ℂ f y v) :=
  DFunLike.congr_fun (fderiv_comp _ hg hf) v

lemma fderiv_fun_matrix_neg_apply (g : E → Matrix n m ℂ) (v : E) :
    fderiv ℂ (fun y => -g y) x v = -(fderiv ℂ g x v) :=
  DFunLike.congr_fun fderiv_fun_neg v

end

lemma connection_comp_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {f : F → E} {y : F} (hc : DifferentiableAt ℂ c (f y)) (hf : DifferentiableAt ℂ f y) (v : F) :
    connection (c ∘ f) y v = connection c (f y) (fderiv ℂ f y v) := by
  rw [connection_apply, fderiv_matrix_comp_apply hc hf, connection_apply]
  rfl

lemma connection_blocks_apply (hc : DifferentiableAt ℂ c x) (hd : DifferentiableAt ℂ d x)
    (h : IsUnit (c x)) (h' : IsUnit (d x)) (v : E) :
    connection (fun y => fromBlocks (c y) 0 0 (d y)) x v =
      fromBlocks (connection c x v) 0 0 (connection d x v) := by
  rw [connection_apply, fderiv_fun_fromBlocks_apply hc (differentiableAt_const 0)
      (differentiableAt_const 0) hd,
      inv_fromBlocks_zero₂₁_of_isUnit_iff _ _ _ (iff_of_true h h'),
      fromBlocks_multiply, fromBlocks_neg]
  simp [connection_apply]

lemma connection_kronecker_apply (hc : DifferentiableAt ℂ c x) (hd : DifferentiableAt ℂ d x)
    (h : IsUnit (c x)) (h' : IsUnit (d x)) (v : E) :
    connection (fun y => c y ⊗ₖ d y) x v =
      connection c x v ⊗ₖ (1 : Matrix m m ℂ) +
      (1 : Matrix n n ℂ) ⊗ₖ connection d x v := by
  rw [connection_apply, fderiv_fun_kronecker_apply hc hd, inv_kronecker,
      Matrix.add_mul, ← mul_kronecker_mul, ← mul_kronecker_mul,
      mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp h),
      mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp h'),
      connection_apply, connection_apply]
  rw [neg_add]
  ext
  simp

lemma connection_dual_apply (hc : DifferentiableAt ℂ c x) (h : IsUnit (c x)) (v : E) :
    connection (fun y => (c y)⁻¹ᵀ) x v = -(connection c x v)ᵀ := by
  have hu := (isUnit_iff_isUnit_det _).mp h
  rw [connection_apply, fderiv_fun_matrix_transpose_apply (hc.matrix_inv h),
      fderiv_fun_inverse_eq hc h, ← transpose_nonsing_inv _,
      nonsing_inv_nonsing_inv _ hu, ← transpose_mul, ← Matrix.mul_assoc,
      mul_nonsing_inv _ hu, Matrix.one_mul]

lemma fderiv_fun_inv_mulVec {σ : E → n → ℂ}
    (hc : DifferentiableAt ℂ c x) (h : IsUnit (c x)) (hσ : DifferentiableAt ℂ σ x) (v : E) :
    fderiv ℂ (fun y => (c y)⁻¹ *ᵥ σ y) x v =
      (c x)⁻¹ *ᵥ (fderiv ℂ σ x v + connection c x v *ᵥ σ x) := by
  rw [fderiv_fun_mulVec_apply (hc.matrix_inv h) hσ, fderiv_fun_inverse_eq hc h,
      mulVec_add, mulVec_mulVec, add_comm]

section flat

variable (hc : AnalyticAt ℂ c x) (h : IsUnit (c x))

include hc in
omit [DecidableEq n] in
private lemma analytic_dc (v : E) :
    AnalyticAt ℂ (fun y => fderiv ℂ c y v) x :=
  (ContinuousLinearMap.apply ℂ (Matrix n n ℂ) v).analyticAt _ |>.comp hc.fderiv

include hc h

lemma analytic_connection_apply (v : E) :
    AnalyticAt ℂ (fun y => connection c y v) x :=
  ((analytic_dc hc v).matrix_mul (hc.matrix_inv h)).neg

lemma fderiv_connection_apply (u v : E) :
    fderiv ℂ (fun y => connection c y v) x u =
      -(fderiv ℂ (fderiv ℂ c) x u v * (c x)⁻¹) +
        connection c x v * connection c x u := by
  have chain := DFunLike.congr_fun
    (((ContinuousLinearMap.apply ℂ (Matrix n n ℂ) v).hasFDerivAt.comp x
      hc.fderiv.differentiableAt.hasFDerivAt).fderiv) u
  change fderiv ℂ (fun y => fderiv ℂ c y v) x u = fderiv ℂ (fderiv ℂ c) x u v at chain
  simp only [connection_apply]
  rw [fderiv_fun_matrix_neg_apply,
      fderiv_fun_matrix_mul_apply (analytic_dc hc v).differentiableAt
        (hc.matrix_inv h).differentiableAt,
      chain, fderiv_fun_inverse_eq hc.differentiableAt h,
      neg_add, ← Matrix.mul_assoc, Matrix.neg_mul]
  rfl

/-- The connection is flat. -/
lemma connection_flat (u v : E) :
    fderiv ℂ (fun y => connection c y v) x u + connection c x u * connection c x v =
      fderiv ℂ (fun y => connection c y u) x v + connection c x v * connection c x u := by
  have e : fderiv ℂ (fderiv ℂ c) x u v = fderiv ℂ (fderiv ℂ c) x v u :=
    hc.contDiffAt.isSymmSndFDerivAt_of_omega.eq u v
  rw [fderiv_connection_apply hc h, fderiv_connection_apply hc h, e, add_right_comm]

end flat

end calculus

/-! ## Rules for discrepancy -/

open Filter
open scoped Topology

lemma derivation_matrix_mul {a b c : Type*} [Fintype b]
    (D : Derivation ℚ ℂ ℂ) (A : Matrix a b ℂ) (B : Matrix b c ℂ) :
    (A * B).map D = A.map D * B + A * B.map D := by
  ext
  simp [mul_apply, D.leibniz, Finset.sum_add_distrib, add_comm, mul_comm]

variable {ι κ n m : Type*} [DecidableEq n] [Fintype n]
  {c : (ι → ℂ) → Matrix n n ℂ} {x : ι → ℂ}

lemma mul_discrepancy (h : IsUnit (c x)) (D : Derivation ℚ ℂ ℂ) :
    c x * discrepancy x c D =
      (c x).map D + connection c x (D ∘ x) * c x := by
  rw [discrepancy_apply, ← Matrix.mul_assoc, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp h),
      Matrix.one_mul, connection_mul_eq_neg h, sub_eq_add_neg]

lemma discrepancy_congr {g : (ι → ℂ) → Matrix n n ℂ} (h : c =ᶠ[𝓝 x] g) :
    discrepancy x c = discrepancy x g := by
  have e : fderiv ℂ c x = fderiv ℂ g x := h.fderiv_eq
  apply LinearMap.ext
  intro D
  rw [discrepancy_apply, discrepancy_apply, e, h.eq_of_nhds]

variable [Fintype ι]

lemma discrepancy_comp_apply [Fintype κ] {y : κ → ℂ} {f : (κ → ℂ) → ι → ℂ}
    (hc : DifferentiableAt ℂ c (f y)) (hf : DifferentiableAt ℂ f y)
    (D : Derivation ℚ ℂ ℂ) (h : D ∘ f y = fderiv ℂ f y (D ∘ y)) :
    discrepancy y (c ∘ f) D = discrepancy (f y) c D := by
  rw [discrepancy_apply, discrepancy_apply, fderiv_matrix_comp_apply hc hf, h]
  rfl

lemma discrepancy_left_apply {r : (ι → ℂ) → Matrix n n ℂ}
    (hr : DifferentiableAt ℂ r x) (hc : DifferentiableAt ℂ c x) (h : IsUnit (r x))
    (D : Derivation ℚ ℂ ℂ) (hd : (r x).map D = fderiv ℂ r x (D ∘ x)) :
    discrepancy x (fun y => r y * c y) D = discrepancy x c D := by
  rw [discrepancy_apply, fderiv_fun_matrix_mul_apply hr hc,
      Matrix.mul_inv_rev, derivation_matrix_mul, hd, add_sub_add_left_eq_sub,
      ← Matrix.mul_sub, Matrix.mul_assoc, ← Matrix.mul_assoc (r x)⁻¹,
      nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp h), Matrix.one_mul, discrepancy_apply]

lemma discrepancy_blocks_apply [DecidableEq m] [Fintype m]
    {d : (ι → ℂ) → Matrix m m ℂ} (hc : DifferentiableAt ℂ c x) (hd : DifferentiableAt ℂ d x)
    (h : IsUnit (c x)) (h' : IsUnit (d x)) (D : Derivation ℚ ℂ ℂ) :
    discrepancy x (fun y => fromBlocks (c y) 0 0 (d y)) D =
      fromBlocks (discrepancy x c D) 0 0 (discrepancy x d D) := by
  have e (C : Matrix n n ℂ) (E : Matrix m m ℂ) :
      (fromBlocks (c x) 0 0 (d x)).map D - fromBlocks C 0 0 E =
        fromBlocks ((c x).map D - C) 0 0 ((d x).map D - E) := by
    ext (_ | _) (_ | _) <;> simp
  rw [discrepancy_apply, fderiv_fun_fromBlocks_apply hc (differentiableAt_const 0)
      (differentiableAt_const 0) hd,
      inv_fromBlocks_zero₂₁_of_isUnit_iff _ _ _ (iff_of_true h h')]
  simp only [fderiv_fun_const, Pi.zero_apply, _root_.zero_apply]
  rw [e, fromBlocks_multiply]
  simp [discrepancy_apply]

/-! ## Flatness gives Maurer–Cartan for discrepancy

The chain rule for the connection coefficients gives the
Maurer–Cartan formula for the discrepancy form.
-/

variable (hc : AnalyticAt ℂ c x) (h : IsUnit (c x)) [DecidableEq ι]
  (chain : ∀ (D : Derivation ℚ ℂ ℂ) (i : ι),
    (connection c x (Pi.single i 1)).map D =
      fderiv ℂ (fun y => connection c y (Pi.single i 1)) x (D ∘ x))

include hc h chain

/-- Extend the assumed chain rule from coordinate basis vectors to a
variable with velocity: it now costs an additional term `connection c x (D ∘ v)`. -/
lemma derivation_connection (D : Derivation ℚ ℂ ℂ) (v : ι → ℂ) :
    (connection c x v).map D =
      connection c x (D ∘ v) + fderiv ℂ (fun y => connection c y v) x (D ∘ x) := by
  rw [fderiv_connection_apply hc h]
  have hv : v ∈ Submodule.span ℂ (Set.range (Pi.basisFun ℂ ι)) := by
    rw [Module.Basis.span_eq]
    trivial
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨i, rfl⟩ := hv
    have e : D ∘ (Pi.single i 1 : ι → ℂ) = 0 := by
      ext j
      by_cases hji : j = i <;> simp [hji]
    rw [Pi.basisFun_apply, chain D i, e, map_zero, zero_add, fderiv_connection_apply hc h]
  | zero =>
    rw [show D ∘ (0 : ι → ℂ) = 0 from funext fun _ => map_zero D]
    simp
  | add a b _ _ ha hb =>
    rw [show D ∘ (a + b) = D ∘ a + D ∘ b from funext fun i => map_add D (a i) (b i)]
    rw [map_add, Matrix.map_add D (map_add D), ha, hb, map_add, map_add,
        Matrix.add_mul, Matrix.add_mul]
    abel
  | smul z v _ hv =>
    have e : D ∘ (z • v) = z • (D ∘ v) + (D z) • v := by
      ext i
      simp [smul_eq_mul, D.leibniz, mul_comm]
    have m (M : Matrix n n ℂ) : (z • M).map D = z • M.map D + (D z) • M := by
      ext
      simp [smul_eq_mul, D.leibniz, mul_comm]
    rw [e, map_smul, m, hv]
    simp only [smul_add, smul_neg, map_add, map_smul, smul_mul_assoc]
    abel

-- Apply two successive absolute covariant derivatives to the comparison.
-- Evaluate in one frame and then the other; we will then antisymmetrize
-- and subtract the covariant derivative along [D,E], /i.e./ relate curvature
-- in the two frames.
private lemma covariant_two (D E : Derivation ℚ ℂ ℂ) :
    c x * ((discrepancy x c E).map D + discrepancy x c D * discrepancy x c E) =
      (((c x).map E).map D + connection c x (D ∘ (E ∘ x)) * c x) +
        ((fderiv ℂ (fun y => connection c y (E ∘ x)) x (D ∘ x) +
             connection c x (D ∘ x) * connection c x (E ∘ x)) * c x +
          (connection c x (D ∘ x) * (c x).map E + connection c x (E ∘ x) * (c x).map D)) := by
  calc
    _ = (c x * discrepancy x c E).map D +
        connection c x (D ∘ x) * (c x * discrepancy x c E) := by
        rw [derivation_matrix_mul, Matrix.mul_add, ← Matrix.mul_assoc, mul_discrepancy h D,
            Matrix.add_mul, Matrix.mul_assoc]
        abel
    _ = _ := by
        rw [mul_discrepancy h, Matrix.map_add D (map_add D), derivation_matrix_mul,
            derivation_connection hc h chain]
        simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
        abel

/-- Maurer–Cartan identity on absolute field derivations for the discrepancy:
this is just flatness, since changing frame using the comparison gauges
the connection matrix into the discrepancy form. -/
lemma discrepancy_commutator (D E : Derivation ℚ ℂ ℂ) :
    discrepancy x c ⁅D, E⁆ =
      ((discrepancy x c E).map D + discrepancy x c D * discrepancy x c E) -
      ((discrepancy x c D).map E + discrepancy x c E * discrepancy x c D) := by
  apply h.mul_left_cancel
  have vx : (⁅D, E⁆ : Derivation ℚ ℂ ℂ) ∘ x = D ∘ (E ∘ x) - E ∘ (D ∘ x) :=
    funext fun _ => Derivation.commutator_apply _
  have mat : (c x).map (⁅D, E⁆ : Derivation ℚ ℂ ℂ) = ((c x).map E).map D - ((c x).map D).map E :=
    Matrix.ext fun _ _ => Derivation.commutator_apply _
  rw [mul_discrepancy h, vx, mat, map_sub, Matrix.sub_mul,
      Matrix.mul_sub, covariant_two hc h chain, covariant_two hc h chain,
      connection_flat hc h (D ∘ x), add_comm (connection c x (D ∘ x) * (c x).map E),
      add_sub_add_right_eq_sub]
  abel

end OAI.Analysis.MatrixConnection
