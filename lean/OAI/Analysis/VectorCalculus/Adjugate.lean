module

public import OAI.Analysis.VectorCalculus.MatrixIdentities
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
import OAI.LinearAlgebra.CrossProduct.Adjugate
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.WithLp

/-!
# Adjugate calculations

Jacobi's formula. In dimension three: transport of cross products,
quadratic representation `adjug₃CLM`, expansion at the identity.
-/

open OAI.Analysis.NormEstimates OAI.LinearAlgebra.CrossProduct

namespace OAI.Analysis

@[expose] public noncomputable section

namespace VectorCalculus
open scoped FastVector FastNormed

variable {n : ℕ} {𝕜 : Type} [RCLike 𝕜] {k : WithTop ℕ∞}

/-! ## Calculus of the determinant -/

theorem contDiff_det : ContDiff 𝕜 k (fun A : Mat n n 𝕜 => A.det) := by
  simp_rw [det_eq, Matrix.det_apply', matEquiv_symm_apply]
  refine ContDiff.sum fun σ _ => contDiff_const.mul (contDiff_prod fun i _ => ?_)
  exact (mentryCLM 𝕜 (σ i) i).contDiff

local notation "Det" => (ContinuousLinearMap.det : Mat n n 𝕜 → 𝕜)

theorem differentiable_det : Differentiable 𝕜 Det := contDiff_det.differentiable one_ne_zero

theorem fderiv_det_col (A : Mat n n 𝕜) (i : Fin n) (v : V n 𝕜) :
    fderiv 𝕜 Det A (outer v (unitVec i)) = adjug A v i := by
  apply ((differentiable_det A).hasFDerivAt.hasLineDerivAt _).unique
  unfold HasLineDerivAt
  simp_rw [det_add_col]
  simpa using (((hasDerivAt_id' (0 : 𝕜)).mul_const (adjug A v i)).const_add A.det)

theorem fderiv_det (A B : Mat n n 𝕜) :
    fderiv 𝕜 Det A B = mtrace (adjug A * B) := by
  conv_lhs => rw [← sum_outer B]
  simp_rw [map_sum, fderiv_det_col]
  rfl

theorem fderiv_det_mul (A B : Mat n n 𝕜) :
    fderiv 𝕜 Det A (B * A) = mtrace B * A.det := by
  rw [fderiv_det, ← mul_assoc, mtrace_mul, ← mul_assoc, mul_adjug, smul_mul_assoc,
    one_mul, mul_comm]
  exact (mtraceCLM 𝕜).map_smul _ _

variable {A : ℝ → Mat n n 𝕜} {A' B : Mat n n 𝕜} {s : Set ℝ} {x : ℝ}

theorem hasDerivWithinAt_det (h : HasDerivWithinAt A A' s x) :
    HasDerivWithinAt (fun y => (A y).det) (mtrace (adjug (A x) * A')) s x := by
  rw [← fderiv_det]
  exact ((differentiable_det _).hasFDerivAt.restrictScalars ℝ).comp_hasDerivWithinAt x h

theorem hasDerivWithinAt_det_mul (h : HasDerivWithinAt A (B * A x) s x) :
    HasDerivWithinAt (fun y => (A y).det) (mtrace B * (A x).det) s x := by
  rw [← fderiv_det_mul, fderiv_det]
  exact hasDerivWithinAt_det h

theorem contDiff_adjug : ContDiff 𝕜 k (adjug : Mat n n 𝕜 → Mat n n 𝕜) := by
  have h : ContDiff 𝕜 k (fderiv 𝕜 Det) := contDiff_det.fderiv_right le_rfl
  refine contDiff_clm_apply_iff.mpr fun v => (contDiff_piLp 2).mpr fun i => ?_
  simp_rw [← fderiv_det_col]
  exact h.clm_apply contDiff_const

theorem contDiff_cof : ContDiff 𝕜 k (cof : Mat n n 𝕜 → Mat n n 𝕜) :=
  (transpCLM 𝕜).contDiff.comp contDiff_adjug

theorem contDiffAt_inverse {A : Mat n n 𝕜} (h : A.det ≠ 0) :
    ContDiffAt 𝕜 k ContinuousLinearMap.inverse A :=
  (mat_isInvertible.mpr h).contDiffAt_map_inverse

/-! ## Cross products -/

theorem adjug_unitVec (A : Mat 3 3 𝕜) (i : Fin 3) :
    adjug A (unitVec i) =
      cross (transp A (unitVec (i + 1))) (transp A (unitVec (i + 2))) := by
  ext j
  rw [cross_apply_fin]
  simp_rw [← mentry.eq_1, mentry_transp]
  rw [adjug, mentry_matEquiv, adjugate_entry]
  rfl

theorem cof_unitVec (A : Mat 3 3 𝕜) (i : Fin 3) :
    cof A (unitVec i) = cross (A (unitVec (i + 1))) (A (unitVec (i + 2))) := by
  rw [cof, ← adjug_transp, adjug_unitVec, transp_transp]

theorem cof_cross (A : Mat 3 3 𝕜) (u v : V 3 𝕜) :
    cof A (cross u v) = cross (A u) (A v) := by
  apply WithLp.ofLp_injective 2
  simp [cof, ← adjug_transp, ofLp_cross, ofLp_mat_apply, CrossMatrix.cross_mulVec]

theorem adjug_cross (A : Mat 3 3 𝕜) (u v : V 3 𝕜) :
    adjug A (cross u v) = cross (transp A u) (transp A v) := by
  simpa [cof, adjug_transp] using cof_cross (transp A) u v

theorem triple_mat (A : Mat 3 3 𝕜) (u v w : V 3 𝕜) :
    dot (cross (A u) (A v)) (A w) = A.det * dot (cross u v) w := by
  rw [← cof_cross, cof, dot_transp, ← mul_apply_eq_comp, adjug_mul_self]
  simp [dot_smul_right]

theorem mat_det_eq (A : Mat 3 3 𝕜) :
    A.det = dot (cross (A (unitVec 0)) (A (unitVec 1))) (A (unitVec 2)) := by
  rw [triple_mat, triple_unitVec, mul_one]

theorem mat_det_le (A : Mat 3 3) : |A.det| ≤ ‖A‖ ^ 3 := by
  rw [mat_det_eq, pow_succ, sq, ← Real.norm_eq_abs]
  apply (norm_dot_le ..).trans
  refine mul_le_mul ((norm_cross_le ..).trans ?_) (norm_column_le ..) (norm_nonneg _) (by positivity)
  exact mul_le_mul (norm_column_le ..) (norm_column_le ..) (norm_nonneg _) (norm_nonneg _)

theorem transp_cross_left (A : Mat 3 3 𝕜) (x y : V 3 𝕜) :
    transp A (cross (A x) y) = cross x (adjug A y) := by
  ext i
  rw [← dot_unitVec_right, dot_transp, dot_comm, dot_cross, dot_cross, ← cof_cross,
    cof, dot_comm, dot_transp, dot_comm, dot_cross, dot_comm, dot_unitVec_right]

theorem transp_cross_right (A : Mat 3 3 𝕜) (x y : V 3 𝕜) :
    transp A (cross x (A y)) = cross (adjug A x) y := by
  rw [cross_skew, map_neg, transp_cross_left, ← cross_skew]

/-- For the Lie derivative of a cross product. -/
lemma cross_trace (A : Mat 3 3) (u v : R3) :
    transp A (cross u v) + (cross u (A v) + cross (A u) v) =
      mtrace A • cross u v := by
  rw [add_comm (cross ..)]
  apply WithLp.ofLp_injective 2
  simp [ofLp_cross, ofLp_mat_apply, CrossMatrix.cross_trace, mtrace_eq]

/-! ## Representation by a bilinear map -/

/-- Bilinearization by columns; not symmetric. -/
def adjug₃CLM (𝕜 : Type) [RCLike 𝕜] :
    Mat 3 3 𝕜 →L[𝕜] Mat 3 3 𝕜 →L[𝕜] Mat 3 3 𝕜 := by
  refine bilToCLM (LinearMap.mk₂ 𝕜 (fun A B => matOf fun i j =>
    cross (transp A (unitVec (j + 1))) (transp B (unitVec (j + 2))) i) ?_ ?_ ?_ ?_)
  all_goals intros; apply mat_ext
  · simp [transp_add, cross_add_left]
  · simp [transp_smul, cross_smul_left]
  · simp [transp_add, cross_add_right]
  · simp [transp_smul, cross_smul_right]

theorem adjug₃CLM_unitVec (A B : Mat 3 3 𝕜) (i : Fin 3) :
    adjug₃CLM 𝕜 A B (unitVec i) =
      cross (transp A (unitVec (i + 1))) (transp B (unitVec (i + 2))) := by
  ext j
  exact mentry_matOf (fun k l => cross (transp A (unitVec (l + 1)))
    (transp B (unitVec (l + 2))) k) j i

@[simp] theorem adjug₃CLM_self (A : Mat 3 3 𝕜) : adjug₃CLM 𝕜 A A = adjug A := by
  apply mat_ext
  simp [mentry, adjug₃CLM_unitVec, adjug_unitVec]

theorem norm_adjug₃CLM_le : ‖adjug₃CLM 𝕜‖ ≤ 3 := by
  apply ContinuousLinearMap.opNorm_le_bound₂ _ (by norm_num)
  intro A B
  have h (A : Mat 3 3 𝕜) (i) : ‖transp A (unitVec i)‖ ≤ ‖A‖ :=
    (norm_column_le ..).trans_eq (norm_transp _)
  rw [mul_assoc, ← Nat.cast_ofNat (R := ℝ)]
  apply norm_clm_le; intro i; rw [adjug₃CLM_unitVec]
  exact (norm_cross_le ..).trans (mul_le_mul (h _ _) (h _ _) (norm_nonneg _) (norm_nonneg _))

theorem adjug_sub_adjug (A B : Mat 3 3 𝕜) :
    adjug A - adjug B = adjug₃CLM 𝕜 B (A - B) + adjug₃CLM 𝕜 (A - B) A := by
  rw [map_sub, map_sub, sub_apply, adjug₃CLM_self, adjug₃CLM_self, add_comm,
    sub_add_sub_cancel]

theorem norm_adjug₃CLM_apply_le (A B : Mat 3 3 𝕜) :
    ‖adjug₃CLM 𝕜 A B‖ ≤ 3 * ‖A‖ * ‖B‖ :=
  ContinuousLinearMap.le_of_opNorm_le _ ((adjug₃CLM 𝕜).le_of_opNorm_le norm_adjug₃CLM_le A) B

theorem norm_adjug₃_le (A : Mat 3 3 𝕜) : ‖adjug A‖ ≤ 3 * ‖A‖ ^ 2 := by
  rw [← adjug₃CLM_self, sq, ← mul_assoc]
  exact norm_adjug₃CLM_apply_le A A

theorem norm_inverse₃_le (A : Mat 3 3 𝕜) :
    ‖A.inverse‖ ≤ ‖A.det⁻¹‖ * (3 * ‖A‖ ^ 2) := by
  rw [inverse_eq_adjug, norm_smul]
  exact mul_le_mul_of_nonneg_left (norm_adjug₃_le _) (norm_nonneg _)

theorem norm_adjug₃_sub_le (A B : Mat 3 3 𝕜) :
    ‖adjug A - adjug B‖ ≤ 3 * ‖B‖ * ‖A - B‖ + 3 * ‖A - B‖ * ‖A‖ := by
  rw [adjug_sub_adjug]
  exact (norm_add_le ..).trans
    (add_le_add (norm_adjug₃CLM_apply_le ..) (norm_adjug₃CLM_apply_le ..))

/-! ## The adjugate near the identity -/

/-- Linear part at identity, in the case needed here. -/
abbrev linAdj := lieTwoCoeff 3 ℝ

theorem linAdj_eq (m : Mat 3 3) : linAdj m = mtrace m • (1 : Mat 3 3) - m := rfl

theorem linAdj_add (x : Mat 3 3) : linAdj x + adjug x = adjug (1 + x) - 1 := by
  apply matEquiv.symm.injective
  simp [linAdj_eq, mtrace_eq, CrossMatrix.adjugate_one_add, add_assoc]

theorem linAdj_norm : ‖linAdj‖ ≤ 6 := by
  refine linAdj.opNorm_le_bound (by norm_num) fun x => ?_
  rw [linAdj_eq]
  refine (norm_sub_le ..).trans ?_
  rw [norm_smul, norm_one, mul_one]
  have h := norm_mtrace_le x
  push_cast at h
  linarith [norm_nonneg x]

end VectorCalculus

end

end OAI.Analysis
