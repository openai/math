module

public import OAI.Analysis.VectorCalculus.Matrix
public import OAI.Analysis.VectorCalculus.Basic
import OAI.Analysis.NormEstimates.Triangle

/-! # Matrix algebra

API for `Mat`: see `mat_apply`, `mat_ext` for working with entries and
`matEquiv_symm_*` for transport to `Matrix`. Includes transpose, trace, outer product,
determinant, adjugate, inverse, diagonal matrices.
-/

open OAI.Analysis.NormEstimates OAI.Combinatorics.Fin

namespace OAI.Analysis

@[expose] public noncomputable section

namespace VectorCalculus
open scoped FastVector

variable {l m n : ℕ} {𝕜 : Type} [RCLike 𝕜]

scoped instance : FiniteDimensional ℝ (Mat m n 𝕜) :=
  FiniteDimensional.trans ℝ 𝕜 _

-- Shortcuts e.g. for rewriting with `mul_smul_comm`.
cached_instances default (Mat n n 𝕜) []
  [IsScalarTower 𝕜 (Mat n n 𝕜), SMulCommClass 𝕜 (Mat n n 𝕜)]

/-! ## Entries -/

theorem norm_mat_le (A : Mat m n 𝕜) : ‖A‖ ≤ ∑ j, ‖A (unitVec j)‖ :=
  norm_clm_le_sum A

@[simp] theorem matEquiv_symm_apply (A : Mat m n 𝕜) (i : Fin m) (j : Fin n) :
    matEquiv.symm A i j = mentry A i j := rfl

theorem ofLp_mat_apply (A : Mat m n 𝕜) (v : V n 𝕜) :
    (A v).ofLp = (matEquiv.symm A).mulVec v.ofLp := by
  change _ = (matEquiv (matEquiv.symm A) v).ofLp
  rw [LinearEquiv.apply_symm_apply]

theorem mat_apply (A : Mat m n 𝕜) (v : V n 𝕜) (i : Fin m) :
    A v i = ∑ j, mentry A i j * v j :=
  congrFun (ofLp_mat_apply A v) i

theorem mat_ext {A B : Mat m n 𝕜} (h : ∀ i j, mentry A i j = mentry B i j) :
    A = B :=
  matEquiv.symm.injective (Matrix.ext h)

def mentryCLM (𝕜 : Type) [RCLike 𝕜] (i : Fin m) (j : Fin n) :
    Mat m n 𝕜 →L[𝕜] 𝕜 :=
  (EuclideanSpace.proj i).comp (ContinuousLinearMap.apply 𝕜 _ (unitVec j))

@[simp] theorem mentryCLM_apply (i : Fin m) (j : Fin n) (A : Mat m n 𝕜) :
    mentryCLM 𝕜 i j A = mentry A i j := rfl

theorem norm_mentry_le (A : Mat m n 𝕜) (i : Fin m) (j : Fin n) :
    ‖mentry A i j‖ ≤ ‖A‖ :=
  (PiLp.norm_apply_le _ _).trans ((A.le_opNorm _).trans_eq (by simp))

@[simp] theorem mentry_zero (i : Fin m) (j : Fin n) :
    mentry (0 : Mat m n 𝕜) i j = 0 := rfl

@[simp] theorem mentry_neg (A : Mat m n 𝕜) (i : Fin m) (j : Fin n) :
    mentry (-A) i j = -mentry A i j := rfl

@[simp] theorem mentry_add (A B : Mat m n 𝕜) (i : Fin m) (j : Fin n) :
    mentry (A + B) i j = mentry A i j + mentry B i j := rfl

@[simp] theorem mentry_sub (A B : Mat m n 𝕜) (i : Fin m) (j : Fin n) :
    mentry (A - B) i j = mentry A i j - mentry B i j := rfl

@[simp] theorem mentry_smul (c : 𝕜) (A : Mat m n 𝕜) (i : Fin m) (j : Fin n) :
    mentry (c • A) i j = c * mentry A i j := rfl

theorem mentry_comp (A : Mat m n 𝕜) (B : Mat n l 𝕜) (i : Fin m) (j : Fin l) :
    mentry (A.comp B) i j = ∑ k, mentry A i k * mentry B k j :=
  mat_apply A (B _) i

theorem mentry_mul (A B : Mat n n 𝕜) (i j : Fin n) :
    mentry (A * B) i j = ∑ k, mentry A i k * mentry B k j :=
  mentry_comp A B i j

@[simp] theorem mentry_one (i j : Fin n) :
    mentry (1 : Mat n n 𝕜) i j = if i = j then 1 else 0 := unitVec_apply j i

@[simp] theorem mentry_matEquiv (A : Matrix (Fin m) (Fin n) 𝕜) (i : Fin m) (j : Fin n) :
    mentry (matEquiv A) i j = A i j := by
  rw [← matEquiv_symm_apply, LinearEquiv.symm_apply_apply]

@[simp] theorem mentry_matOf (a : Fin m → Fin n → 𝕜) (i : Fin m) (j : Fin n) :
    mentry (matOf a) i j = a i j := mentry_matEquiv _ i j

@[simp] theorem matOf_mentry (A : Mat m n 𝕜) : matOf (mentry A) = A :=
  mat_ext (mentry_matOf _)

@[simp] theorem matEquiv_symm_matOf (a : Fin m → Fin n → 𝕜) :
    matEquiv.symm (matOf a) = Matrix.of a := LinearEquiv.symm_apply_apply _ _

@[simp] theorem matEquiv_symm_comp (A : Mat m n 𝕜) (B : Mat n l 𝕜) :
    matEquiv.symm (A.comp B) = matEquiv.symm A * matEquiv.symm B :=
  Matrix.ext (mentry_comp A B)

@[simp] theorem matEquiv_symm_one :
    matEquiv.symm (1 : Mat n n 𝕜) = 1 :=
  Matrix.ext fun i j => (mentry_one i j).trans Matrix.one_apply.symm

@[simp] theorem matEquiv_symm_mul (A B : Mat n n 𝕜) :
    matEquiv.symm (A * B) = matEquiv.symm A * matEquiv.symm B :=
  matEquiv_symm_comp A B

theorem matEquiv_symm_smul (c : 𝕜) (A : Mat m n 𝕜) :
    matEquiv.symm (c • A) = c • matEquiv.symm A := rfl

/-! ## Transpose -/

@[simp] theorem mentry_transp (A : Mat m n 𝕜) (j : Fin n) (i : Fin m) :
    mentry (transp A) j i = mentry A i j := mentry_matOf _ _ _

@[simp] theorem matEquiv_symm_transp (A : Mat m n 𝕜) :
    matEquiv.symm (transp A) = (matEquiv.symm A).transpose :=
  LinearEquiv.symm_apply_apply _ _

def transpCLM (𝕜 : Type) [RCLike 𝕜] : Mat m n 𝕜 →L[𝕜] Mat n m 𝕜 :=
  LinearMap.toContinuousLinearMap {
    toFun := transp
    map_add' := by intros; apply mat_ext; simp
    map_smul' := by intros; apply mat_ext; simp }

@[simp] theorem transpCLM_apply (A : Mat m n 𝕜) : transpCLM 𝕜 A = transp A := rfl

theorem transp_zero : transp (0 : Mat m n 𝕜) = 0 := (transpCLM 𝕜).map_zero

theorem transp_add (A B : Mat m n 𝕜) : transp (A + B) = transp A + transp B :=
  (transpCLM 𝕜).map_add A B

theorem transp_smul (c : 𝕜) (A : Mat m n 𝕜) : transp (c • A) = c • transp A :=
  (transpCLM 𝕜).map_smul c A

@[simp] theorem transp_transp (A : Mat m n 𝕜) : transp (transp A) = A := by
  apply mat_ext; simp

@[simp] theorem transp_comp (A : Mat m n 𝕜) (B : Mat n l 𝕜) :
    transp (A.comp B) = (transp B).comp (transp A) := by
  apply matEquiv.symm.injective
  simp

@[simp] theorem transp_mul (A B : Mat n n 𝕜) : transp (A * B) = transp B * transp A :=
  transp_comp A B

@[simp] theorem transp_one : transp (1 : Mat n n 𝕜) = 1 := by
  apply matEquiv.symm.injective
  simp

theorem dot_transp (A : Mat m n 𝕜) (u : V m 𝕜) (v : V n 𝕜) :
    dot (transp A u) v = dot u (A v) := by
  change (transp A u).ofLp ⬝ᵥ v.ofLp = u.ofLp ⬝ᵥ (A v).ofLp
  rw [ofLp_mat_apply, ofLp_mat_apply, matEquiv_symm_transp, Matrix.mulVec_transpose,
    Matrix.dotProduct_mulVec]

private theorem norm_transp_le (A : Mat m n 𝕜) : ‖transp A‖ ≤ ‖A‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro u
  have e : dotCLM 𝕜 (transp A u) = (dotCLM 𝕜 u).comp A :=
    ContinuousLinearMap.ext (dot_transp A u)
  rw [← norm_dotCLM_apply, e, mul_comm]
  exact comp_bound (norm_dotCLM_apply u).le le_rfl

@[simp] theorem norm_transp (A : Mat m n 𝕜) : ‖transp A‖ = ‖A‖ :=
  (norm_transp_le A).antisymm (by simpa only [transp_transp] using norm_transp_le (transp A))

theorem norm_transpCLM_le : ‖transpCLM (m := m) (n := n) 𝕜‖ ≤ 1 :=
  opNorm_le_one_iff.mpr fun A => (norm_transp A).le

theorem transp_mul_of_isometry {O : Mat n n} (h : ∀ v, ‖O v‖ = ‖v‖) :
    transp O * O = 1 := by
  let T : V n →ₗᵢ[ℝ] V n := ⟨O.toLinearMap, h⟩
  refine ContinuousLinearMap.ext fun x => ?_
  ext i
  change transp O (O x) i = x i
  rw [← dot_unitVec_right, ← dot_unitVec_right x, dot_transp, dot_eq_inner, dot_eq_inner]
  exact T.inner_map_map ..

theorem transp_apply (A : Mat m n 𝕜) (v : V m 𝕜) (i : Fin n) :
    transp A v i = dot v (A (unitVec i)) := by
  rw [← dot_unitVec_right, dot_transp]

/-! ## Trace -/

def mtraceCLM (𝕜 : Type) [RCLike 𝕜] : Mat n n 𝕜 →L[𝕜] 𝕜 :=
  LinearMap.toContinuousLinearMap {
    toFun := mtrace
    map_add' := fun _ _ => Finset.sum_add_distrib
    map_smul' := fun _ _ => (Finset.mul_sum ..).symm }

@[simp] theorem mtraceCLM_apply (A : Mat n n 𝕜) : mtraceCLM 𝕜 A = mtrace A := rfl

theorem norm_mtrace_le (A : Mat n n 𝕜) : ‖mtrace A‖ ≤ n * ‖A‖ := by
  simpa [mtrace] using norm_sum_le_of_le Finset.univ (fun i _ => norm_mentry_le A i i)

theorem norm_mtraceCLM_le : ‖mtraceCLM (n := n) 𝕜‖ ≤ n :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity) norm_mtrace_le

theorem mtrace_eq (A : Mat n n 𝕜) : mtrace A = (matEquiv.symm A).trace := rfl

theorem mtrace_comp (A : Mat m n 𝕜) (B : Mat n m 𝕜) :
    mtrace (A.comp B) = mtrace (B.comp A) := by
  rw [mtrace_eq, mtrace_eq, matEquiv_symm_comp, matEquiv_symm_comp, Matrix.trace_mul_comm]

theorem mtrace_mul (A B : Mat n n 𝕜) : mtrace (A * B) = mtrace (B * A) := mtrace_comp A B

@[simp] theorem mtrace_one : mtrace (1 : Mat n n 𝕜) = n := by simp [mtrace]

@[simp] theorem mtrace_transp (A : Mat n n 𝕜) : mtrace (transp A) = mtrace A := by
  simp [mtrace]

/-- Matrix-action term of the Lie derivative on vector densities. -/
def lieTwoCoeff (d : ℕ) (𝕜 : Type) [RCLike 𝕜] : Mat d d 𝕜 →L[𝕜] Mat d d 𝕜 :=
  (mtraceCLM 𝕜).smulRight 1 - ContinuousLinearMap.id 𝕜 _

/-! ## Outer products -/

@[simp] theorem mentry_outer (u : V m 𝕜) (v : V n 𝕜) (i : Fin m) (j : Fin n) :
    mentry (outer u v) i j = u i * v j := mentry_matOf _ _ _

@[simp] theorem outer_apply (u : V m 𝕜) (v w : V n 𝕜) :
    outer u v w = dot v w • u := by
  ext i
  rw [mat_apply]
  simp_rw [mentry_outer, mul_assoc, ← Finset.mul_sum]
  simp [dot, mul_comm]

@[simp] theorem transp_outer (u : V m 𝕜) (v : V n 𝕜) :
    transp (outer u v) = outer v u := by apply mat_ext; simp [mul_comm]

@[simp] theorem mtrace_outer (u v : V n 𝕜) :
    mtrace (outer u v) = dot u v := by simp [mtrace, dot]

theorem comp_outer (A : Mat l m 𝕜) (u : V m 𝕜) (v : V n 𝕜) :
    A.comp (outer u v) = outer (A u) v := by
  apply ContinuousLinearMap.ext
  simp

theorem outer_comp (u : V m 𝕜) (v : V n 𝕜) (A : Mat n l 𝕜) :
    (outer u v).comp A = outer u (transp A v) := by
  apply ContinuousLinearMap.ext
  simp [dot_transp]

theorem sum_outer (A : Mat m n 𝕜) :
    ∑ j, outer (A (unitVec j)) (unitVec j : V n 𝕜) = A := by
  apply ContinuousLinearMap.ext
  intro v
  simp only [sum_apply, outer_apply, dot_unitVec_left]
  conv_rhs => rw [← sum_unitVec v]
  simp

theorem norm_outer (u : V m 𝕜) (v : V n 𝕜) : ‖outer u v‖ = ‖u‖ * ‖v‖ := by
  have e : outer u v = (dotCLM 𝕜 v).smulRight u :=
    ContinuousLinearMap.ext (outer_apply u v)
  rw [e, ContinuousLinearMap.norm_smulRight_apply, norm_dotCLM_apply, mul_comm]

theorem norm_outer_le (u : V m 𝕜) (v : V n 𝕜) : ‖outer u v‖ ≤ ‖u‖ * ‖v‖ :=
  (norm_outer u v).le

theorem norm_outerCLM_le : ‖outerCLM (m := m) (n := n) 𝕜‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound₂ _ zero_le_one
  intro u v
  rw [one_mul, outerCLM_apply]
  exact norm_outer_le u v

/-! ## Determinant, adjugate and inverse -/

@[simp] theorem det_matEquiv (M : Matrix (Fin n) (Fin n) 𝕜) :
    (matEquiv M).det = M.det :=
  LinearMap.det_toLin (PiLp.basisFun 2 𝕜 (Fin n)) M

theorem det_eq (A : Mat n n 𝕜) : A.det = (matEquiv.symm A).det := by
  rw [← det_matEquiv, LinearEquiv.apply_symm_apply]

@[simp] theorem mat_det_mul (A B : Mat n n 𝕜) : (A * B).det = A.det * B.det := by
  simp [det_eq]

@[simp] theorem mat_det_one : (1 : Mat n n 𝕜).det = 1 := by simp [det_eq]

theorem mat_det_smul (c : 𝕜) (A : Mat n n 𝕜) : (c • A).det = c ^ n * A.det := by
  rw [det_eq, matEquiv_symm_smul, Matrix.det_smul, Fintype.card_fin, det_eq]

@[simp] theorem det_transp (A : Mat n n 𝕜) : (transp A).det = A.det := by simp [det_eq]

@[simp] theorem matEquiv_symm_adjug (A : Mat n n 𝕜) :
    matEquiv.symm (adjug A) = (matEquiv.symm A).adjugate :=
  LinearEquiv.symm_apply_apply _ _

@[simp] theorem adjug_one : adjug (1 : Mat n n 𝕜) = 1 := by
  apply matEquiv.symm.injective
  simp

@[simp] theorem adjug_mul (A B : Mat n n 𝕜) : adjug (A * B) = adjug B * adjug A := by
  apply matEquiv.symm.injective
  simp [Matrix.adjugate_mul_distrib]

theorem adjug_smul (c : 𝕜) (A : Mat n n 𝕜) :
    adjug (c • A) = c ^ (n - 1) • adjug A := by
  apply matEquiv.symm.injective
  rw [matEquiv_symm_adjug, matEquiv_symm_smul, matEquiv_symm_smul, matEquiv_symm_adjug,
    Matrix.adjugate_smul, Fintype.card_fin]

theorem adjug_transp (A : Mat n n 𝕜) : adjug (transp A) = transp (adjug A) := by
  apply matEquiv.symm.injective
  simp [Matrix.adjugate_transpose]

theorem mul_adjug (A : Mat n n 𝕜) : A * adjug A = A.det • (1 : Mat n n 𝕜) := by
  apply matEquiv.symm.injective
  rw [matEquiv_symm_mul, matEquiv_symm_adjug, matEquiv_symm_smul, matEquiv_symm_one, det_eq,
    Matrix.mul_adjugate]

theorem adjug_mul_self (A : Mat n n 𝕜) : adjug A * A = A.det • (1 : Mat n n 𝕜) := by
  apply matEquiv.symm.injective
  rw [matEquiv_symm_mul, matEquiv_symm_adjug, matEquiv_symm_smul, matEquiv_symm_one, det_eq,
    Matrix.adjugate_mul]

theorem det_add_col (A : Mat n n 𝕜) (i : Fin n) (v : V n 𝕜) (t : 𝕜) :
    (A + t • outer v (unitVec i)).det = A.det + t * adjug A v i := by
  let M := matEquiv.symm A
  have h : matEquiv.symm (A + t • outer v (unitVec i)) =
      M.updateCol i ((fun r => M r i) + t • v.ofLp) := by
    ext r c
    by_cases hc : c = i <;> simp [M, hc]
  rw [det_eq, det_eq A, h, Matrix.det_updateCol_add, Matrix.updateCol_eq_self,
    Matrix.det_updateCol_smul, ← Matrix.cramer_apply, Matrix.cramer_eq_adjugate_mulVec]
  rfl

variable {A : Mat n n 𝕜}

theorem mat_isInvertible : A.IsInvertible ↔ A.det ≠ 0 := by
  constructor
  · intro h
    have hinv : A * A.inverse = 1 := h.self_comp_inverse
    exact left_ne_zero_of_mul (by rw [← mat_det_mul, hinv, mat_det_one]; exact one_ne_zero)
  · intro h
    let B := A.det⁻¹ • adjug A
    apply ContinuousLinearMap.IsInvertible.of_inverse (g := B)
    · show A * B = 1
      rw [mul_smul_comm, mul_adjug, inv_smul_smul₀ h]
    · show B * A = 1
      rw [smul_mul_assoc, adjug_mul_self, inv_smul_smul₀ h]

theorem mat_mul_inverse (h : A.det ≠ 0) : A * A.inverse = 1 :=
  (mat_isInvertible.mpr h).self_comp_inverse

theorem mat_inverse_mul (h : A.det ≠ 0) : A.inverse * A = 1 :=
  (mat_isInvertible.mpr h).inverse_comp_self

theorem adjug_eq_inverse (h : A.det ≠ 0) : adjug A = A.det • A.inverse := by
  rw [← one_mul (adjug A), ← mat_inverse_mul h, mul_assoc, mul_adjug, mul_smul_comm, mul_one]

theorem inverse_eq_adjug (A : Mat n n 𝕜) : A.inverse = A.det⁻¹ • adjug A := by
  by_cases h : A.det = 0
  · rw [h, inv_zero, zero_smul]
    exact ContinuousLinearMap.inverse_of_not_isInvertible (by simp [mat_isInvertible, h])
  · rw [adjug_eq_inverse h, inv_smul_smul₀ h]

theorem mat_inverse_mul_rev (A B : Mat n n 𝕜) :
    (A * B).inverse = B.inverse * A.inverse := by
  rw [inverse_eq_adjug, inverse_eq_adjug B, inverse_eq_adjug A, mat_det_mul, adjug_mul,
    smul_mul_assoc, mul_smul_comm, smul_smul, mul_inv_rev]

theorem mat_inverse_smul (c : 𝕜) (A : Mat n n 𝕜) :
    (c • A).inverse = c⁻¹ • A.inverse := by
  have h : (c • (1 : Mat n n 𝕜)).inverse = c⁻¹ • 1 := by
    by_cases hc : c = 0
    · simp [hc]
    apply ContinuousLinearMap.inverse_eq <;> apply ContinuousLinearMap.ext <;> simp [hc]
  rw [← smul_one_mul c A, mat_inverse_mul_rev, h, mul_smul_comm, mul_one]

theorem transp_inverse (A : Mat n n 𝕜) : transp A.inverse = (transp A).inverse := by
  rw [inverse_eq_adjug, inverse_eq_adjug, det_transp, adjug_transp, transp_smul]

@[simp] theorem det_inverse (A : Mat n n 𝕜) : A.inverse.det = A.det⁻¹ := by
  by_cases h : A.det = 0
  · rw [h, inv_zero, ← not_ne_iff, ← mat_isInvertible,
      ContinuousLinearMap.isInvertible_inverse_iff, mat_isInvertible, not_ne_iff]
    exact h
  · exact eq_inv_of_mul_eq_one_left (by rw [← mat_det_mul, mat_inverse_mul h, mat_det_one])

@[simp] theorem mat_inverse_one : (1 : Mat n n 𝕜).inverse = 1 := by simp [inverse_eq_adjug]

theorem inverse_eq_adjug_of_det (h : A.det = 1) : A.inverse = adjug A := by
  rw [inverse_eq_adjug, h, inv_one, one_smul]

/-! ## Diagonal matrices -/

@[simp] theorem matDiag_apply (s : Fin n → 𝕜) (x : V n 𝕜) (i) :
    matDiag s x i = s i * x i := rfl

theorem matDiag_eq (s : Fin n → 𝕜) :
    matDiag s = matEquiv (Matrix.diagonal s) := by
  ext x i
  rw [matDiag_apply, mat_apply]
  simp [Matrix.diagonal_apply]

@[simp] theorem mentry_matDiag (s : Fin n → 𝕜) (i j : Fin n) :
    mentry (matDiag s) i j = if i = j then s i else 0 := by
  simp [matDiag_eq, Matrix.diagonal_apply]

theorem matDiag_unitVec (s : Fin n → 𝕜) (i : Fin n) :
    matDiag s (unitVec i) = s i • unitVec i := by
  ext j
  by_cases h : j = i <;> simp [h]

theorem matDiag_three (a b c : 𝕜) (x : V 3 𝕜) :
    matDiag ![a, b, c] x = !₂[a * x 0, b * x 1, c * x 2] := by
  ext i
  rw [matDiag_apply]
  cases i using cases_fin_three <;> rfl

theorem matDiag_mul (s t : Fin n → 𝕜) : matDiag (s * t) = matDiag s * matDiag t := by
  ext
  simp [mul_assoc]

theorem det_matDiag (s : Fin n → 𝕜) : (matDiag s).det = ∏ i, s i := by simp [matDiag_eq]

theorem norm_matDiag_le [NeZero n] {s : Fin n → 𝕜} {c : ℝ} (h : ∀ i, ‖s i‖ ≤ c) :
    ‖matDiag s‖ ≤ c := by
  have hc : 0 ≤ c := (norm_nonneg _).trans (h 0)
  refine (matDiag s).opNorm_le_bound hc fun x => norm_le_mul_of_coords hc fun i => ?_
  rw [matDiag_apply, norm_mul]
  exact mul_le_mul_of_nonneg_right (h i) (norm_nonneg _)

end VectorCalculus

end

end OAI.Analysis
