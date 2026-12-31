module

public import OAI.Analysis.VectorCalculus.Identities

/-! # Complexification of matrices and compatibility with differentiation -/

open OAI.Analysis.NormEstimates

namespace OAI.Analysis

@[expose] public noncomputable section

namespace VectorCalculus
open scoped FastVector FastNormed

/-! ## Matrices -/

section

variable {l m n : ℕ} {𝕜 𝕜' : Type} [RCLike 𝕜] [RCLike 𝕜']

theorem mentry_real_smul (c : ℝ) (A : Mat m n 𝕜) (i : Fin m) (j : Fin n) :
    mentry (c • A) i j = c • mentry A i j := rfl

def mapMat (f : 𝕜 →L[ℝ] 𝕜') : Mat m n 𝕜 →L[ℝ] Mat m n 𝕜' :=
  LinearMap.toContinuousLinearMap {
    toFun := fun A => matOf fun i j => f (mentry A i j)
    map_add' := by intros; apply mat_ext; simp
    map_smul' := by intros; apply mat_ext; simp [mentry_real_smul] }

@[simp] theorem mentry_mapMat (f : 𝕜 →L[ℝ] 𝕜') (A : Mat m n 𝕜) (i : Fin m) (j : Fin n) :
    mentry (mapMat f A) i j = f (mentry A i j) := mentry_matOf _ _ _

variable (𝕜)

def ofRealMatCLM : Mat m n →L[ℝ] Mat m n 𝕜 := mapMat RCLike.ofRealCLM

@[simp] theorem ofRealMatCLM_apply (A : Mat m n) :
    ofRealMatCLM 𝕜 A = ofRealMat 𝕜 A := rfl

@[simp] theorem mentry_ofRealMat (A : Mat m n) (i : Fin m) (j : Fin n) :
    mentry (ofRealMat 𝕜 A) i j = RCLike.ofReal (mentry A i j) := mentry_matOf _ _ _

@[simp] theorem ofRealMat_zero : ofRealMat 𝕜 (0 : Mat m n) = 0 :=
  map_zero (ofRealMatCLM 𝕜)

theorem ofRealMat_add (A B : Mat m n) :
    ofRealMat 𝕜 (A + B) = ofRealMat 𝕜 A + ofRealMat 𝕜 B :=
  map_add (ofRealMatCLM 𝕜) A B

theorem ofRealMat_sub (A B : Mat m n) :
    ofRealMat 𝕜 (A - B) = ofRealMat 𝕜 A - ofRealMat 𝕜 B :=
  map_sub (ofRealMatCLM 𝕜) A B

theorem ofRealMat_smul (c : ℝ) (A : Mat m n) :
    ofRealMat 𝕜 (c • A) = c • ofRealMat 𝕜 A :=
  map_smul (ofRealMatCLM 𝕜) c A

theorem ofRealMat_comp (A : Mat m n) (B : Mat n l) :
    ofRealMat 𝕜 (A.comp B) = (ofRealMat 𝕜 A).comp (ofRealMat 𝕜 B) := by
  apply mat_ext; simp [mentry_comp]

theorem ofRealMat_mul (A B : Mat n n) :
    ofRealMat 𝕜 (A * B) = ofRealMat 𝕜 A * ofRealMat 𝕜 B :=
  ofRealMat_comp 𝕜 A B

@[simp] theorem ofRealMat_one : ofRealMat 𝕜 (1 : Mat n n) = 1 := by
  apply mat_ext; simp

@[simp] theorem ofRealMat_real (A : Mat m n) : ofRealMat ℝ A = A := by
  apply mat_ext; simp

theorem ofRealMat_transp (A : Mat m n) :
    ofRealMat 𝕜 (transp A) = transp (ofRealMat 𝕜 A) := by
  apply mat_ext; simp

@[simp] theorem mtrace_ofRealMat (A : Mat n n) :
    mtrace (ofRealMat 𝕜 A) = RCLike.ofReal (mtrace A) := by simp [mtrace]

private theorem asMapMatrix (A : Mat n n) :
    matEquiv.symm (ofRealMat 𝕜 A) = (algebraMap ℝ 𝕜).mapMatrix (matEquiv.symm A) := by
  ext; simp

@[simp] theorem det_ofRealMat (A : Mat n n) :
    (ofRealMat 𝕜 A).det = RCLike.ofReal A.det := by
  rw [det_eq, asMapMatrix, ← RingHom.map_det, det_eq]

theorem ofRealMat_adjug (A : Mat n n) :
    ofRealMat 𝕜 (adjug A) = adjug (ofRealMat 𝕜 A) := by
  apply matEquiv.symm.injective
  simp only [matEquiv_symm_adjug, asMapMatrix, RingHom.map_adjugate]

theorem ofRealMat_inverse (A : Mat n n) :
    ofRealMat 𝕜 A.inverse = (ofRealMat 𝕜 A).inverse := by
  rw [inverse_eq_adjug, inverse_eq_adjug, det_ofRealMat, ← RCLike.ofReal_inv,
    ofRealMat_smul, ofRealMat_adjug, ← RCLike.algebraMap_eq_ofReal, algebraMap_smul]

@[simp] theorem ofRealMat_ofRealVec (A : Mat m n) (v : V n) :
    ofRealMat 𝕜 A (ofRealVec 𝕜 v) = ofRealVec 𝕜 (A v) := by
  ext; simp [mat_apply]

@[simp] theorem ofRealMat_unitVec (A : Mat m n) (j : Fin n) :
    ofRealMat 𝕜 A (unitVec j) = ofRealVec 𝕜 (A (unitVec j)) := by
  simpa only [ofRealVec_unitVec] using ofRealMat_ofRealVec 𝕜 A (unitVec j)

variable {𝕜}

theorem reVec_ofRealMat (A : Mat m n) (v : V n 𝕜) :
    reVec 𝕜 (ofRealMat 𝕜 A v) = A (reVec 𝕜 v) := by
  ext; simp [mat_apply]

theorem imVec_ofRealMat (A : Mat m n) (v : V n 𝕜) :
    imVec 𝕜 (ofRealMat 𝕜 A v) = A (imVec 𝕜 v) := by
  ext; simp [mat_apply]

theorem norm_vec_sq (v : V n 𝕜) :
    ‖v‖ ^ 2 = ‖reVec 𝕜 v‖ ^ 2 + ‖imVec 𝕜 v‖ ^ 2 := by
  simp_rw [EuclideanSpace.norm_sq_eq, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by
    rw [RCLike.norm_sq_eq_def]
    simp [← sq]

@[simp] theorem norm_ofRealMat (A : Mat m n) : ‖ofRealMat 𝕜 A‖ = ‖A‖ := by
  apply le_antisymm
  · refine (ofRealMat 𝕜 A).opNorm_le_bound (norm_nonneg _) fun v => ?_
    apply le_of_sq_le_sq _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    rw [norm_vec_sq, reVec_ofRealMat, imVec_ofRealMat,
      mul_pow, norm_vec_sq v, mul_add, ← mul_pow, ← mul_pow]
    exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) (A.le_opNorm _) _)
      (pow_le_pow_left₀ (norm_nonneg _) (A.le_opNorm _) _)
  · refine A.opNorm_le_bound (norm_nonneg _) fun v => ?_
    simpa using (ofRealMat 𝕜 A).le_opNorm (ofRealVec 𝕜 v)

theorem norm_ofRealMatCLM_le : ‖ofRealMatCLM (m := m) (n := n) 𝕜‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  simp

end

/-! ## Differentiation -/

variable {d m : ℕ} {𝕜 𝕜' : Type} [RCLike 𝕜] [RCLike 𝕜']

theorem norm_jacobian_le (u : V d → V m 𝕜) (x : V d) :
    ‖jacobian u x‖ ≤ 2 * ‖fderiv ℝ u x‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (by norm_num) (norm_nonneg _))
  intro v
  conv_lhs => rw [← reVec_add_imVec v, map_add, map_smul, jacobian_ofReal, jacobian_ofReal]
  rw [mul_assoc, two_mul]
  apply (norm_add_le ..).trans
  apply add_le_add
  · exact (fderiv ℝ u x).le_opNorm_of_le (norm_reVec_le v)
  · have hi : ‖(RCLike.I : 𝕜)‖ ≤ 1 := by rw [RCLike.norm_I]; split <;> norm_num
    rw [norm_smul]
    apply (mul_le_of_le_one_left (norm_nonneg _) hi).trans
    exact (fderiv ℝ u x).le_opNorm_of_le (norm_imVec_le v)

theorem norm_fderiv_le_jacobian (u : V d → V m 𝕜) (x : V d) :
    ‖fderiv ℝ u x‖ ≤ ‖jacobian u x‖ := by
  refine (fderiv ℝ u x).opNorm_le_bound (norm_nonneg _) fun v => ?_
  rw [← jacobian_ofReal]
  exact ((jacobian u x).le_opNorm _).trans_eq (by simp)

section
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
variable (L : E →L[ℝ] F) (R : F →L[ℝ] E)

theorem partialDeriv_clm_split (h : ∀ v, R (L v) = v) (i : Fin d) (f : V d → E) (x : V d) :
    partialDeriv i (fun y => L (f y)) x = L (partialDeriv i f x) := by
  by_cases hf : DifferentiableAt ℝ f x
  · exact partialDeriv_clm i L hf
  have hd : ¬ DifferentiableAt ℝ (fun y => L (f y)) x := by
    intro hL
    apply hf
    simpa [Function.comp_def, h] using R.differentiableAt.comp x hL
  simp [partialDeriv, fderiv_zero_of_not_differentiableAt hf, fderiv_zero_of_not_differentiableAt hd]

end

section
variable (L : 𝕜 →L[ℝ] 𝕜') {x : V d}

theorem coordDivergence_mapVec {u : V d → V d 𝕜} (hu : DifferentiableAt ℝ u x) :
    coordDivergence (fun y => mapVec L (u y)) x = L (coordDivergence u x) := by
  simp [coordDivergence, partialDeriv_clm _ (mapVec L) hu]

theorem curl_mapVec {x : R3} {u : R3 → V 3 𝕜} (hu : DifferentiableAt ℝ u x) :
    curl (fun y => mapVec L (u y)) x = mapVec L (curl u x) := by
  ext i; simp [curl_apply_fin, partialDeriv_clm _ (mapVec L) hu]

end

section
variable (𝕜)

theorem partialDeriv_ofReal (i : Fin d) (f : V d → ℝ) (x : V d) :
    partialDeriv i (fun y => (f y : 𝕜)) x = RCLike.ofReal (partialDeriv i f x) :=
  partialDeriv_clm_split (RCLike.ofRealCLM (K := 𝕜)) RCLike.reCLM (by simp) i f x

theorem partialDeriv_ofRealVec (i : Fin d) (u : V d → V m) (x : V d) :
    partialDeriv i (fun y => ofRealVec 𝕜 (u y)) x = ofRealVec 𝕜 (partialDeriv i u x) :=
  partialDeriv_clm_split _ (reVec 𝕜) reVec_ofRealVec i u x

theorem grad_ofReal (f : V d → ℝ) (x : V d) :
    grad (fun y => (f y : 𝕜)) x = ofRealVec 𝕜 (grad f x) := by
  ext; simp [partialDeriv_ofReal]

theorem coordDivergence_ofRealVec (u : V d → V d) (x : V d) :
    coordDivergence (fun y => ofRealVec 𝕜 (u y)) x = RCLike.ofReal (coordDivergence u x) := by
  simp [coordDivergence, partialDeriv_ofRealVec]

theorem curl_ofRealVec (u : R3 → R3) (x : R3) :
    curl (fun y => ofRealVec 𝕜 (u y)) x = ofRealVec 𝕜 (curl u x) := by
  ext i; simp [curl_apply_fin, partialDeriv_ofRealVec]

theorem jacobian_ofRealVec (u : V d → V m) (x : V d) :
    jacobian (fun y => ofRealVec 𝕜 (u y)) x = ofRealMat 𝕜 (jacobian u x) := by
  apply mat_ext; simp [partialDeriv_ofRealVec]

end

/-! ## Chain rules -/

variable {n : ℕ} {φ : V d → V n} {x : V d}

theorem jacobian_comp {u : V n → V m 𝕜} (hu : DifferentiableAt ℝ u (φ x))
    (hφ : DifferentiableAt ℝ φ x) :
    jacobian (fun y => u (φ y)) x = (jacobian u (φ x)).comp (ofRealMat 𝕜 (jacobian φ x)) := by
  apply mat_ext
  simp [mentry, partialDeriv_comp _ hu hφ, jacobian_ofReal]

theorem grad_comp {f : V n → 𝕜} (hf : DifferentiableAt ℝ f (φ x))
    (hφ : DifferentiableAt ℝ φ x) :
    grad (fun y => f (φ y)) x = ofRealMat 𝕜 (transp (jacobian φ x)) (grad f (φ x)) := by
  ext i
  rw [ofRealMat_transp, transp_apply, ofRealMat_unitVec, dot_grad, jacobian_unitVec]
  exact partialDeriv_comp i hf hφ

end VectorCalculus

end

end OAI.Analysis
