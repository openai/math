module

public import OAI.Analysis.VectorCalculus.Linear
import OAI.Analysis.NormEstimates.Triangle

/-! # Vector algebra -/

open OAI.Analysis.NormEstimates OAI.Combinatorics.Fin

namespace OAI.Analysis

@[expose] public noncomputable section

namespace VectorCalculus

open scoped ComplexConjugate FastVector

variable {d : ℕ} {𝕜 : Type} [RCLike 𝕜]

@[simp] theorem unitVec_apply (i j : Fin d) :
    (unitVec i : V d 𝕜) j = if j = i then 1 else 0 :=
  PiLp.single_apply ..

@[simp] theorem norm_unitVec (i : Fin d) : ‖(unitVec i : V d 𝕜)‖ = 1 := by
  simp [unitVec, EuclideanSpace.single]

theorem sum_unitVec (v : V d 𝕜) :
    ∑ i, v i • (unitVec i : V d 𝕜) = v := by
  ext i
  simp [WithLp.ofLp_sum, Finset.sum_apply]

theorem norm_le_sum_coord (v : V d 𝕜) : ‖v‖ ≤ ∑ i, ‖v i‖ := by
  calc ‖v‖ = ‖∑ i, v i • (unitVec i : V d 𝕜)‖ := by rw [sum_unitVec]
       _ ≤ _ := (norm_sum_le _ _).trans_eq (by simp [norm_smul])

theorem norm_le_dim_mul {x : V d 𝕜} (B : ℝ) (h : ∀ i, ‖x i‖ ≤ B) : ‖x‖ ≤ d * B := by
  simpa using (norm_le_sum_coord x).trans (Finset.sum_le_sum fun i _ => h i)

/-- Bound the vector norm by three times a bound on its components. -/
theorem norm_le_three_mul {x : V 3 𝕜} (B : ℝ) (h : ∀ i, ‖x i‖ ≤ B) : ‖x‖ ≤ 3 * B := by
  simpa using norm_le_dim_mul B h

variable {n : ℕ}

theorem norm_le_of_coords {𝕜' : Type} [RCLike 𝕜'] {x : V n 𝕜} {y : V n 𝕜'}
    (h : ∀ i, ‖x i‖ ≤ ‖y i‖) : ‖x‖ ≤ ‖y‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
    EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  exact Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (h i) _

theorem norm_le_mul_of_coords {x y : V n 𝕜} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ i, ‖x i‖ ≤ c * ‖y i‖) : ‖x‖ ≤ c * ‖y‖ := by
  rw [← norm_smul_of_nonneg hc]
  exact norm_le_of_coords fun i ↦ by simpa [norm_smul_of_nonneg hc] using h i

/-! ## Columns -/

section

theorem norm_euc_proj_le {𝕜 : Type*} [RCLike 𝕜] {ι : Type*} [Fintype ι] (i : ι) :
    ‖EuclideanSpace.proj (𝕜 := 𝕜) i‖ ≤ 1 :=
  opNorm_le_one_iff.mpr fun v => PiLp.norm_apply_le v i

variable {F : Type*} [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]

theorem norm_column_le (A : V d 𝕜 →L[𝕜] F) (i : Fin d) : ‖A (unitVec i)‖ ≤ ‖A‖ :=
  A.unit_le_opNorm _ (norm_unitVec i).le

variable (𝕜 F) in
theorem norm_apply_unitVec_le (i : Fin d) :
    ‖ContinuousLinearMap.apply 𝕜 F (unitVec i : V d 𝕜)‖ ≤ 1 :=
  (norm_clm_apply_le ..).trans_eq (norm_unitVec _)

end

section
variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] (i : Fin d)

variable (𝕜) in
/-- Include a column as a rank-at-most-one map. -/
def colEmbed (i : Fin d) : E →L[𝕜] V d 𝕜 →L[𝕜] E :=
  ContinuousLinearMap.smulRightL 𝕜 (V d 𝕜) E (EuclideanSpace.proj i)

theorem colEmbed_apply (y : E) (v : V d 𝕜) :
    colEmbed 𝕜 i y v = v i • y := rfl

theorem norm_colEmbed_le (y : E) : ‖colEmbed 𝕜 i y‖ ≤ ‖y‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg y) fun v => ?_
  rw [colEmbed_apply, norm_smul, mul_comm]
  exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le v i) (norm_nonneg y)

theorem norm_colEmbed_le_one : ‖colEmbed (E := E) 𝕜 i‖ ≤ 1 :=
  opNorm_le_one_iff.mpr (norm_colEmbed_le i)

theorem sum_colEmbed (A : V d 𝕜 →L[𝕜] E) :
    ∑ i, colEmbed 𝕜 i (A (unitVec i)) = A := by
  ext v
  rw [sum_apply]
  conv_rhs => rw [← sum_unitVec v]
  simp only [map_sum, map_smul, colEmbed_apply]

theorem norm_clm_sq_le (A : V d 𝕜 →L[𝕜] E) :
    ‖A‖ ^ 2 ≤ ∑ i, ‖A (unitVec i)‖ ^ 2 := by
  apply (Real.le_sqrt (norm_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)).mp
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
  intro z
  rw [mul_comm, EuclideanSpace.norm_eq z]
  conv_lhs => rw [← sum_unitVec z, map_sum]
  refine (norm_sum_le _ _).trans ?_
  simp only [map_smul, norm_smul]
  exact Real.sum_mul_le_sqrt_mul_sqrt ..

theorem norm_clm_le_sum (A : V d 𝕜 →L[𝕜] E) : ‖A‖ ≤ ∑ i, ‖A (unitVec i)‖ := by
  refine (congrArg norm (sum_colEmbed A)).ge.trans
    ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_))
  exact norm_colEmbed_le i _

theorem norm_clm_le {A : V d 𝕜 →L[𝕜] E} {M : ℝ} (h : ∀ i, ‖A (unitVec i)‖ ≤ M) :
    ‖A‖ ≤ d * M := by
  simpa using (norm_clm_le_sum A).trans (Finset.sum_le_sum fun i _ => h i)

end

/-! ## Changing coefficients -/

@[simp] theorem ofRealVec_unitVec (i : Fin d) :
    ofRealVec 𝕜 (unitVec i) = unitVec i := by
  ext; simp

@[simp] theorem ofRealVec_real (v : V d) : ofRealVec ℝ v = v := by
  ext; simp

@[simp] theorem reVec_ofRealVec (v : V d) : reVec 𝕜 (ofRealVec 𝕜 v) = v := by
  ext; simp

@[simp] theorem imVec_ofRealVec (v : V d) : imVec 𝕜 (ofRealVec 𝕜 v) = 0 := by
  ext; simp

@[simp] theorem norm_ofRealVec (v : V d) : ‖ofRealVec 𝕜 v‖ = ‖v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp [EuclideanSpace.norm_sq_eq]

theorem reVec_add_imVec (v : V d 𝕜) :
    ofRealVec 𝕜 (reVec 𝕜 v) + (RCLike.I : 𝕜) • ofRealVec 𝕜 (imVec 𝕜 v) = v := by
  ext
  simp [mul_comm (RCLike.I : 𝕜), RCLike.re_add_im]

theorem ofRealVec_reVec {v : V d 𝕜} (h : imVec 𝕜 v = 0) : ofRealVec 𝕜 (reVec 𝕜 v) = v := by
  simpa only [h, map_zero, smul_zero, add_zero] using reVec_add_imVec v

def ofRealVecLI (𝕜 : Type) [RCLike 𝕜] : V d →ₗᵢ[ℝ] V d 𝕜 :=
  ⟨(ofRealVec 𝕜).toLinearMap, norm_ofRealVec⟩

theorem ofRealVecLI_apply (v : V d) : ofRealVecLI 𝕜 v = ofRealVec 𝕜 v := rfl

theorem norm_ofRealVec_le_one : ‖ofRealVec (d := d) 𝕜‖ ≤ 1 :=
  (ofRealVecLI 𝕜).norm_toContinuousLinearMap_le

theorem norm_reVec_le (v : V d 𝕜) : ‖reVec 𝕜 v‖ ≤ ‖v‖ :=
  norm_le_of_coords fun _ => RCLike.norm_re_le_norm _

theorem norm_imVec_le (v : V d 𝕜) : ‖imVec 𝕜 v‖ ≤ ‖v‖ :=
  norm_le_of_coords fun _ => RCLike.norm_im_le_norm _

@[simp] theorem conjVec_apply (v : V d 𝕜) (i : Fin d) : conjVec v i = conj (v i) := rfl

@[simp] theorem conjVec_conjVec (v : V d 𝕜) : conjVec (conjVec v) = v := by ext; simp

@[simp] theorem conjVec_real (v : V d) : conjVec v = v := by ext; simp

@[simp] theorem conjVec_ofRealVec (v : V d) : conjVec (ofRealVec 𝕜 v) = ofRealVec 𝕜 v := by
  ext; simp

@[simp] theorem norm_conjVec (v : V d 𝕜) : ‖conjVec v‖ = ‖v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp [EuclideanSpace.norm_sq_eq]

theorem conjVec_eq_iff_im {x : V d 𝕜} : conjVec x = x ↔ imVec 𝕜 x = 0 := by
  constructor
  · intro h
    ext i
    exact RCLike.conj_eq_iff_im.mp (congrArg (fun v : V d 𝕜 => v i) h)
  · intro h
    rw [← ofRealVec_reVec h, conjVec_ofRealVec]

/-! ## Dot product -/

@[simp] theorem dot_zero_left (w : V d 𝕜) :
    dot 0 w = 0 := by
  simp only [← dotCLM_apply, map_zero, zero_apply]

@[simp] theorem dot_neg_left (u w : V d 𝕜) :
    dot (-u) w = -dot u w := by
  simp only [← dotCLM_apply, map_neg, neg_apply]

theorem dot_add_left (u v w : V d 𝕜) :
    dot (u + v) w = dot u w + dot v w := by
  simp only [← dotCLM_apply, map_add, add_apply]

theorem dot_sub_left (u v w : V d 𝕜) :
    dot (u - v) w = dot u w - dot v w := by
  simp only [← dotCLM_apply, map_sub, sub_apply]

theorem dot_smul_left (c : 𝕜) (u w : V d 𝕜) :
    dot (c • u) w = c * dot u w := by
  simp only [← dotCLM_apply, map_smul, smul_apply, smul_eq_mul]

@[simp] theorem dot_zero_right (w : V d 𝕜) :
    dot w 0 = 0 := by
  simp only [← dotCLM_apply, map_zero]

@[simp] theorem dot_neg_right (w u : V d 𝕜) :
    dot w (-u) = -dot w u := by
  simp only [← dotCLM_apply, map_neg]

theorem dot_add_right (w u v : V d 𝕜) :
    dot w (u + v) = dot w u + dot w v := by
  simp only [← dotCLM_apply, map_add]

theorem dot_sub_right (w u v : V d 𝕜) :
    dot w (u - v) = dot w u - dot w v := by
  simp only [← dotCLM_apply, map_sub]

theorem dot_smul_right (c : 𝕜) (w u : V d 𝕜) :
    dot w (c • u) = c * dot w u := by
  simp only [← dotCLM_apply, map_smul, smul_eq_mul]

theorem dot_comm (v w : V d 𝕜) : dot v w = dot w v := by
  simp [dot, mul_comm]

@[simp] theorem dot_unitVec_right (v : V d 𝕜) (i : Fin d) :
    dot v (unitVec i) = v i := by
  simp [dot]

@[simp] theorem dot_unitVec_left (i : Fin d) (v : V d 𝕜) :
    dot (unitVec i) v = v i := by
  rw [dot_comm, dot_unitVec_right]

theorem dot_conj_left (v w : V d 𝕜) :
    dot (conjVec v) w = inner 𝕜 v w := by
  simp [dot, PiLp.inner_apply, RCLike.inner_apply, mul_comm]

theorem dot_eq_inner (v w : V d) : dot v w = inner ℝ v w := by
  rw [← dot_conj_left, conjVec_real]

theorem dot_self (v : V d) : dot v v = ‖v‖ ^ 2 := by
  rw [dot_eq_inner, real_inner_self_eq_norm_sq]

theorem dot_ofRealVec (v w : V d) :
    dot (ofRealVec 𝕜 v) (ofRealVec 𝕜 w) = RCLike.ofReal (dot v w) := by simp [dot]

theorem norm_dotCLM_apply (v : V d 𝕜) : ‖dotCLM 𝕜 v‖ = ‖v‖ := by
  have e : dotCLM 𝕜 v = innerSL 𝕜 (conjVec v) := by
    apply ContinuousLinearMap.ext
    simp [← dot_conj_left]
  rw [e, innerSL_apply_norm, norm_conjVec]

theorem norm_dot_le (v w : V d 𝕜) : ‖dot v w‖ ≤ ‖v‖ * ‖w‖ :=
  (dotCLM 𝕜 v).le_of_opNorm_le (norm_dotCLM_apply _).le w

theorem norm_dotCLM_le : ‖dotCLM (d := d) 𝕜‖ ≤ 1 :=
  opNorm_le_one_iff.mpr fun v => (norm_dotCLM_apply v).le

/-- Raise a real covector (inverse of `dotCLM`).
In particular `sharpCLM d (fderiv ℝ f x)` is `grad f x`. -/
def sharpCLM (d : ℕ) : ((V d) →L[ℝ] ℝ) →L[ℝ] V d :=
  LinearMap.toContinuousLinearMap {
    toFun L := WithLp.toLp 2 (fun i => L (unitVec i))
    map_add' _ _ := rfl
    map_smul' _ _ := rfl
  }

theorem dotCLM_sharpCLM (L : (V d) →L[ℝ] ℝ) : dotCLM ℝ (sharpCLM d L) = L := by
  refine ContinuousLinearMap.ext fun x => ?_
  rw [← sum_unitVec x, map_sum, map_sum]
  simp only [map_smul, dotCLM_apply, dot_unitVec_right]
  rfl

theorem norm_sharpCLM_le (d : ℕ) : ‖sharpCLM d‖ ≤ 1 :=
  opNorm_le_one_iff.mpr fun L => by rw [← norm_dotCLM_apply, dotCLM_sharpCLM]

/-! ## Cross product -/

@[simp] theorem cross_zero_left (w : V 3 𝕜) :
    cross 0 w = 0 := by
  simp only [← crossCLM_apply, map_zero, zero_apply]

@[simp] theorem cross_neg_left (u w : V 3 𝕜) :
    cross (-u) w = -cross u w := by
  simp only [← crossCLM_apply, map_neg, neg_apply]

theorem ofLp_cross (u v : V 3 𝕜) :
    (cross u v).ofLp = crossProduct u.ofLp v.ofLp := rfl

theorem cross_apply_fin (u v : V 3 𝕜) (i : Fin 3) :
    cross u v i = u (i + 1) * v (i + 2) - u (i + 2) * v (i + 1) := by
  cases i using cases_fin_three <;> rfl

theorem cross_add_left (u v w : V 3 𝕜) :
    cross (u + v) w = cross u w + cross v w := by
  simp only [← crossCLM_apply, map_add, add_apply]

theorem cross_sub_left (u v w : V 3 𝕜) :
    cross (u - v) w = cross u w - cross v w := by
  simp only [← crossCLM_apply, map_sub, sub_apply]

theorem cross_smul_left (c : 𝕜) (u w : V 3 𝕜) :
    cross (c • u) w = c • cross u w := by
  simp only [← crossCLM_apply, map_smul, smul_apply]

@[simp] theorem cross_zero_right (w : V 3 𝕜) :
    cross w 0 = 0 := by
  simp only [← crossCLM_apply, map_zero]

@[simp] theorem cross_neg_right (w u : V 3 𝕜) :
    cross w (-u) = -cross w u := by
  simp only [← crossCLM_apply, map_neg]

theorem cross_add_right (w u v : V 3 𝕜) :
    cross w (u + v) = cross w u + cross w v := by
  simp only [← crossCLM_apply, map_add]

theorem cross_sub_right (w u v : V 3 𝕜) :
    cross w (u - v) = cross w u - cross w v := by
  simp only [← crossCLM_apply, map_sub]

theorem cross_smul_right (c : 𝕜) (w u : V 3 𝕜) :
    cross w (c • u) = c • cross w u := by
  simp only [← crossCLM_apply, map_smul]

@[simp] theorem cross_self_eq_zero (v : V 3 𝕜) : cross v v = 0 :=
  WithLp.ofLp_injective 2 (cross_self _)

theorem cross_skew (v w : V 3 𝕜) : cross v w = -cross w v :=
  WithLp.ofLp_injective 2 (cross_anticomm _ _).symm

theorem dot_cross (u v w : V 3 𝕜) : dot u (cross v w) = dot v (cross w u) :=
  triple_product_permutation ..

theorem cross_cross_left (u v w : V 3 𝕜) :
    cross (cross u v) w = dot u w • v - dot v w • u :=
  WithLp.ofLp_injective 2 (cross_cross_eq_smul_sub_smul ..)

theorem cross_cross_right (u v w : V 3 𝕜) :
    cross u (cross v w) = dot u w • v - dot u v • w := by
  rw [cross_skew, cross_cross_left, neg_sub, dot_comm u, dot_comm u]

theorem dot_cross_self_right (a b : V 3 𝕜) : dot a (cross b a) = 0 := by
  rw [dot_cross, cross_self_eq_zero, dot_zero_right]

theorem dot_cross_self_left (a b : V 3 𝕜) : dot a (cross a b) = 0 := by
  rw [cross_skew, dot_neg_right, dot_cross_self_right, neg_zero]

theorem dot_cross_cross (u v w z : V 3 𝕜) :
    dot (cross u v) (cross w z) = dot u w * dot v z - dot u z * dot v w :=
  cross_dot_cross ..

theorem triple_unitVec : dot (cross (unitVec 0) (unitVec 1)) (unitVec 2) = (1 : 𝕜) := by
  simp [cross_apply_fin]

theorem cross_ext {v w : V 3 𝕜} (h : ∀ z, cross v z = cross w z) : v = w := by
  ext j
  obtain ⟨i, rfl⟩ := (Equiv.addRight (1 : Fin 3)).surjective j
  simpa [cross_apply_fin] using congrArg (fun v : V 3 𝕜 => v i) (h (unitVec (i + 2)))

theorem dot_cross_ext {v w : V 3 𝕜} (h : ∀ a b, dot v (cross a b) = dot w (cross a b)) :
    v = w := by
  apply cross_ext; intro a
  ext i
  rw [← dot_unitVec_left, ← dot_unitVec_left, dot_cross, dot_cross (unitVec _) w, h]

theorem cross_ofRealVec (v w : V 3) :
    cross (ofRealVec 𝕜 v) (ofRealVec 𝕜 w) = ofRealVec 𝕜 (cross v w) := by
  ext i
  simp [cross_apply_fin]

theorem conjVec_cross (v w : V 3 𝕜) :
    conjVec (cross v w) = cross (conjVec v) (conjVec w) := by
  ext i
  simp [cross_apply_fin]

theorem norm_cross_sq (v w : V 3 𝕜) :
    ‖cross v w‖ ^ 2 = ‖v‖ ^ 2 * ‖w‖ ^ 2 - ‖inner 𝕜 v w‖ ^ 2 := by
  apply RCLike.ofReal_injective (K := 𝕜)
  simp only [RCLike.ofReal_sub, RCLike.ofReal_mul, RCLike.ofReal_pow]
  rw [← inner_self_eq_norm_sq_to_K, ← dot_conj_left, conjVec_cross, dot_cross_cross]
  simp only [dot_conj_left, inner_self_eq_norm_sq_to_K]
  rw [← inner_conj_symm w v, RCLike.mul_conj]

theorem norm_cross_le (v w : V 3 𝕜) : ‖cross v w‖ ≤ ‖v‖ * ‖w‖ := by
  apply le_of_sq_le_sq _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  rw [norm_cross_sq, mul_pow]
  exact sub_le_self _ (sq_nonneg _)

theorem norm_crossCLM_le : ‖crossCLM 𝕜‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound₂ _ zero_le_one
  intro v w
  rw [one_mul, crossCLM_apply]
  exact norm_cross_le v w

end VectorCalculus

end

end OAI.Analysis
