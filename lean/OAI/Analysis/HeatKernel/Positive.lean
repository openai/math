module

public import Mathlib.Analysis.InnerProductSpace.Positive
public import OAI.Analysis.VectorCalculus.MatrixIdentities
public import OAI.Analysis.HeatKernel.Gaussian
public import OAI.Analysis.Calculus.JetBounds.Basic
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

/-! # Heat with a matrix instead of a diffusion time

This allows e.g. degenerate and time-dependent (spatially constant)
diffusion. Matrices are ordered by
the positive semidefinite order (including symmetry).
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.Analysis

@[expose] public noncomputable section

open _root_.MeasureTheory Filter Set
open scoped Topology ContDiff ENNReal Real

namespace HeatKernel

open scoped FastNormed FastVector

section
variable {d : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `matrixLap G f` is the double contraction G : Hess f. -/
def matrixLap (G : Mat d d) (f : V d → E) (x : V d) : E :=
  ∑ i, ∑ j, mentry G i j • partialDeriv i (partialDeriv j f) x

/-- Heat with covariance matrix `2S`, used for `0 ≤ S`. -/
def anisoHeat (S : Mat d d) (f : V d → E) (x : V d) : E :=
  let A := Classical.epsilon fun A => A * transp A = S
  ∫ y, gaussianKernel (1 : ℝ) y • f (x - A y)

theorem anisoHeat_periodic {f : V d → E} {p : V d} (h : Function.Periodic f p)
    (S : Mat d d) : Function.Periodic (anisoHeat S f) p := by
  intro x
  simp [anisoHeat, add_sub_right_comm x p, h _]

end

/-! ## Positive semidefinite matrices -/

namespace KernelOperators

variable {d : ℕ}

section

open InnerProductSpace

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]

/-- Positive square root exists. -/
lemma exists_sqrt {S : X →L[ℝ] X} (hS : S.IsPositive) :
    ∃ A : X →L[ℝ] X, A.IsPositive ∧ A * A = S := by
  let b := hS.isSymmetric.eigenvectorBasis rfl
  let c := hS.isSymmetric.eigenvalues rfl
  have hc (i) : 0 ≤ c i := hS.toLinearMap.nonneg_eigenvalues _ _
  have he (i) : S (b i) = c i • b i := hS.isSymmetric.apply_eigenvectorBasis _ _
  let A := ∑ i, √(c i) • rankOne ℝ (b i) (b i)
  have ha (i) : A (b i) = √(c i) • b i := by
    simp [A, rankOne_apply, b.inner_eq_ite]
  refine ⟨A, ContinuousLinearMap.isPositive_sum _ (fun i _ =>
    (isPositive_rankOne_self _).smul_of_nonneg (Real.sqrt_nonneg _)), ?_⟩
  apply ContinuousLinearMap.coe_injective
  refine b.toBasis.ext (fun i => ?_)
  change A (A (b i)) = S (b i)
  rw [ha, map_smul, ha, smul_smul, Real.mul_self_sqrt (hc i), he]

lemma proper_star : IsProperMap (fun A : X →L[ℝ] X => A * star A) := by
  have hc : Continuous (fun A : X →L[ℝ] X => A * star A) :=
    continuous_id.mul continuous_id.star
  refine isProperMap_iff_isCompact_preimage.mpr ⟨hc, ?_⟩
  intro K hK
  obtain ⟨C, hb⟩ := hK.exists_bound_of_continuousOn continuousOn_id
  refine (isCompact_closedBall (0 : X →L[ℝ] X) (√C)).of_isClosed_subset
    (hK.isClosed.preimage hc) ?_
  intro A hA
  rw [Metric.mem_closedBall, dist_zero_right]
  refine Real.le_sqrt_of_sq_le ?_
  rw [sq, ← CStarRing.norm_self_mul_star]
  exact hb _ hA

omit [FiniteDimensional ℝ X] in
lemma clm_ordered : IsOrderedAddMonoid (X →L[ℝ] X) where
  add_le_add_left A B h C := by
    rw [ContinuousLinearMap.le_def, add_sub_add_right_eq_sub]
    exact h

end

attribute [local instance] clm_ordered

lemma inner_transp (A : Mat d d) (x y) :
    inner ℝ (transp A x) y = inner ℝ x (A y) := by
  simp_rw [← dot_eq_inner, dot_transp]

lemma transp_eq (A : Mat d d) : transp A = star A := by
  refine ContinuousLinearMap.ext fun x => ext_inner_right ℝ fun y => ?_
  rw [inner_transp]
  exact (A.adjoint_inner_left ..).symm

lemma psd_mul_transp (A : Mat d d) : 0 ≤ A * transp A := by
  rw [transp_eq, ContinuousLinearMap.nonneg_iff_isPositive]
  exact A.isPositive_self_comp_adjoint

lemma cov_range :
    range (fun A : Mat d d => A * transp A) = Ici 0 := by
  refine Subset.antisymm (range_subset_iff.mpr fun A => psd_mul_transp A) ?_
  intro S hS
  obtain ⟨A, hA, he⟩ := exists_sqrt (ContinuousLinearMap.nonneg_iff_isPositive.mp hS)
  exact ⟨A, by change A * transp A = S; rw [transp_eq, hA.isSelfAdjoint.star_eq, he]⟩

lemma cov_proper : IsProperMap (fun A : Mat d d => A * transp A) := by
  simp_rw [transp_eq]
  exact proper_star

lemma psd_closed : IsClosed (Ici (0 : Mat d d)) := by
  rw [← cov_range]; exact cov_proper.isClosedMap.isClosed_range

variable {S T : Mat d d}

lemma psd_smul (hS : 0 ≤ S) {c : ℝ} (hc : 0 ≤ c) : 0 ≤ c • S := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive] at hS ⊢
  exact hS.smul_of_nonneg hc

lemma psd_ordered : IsOrderedModule ℝ (Mat d d) :=
  IsOrderedModule.of_smul_nonneg (fun _ hc _ hS => psd_smul hS hc)

attribute [local instance] psd_ordered

lemma order_closed_mat : OrderClosedTopology (Mat d d) := ⟨by
  have hc : IsClosed {p : Mat d d × Mat d d | 0 ≤ p.2 - p.1} :=
    psd_closed.preimage (continuous_snd.sub continuous_fst)
  simpa only [sub_nonneg] using hc⟩

end KernelOperators

namespace FastMatOrder

attribute [local instance] KernelOperators.clm_ordered KernelOperators.psd_ordered KernelOperators.order_closed_mat

variable {d : ℕ}

cached_instances high (Mat d d) [PartialOrder, Preorder, LE]
  [IsOrderedAddMonoid, IsOrderedModule ℝ, OrderClosedTopology]

end FastMatOrder

open scoped FastMatOrder

namespace KernelOperators

variable {d : ℕ} {S T : Mat d d}

lemma psd_integral {a b : ℝ} (hab : a ≤ b) {G : ℝ → Mat d d}
    (h : ∀ t ∈ Icc a b, 0 ≤ G t) : 0 ≤ ∫ t in a..b, G t := by
  rw [intervalIntegral.integral_of_le hab]
  exact integral_nonneg_of_ae ((ae_restrict_mem measurableSet_Ioc).mono
    (fun t ht => h t (Ioc_subset_Icc_self ht)))

lemma psd_one : 0 ≤ (1 : Mat d d) :=
  ContinuousLinearMap.nonneg_iff_isPositive.mpr ContinuousLinearMap.isPositive_one

lemma symm_psd (hS : 0 ≤ S) : S.toLinearMap.IsSymmetric :=
  (ContinuousLinearMap.nonneg_iff_isPositive.mp hS).isSymmetric

lemma scalar_le_symm (hS : S.toLinearMap.IsSymmetric) {c : ℝ}
    (h : ∀ x, c * ‖x‖ ^ 2 ≤ inner ℝ (S x) x) : c • 1 ≤ S := by
  rw [ContinuousLinearMap.le_def]
  refine ⟨hS.sub ((symm_psd (psd_one (d := d))).smul (c := c) (by simp)), fun x => ?_⟩
  change 0 ≤ inner ℝ (S x - c • x) x
  rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
  exact sub_nonneg.mpr (h x)

lemma neg_norm_le_symm (hS : S.toLinearMap.IsSymmetric) : -‖S‖ • 1 ≤ S := by
  refine scalar_le_symm hS fun x => ?_
  rw [neg_mul, sq, ← mul_assoc]
  exact (abs_le.mp ((abs_real_inner_le_norm ..).trans <|
    mul_le_mul_of_nonneg_right (S.le_opNorm x) (norm_nonneg _))).1

lemma lower_diff (hS : 0 ≤ S) (hT : 0 ≤ T) :
    -‖T - S‖ • (1 : Mat d d) ≤ T - S :=
  neg_norm_le_symm ((symm_psd hT).sub (symm_psd hS))

/-- Descend continuity along a closed map. -/
lemma continuousOn_range {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {p : X → Y} (hp : IsClosedMap p) {f : Y → Z}
    (h : Continuous (f ∘ p)) : ContinuousOn f (range p) := by
  rw [continuousOn_iff_isClosed]
  intro t ht
  have hc : IsClosed (p '' (p ⁻¹' (f ⁻¹' t))) := hp _ (ht.preimage h)
  rw [image_preimage_eq_inter_range] at hc
  exact ⟨_, hc, by rw [inter_assoc, inter_self]⟩

lemma continuousOn_cov {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {f : Mat d d × X → Y} (h : Continuous (fun p : Mat d d × X => f (p.1 * transp p.1, p.2))) :
    ContinuousOn f (Ici 0 ×ˢ univ) := by
  rw [← cov_range, ← range_id (α := X), ← range_prodMap]
  exact continuousOn_range (cov_proper.prodMap isProperMap_id).isClosedMap h

/-! ## Gaussian measures for matrix diffusion -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {t : ℝ}

/-- Heat law of positive diffusion time t: covariance 2tI. -/
def law (t : ℝ) : Measure (V d) :=
  volume.withDensity (fun x => ENNReal.ofReal (gaussianKernel t x))

lemma law_prob (ht : 0 < t) : IsProbabilityMeasure (law (d := d) t) := by
  have hi : Integrable (gaussianKernel (d := d) t) :=
    integrable_gaussianKernel ht
  constructor
  rw [law, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall (gaussianKernel_nonneg t)),
      integral_gaussianKernel ht, ENNReal.ofReal_one]

instance : IsProbabilityMeasure (law (d := d) 1) := law_prob zero_lt_one

lemma law_integral (t : ℝ) (f : V d → E) :
    (∫ x, f x ∂law t) = ∫ x, gaussianKernel t x • f x := by
  have hc : Continuous (gaussianKernel (d := d) t) := (contDiff_gaussianKernel t).continuous
  rw [law, integral_withDensity_eq_integral_toReal_smul hc.measurable.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (gaussianKernel_nonneg ..)]

lemma charFun_law (ht : 0 < t) (ξ : V d) :
    charFun (law t) ξ = Complex.exp (-t * (‖ξ‖ : ℂ) ^ 2) := by
  rw [charFun_apply, law_integral]
  refine Eq.trans ?_ (integral_gaussianKernel_char (w := (t : ℂ)) (by simpa) ξ)
  have he (x : V d) : gaussianKernel (t : ℂ) x = Complex.ofReal (gaussianKernel t x) :=
    gaussianKernel_ofReal ht x
  simp_rw [Complex.real_smul, he]

lemma charFun_map_law (ht : 0 < t) (A : Mat d d) (ξ) :
    charFun ((law t).map A) ξ =
      Complex.exp (-(inner ℝ ((t • (A * transp A)) ξ) ξ : ℂ)) := by
  have h : charFun ((law t).map A) ξ = charFun (law t) (transp A ξ) := by
    rw [charFun_apply, charFun_apply, integral_map A.continuous.aemeasurable
      (Continuous.aestronglyMeasurable (by fun_prop))]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [real_inner_comm ξ, ← inner_transp, real_inner_comm]
  rw [h, charFun_law ht, smul_apply, mul_apply_eq_comp,
      real_inner_smul_left, real_inner_comm ξ, ← inner_transp, real_inner_self_eq_norm_sq]
  push_cast
  rw [neg_mul]

def factor (S : Mat d d) : Mat d d :=
  Classical.epsilon fun A => A * transp A = S

lemma factor_mul (hS : 0 ≤ S) : factor S * transp (factor S) = S := by
  have he : S ∈ range (fun A => A * transp A) := cov_range.symm ▸ (show S ∈ Ici 0 from hS)
  exact Classical.epsilon_spec he

def matrixLaw (S : Mat d d) : Measure (V d) :=
  (law 1).map (factor S)

instance : IsProbabilityMeasure (matrixLaw S) :=
  (Measure.isProbabilityMeasure_map_iff (factor S).continuous.aemeasurable).mpr inferInstance

lemma charFun_matrixLaw (hS : 0 ≤ S) (ξ) :
    charFun (matrixLaw S) ξ = Complex.exp (-(inner ℝ (S ξ) ξ : ℂ)) := by
  rw [matrixLaw, charFun_map_law zero_lt_one, factor_mul hS, one_smul]

lemma matrixLaw_eq (ht : 0 < t) (A : Mat d d) :
    matrixLaw (t • (A * transp A)) = (law t).map A := by
  have := law_prob (d := d) ht
  exact Measure.ext_of_charFun (funext fun ξ => by
    rw [charFun_matrixLaw (psd_smul (psd_mul_transp A) ht.le), charFun_map_law ht])

lemma matrixLaw_add (hS : 0 ≤ S) (hT : 0 ≤ T) :
    matrixLaw (S + T) = (matrixLaw S).conv (matrixLaw T) := by
  refine Measure.ext_of_charFun (funext fun ξ => ?_)
  rw [charFun_conv, charFun_matrixLaw hS, charFun_matrixLaw hT,
      charFun_matrixLaw (add_nonneg hS hT), add_apply, inner_add_left, Complex.ofReal_add,
      neg_add, Complex.exp_add]

lemma aniso_law (S : Mat d d) (f : V d → E) (x) :
    anisoHeat S f x = ∫ y, f (x - factor S y) ∂law 1 :=
  (law_integral 1 _).symm

lemma heat_integral_map (μ : Measure (V d)) (A : Mat d d)
    {f : V d → E} (hf : Continuous f) (x) :
    (∫ y, f (x - y) ∂μ.map A) = ∫ y, f (x - A y) ∂μ :=
  integral_map A.continuous.aemeasurable
    (hf.comp (continuous_const.sub continuous_id)).aestronglyMeasurable

lemma aniso_matrix (S : Mat d d) {f : V d → E} (hf : Continuous f) (x) :
    anisoHeat S f x = ∫ y, f (x - y) ∂matrixLaw S := by
  rw [aniso_law, matrixLaw, heat_integral_map _ _ hf]

lemma aniso_eq (ht : 0 < t) (A : Mat d d) {f : V d → E} (hf : Continuous f) (x) :
    anisoHeat (t • (A * transp A)) f x = ∫ y, gaussianKernel t y • f (x - A y) := by
  rw [aniso_matrix _ hf, matrixLaw_eq ht, heat_integral_map _ _ hf, law_integral t]

lemma norm_anisoHeat_le {f : V d → E} {M : ℝ} (h : ∀ x, ‖f x‖ ≤ M)
    (S : Mat d d) (x) : ‖anisoHeat S f x‖ ≤ M := by
  rw [aniso_law]
  refine (norm_integral_le_of_norm_le (integrable_const M)
    (Eventually.of_forall fun _ => h _)).trans ?_
  simp

lemma factor_zero : factor (0 : Mat d d) = 0 := by
  have h := factor_mul (le_refl (0 : Mat d d))
  rw [transp_eq] at h
  have he : ‖factor (0 : Mat d d)‖ * ‖factor (0 : Mat d d)‖ = 0 :=
    (CStarRing.norm_self_mul_star (x := factor (0 : Mat d d))).symm.trans
      ((congrArg norm h).trans (norm_zero))
  simpa using he

lemma anisoHeat_zero [CompleteSpace E] (f : V d → E) : anisoHeat 0 f = f := by
  funext x
  rw [aniso_law, factor_zero]
  simp

variable {f : V d → E}

lemma aniso_scalar [CompleteSpace E] (hf : Continuous f) (ht : 0 ≤ t) :
    anisoHeat (t • 1) f = heat t f := by
  rcases ht.eq_or_lt with rfl | ht
  · simp [anisoHeat_zero]
  funext x
  have h := aniso_eq ht 1 hf x
  rw [transp_one, mul_one] at h
  rw [h, heat, ite_eq_right ht.ne']
  rfl

lemma aniso_factor (A : Mat d d) (hf : Continuous f) (x) :
    anisoHeat (A * transp A) f x = ∫ y, f (x - A y) ∂law 1 := by
  have h := aniso_eq zero_lt_one A hf x
  rw [one_smul] at h
  rw [h, law_integral 1]

lemma continuousOn_aniso_param {X : Type} [TopologicalSpace X] [FirstCountableTopology X]
    {f : X → V d → E} (hf : Continuous (Function.uncurry f)) {x : X → V d} (hx : Continuous x)
    {M : ℝ} (hb : ∀ p y, ‖f p y‖ ≤ M) :
    ContinuousOn (fun q : Mat d d × X => anisoHeat q.1 (f q.2) (x q.2)) (Ici 0 ×ˢ univ) := by
  apply continuousOn_cov
  have hc p : Continuous (f p) := hf.comp (continuous_const.prodMk continuous_id)
  simp_rw [aniso_factor _ (hc _)]
  exact continuous_of_dominated
    (fun q => ((hc q.2).comp (continuous_const.sub q.1.continuous)).aestronglyMeasurable)
    (fun _ => Eventually.of_forall fun _ => hb _ _)
    (integrable_const _) (Eventually.of_forall fun _ =>
      hf.comp (continuous_snd.prodMk ((hx.comp continuous_snd).sub
        (continuous_fst.clm_apply continuous_const))))

lemma continuousOn_aniso (hf : BoundedContDiff 0 f) :
    ContinuousOn (fun p : Mat d d × V d => anisoHeat p.1 f p.2) (Ici 0 ×ˢ univ) :=
  continuousOn_aniso_param (x := id) (f := fun _ => f)
    (hf.contDiff.continuous.comp continuous_snd) continuous_id
    (fun _ _ => hf.norm_le (mem_univ _))

lemma continuous_aniso (hf : BoundedContDiff 0 f) (hS : 0 ≤ S) :
    Continuous (anisoHeat S f) :=
  (continuousOn_aniso hf).comp_continuous (continuous_const.prodMk continuous_id)
    (fun _ => ⟨hS, mem_univ _⟩)

lemma anisoHeat_add (hf : BoundedContDiff 0 f) (hS : 0 ≤ S) (hT : 0 ≤ T) :
    anisoHeat (S + T) f = anisoHeat S (anisoHeat T f) := by
  funext x
  have hc := hf.contDiff.continuous
  have hi : Integrable (fun y => f (x - y)) ((matrixLaw S).conv (matrixLaw T)) :=
    (integrable_const _).mono' (hc.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
      (Eventually.of_forall fun _ => hf.norm_le (mem_univ _))
  rw [aniso_matrix _ hc, matrixLaw_add hS hT, integral_conv hi,
      aniso_matrix _ (continuous_aniso hf hT)]
  simp_rw [aniso_matrix _ hc, sub_add_eq_sub_sub]

end KernelOperators

export KernelOperators
  (anisoHeat_add norm_anisoHeat_le anisoHeat_zero psd_smul psd_integral psd_mul_transp)

end HeatKernel

end

end OAI.Analysis
