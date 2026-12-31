module

public import OAI.Analysis.IncompressibleFlow.VolumePreserving.Torus
public import OAI.Analysis.Fourier.RectangularTorus.Integral
public import OAI.Analysis.VectorCalculus.Complex
public import OAI.Analysis.IncompressibleFlow.Vorticity.PeriodicEvolution
import OAI.Analysis.VectorCalculus.Pullback
import OAI.Analysis.IncompressibleFlow.Vorticity.Algebra
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Pullback fields under an incompressible motion

* At fixed time, fields of vectors, covectors and two-forms
  (real or complex). Two-forms encoded as vectors in three
  dimensions: under volume preservation their pullback agrees
  with vector pullback. Divergence and curl identities. Bounds
  through the first derivative. Volume pairings.
* Regularity classes under a moving frame. For the periodic
  right-continuous class, transport the sup bounds using jets
  (the displacement is periodic too).
* Right-time derivative of a pulled vector field: combine
  material differentiation with the evolution of the inverse
  Jacobian; gives the pull of a field involving Lie bracket.
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Calculus.JointSpatial
open OAI.Analysis.Calculus.RightDerivative OAI.Analysis.Fourier.RectangularTorus
open OAI.Analysis.IncompressibleFlow.Vorticity OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis.IncompressibleFlow

@[expose] public noncomputable section
namespace VolumePreserving

open scoped FastVector ContDiff

/-! ## Fixed-time pullbacks -/

namespace Motion

variable {𝕜 : Type} [RCLike 𝕜] (F : Motion) (t : ℝ) (f : R3 → V 3 𝕜)

private theorem jacobian_eq (x) : jacobian (F t) x = F.D t x := jacobian_eq_fderiv ..

theorem pullVec_apply (x) :
    pullVec (F t) f x = ofRealMat 𝕜 (F.B t x) (f (F t x)) := by
  rw [pullVec, jacobian_eq, inverse_D]

theorem pullOne_apply (x) :
    pullOne (F t) f x = ofRealMat 𝕜 (transp (F.D t x)) (f (F t x)) := by
  rw [pullOne, jacobian_eq]

theorem pullTwo_eq : pullTwo (F t) f = pullVec (F t) f :=
  funext fun _ => pullTwo_of_det_one (by simp [jacobian_eq]) _

theorem map_pullVec (x) :
    ofRealMat 𝕜 (F.D t x) (pullVec (F t) f x) = f (F t x) := by
  rw [pullVec_apply, ← mul_apply_eq_comp, ← ofRealMat_mul, D_mul_B,
    ofRealMat_one, one_apply_eq_self]

theorem pullVec_symm_apply (x) :
    pullVec (F.symm t) f (F t x) = ofRealMat 𝕜 (F.D t x) (f x) := by
  rw [pullVec_apply, B_symm_apply, symm_apply_apply]

@[simp] theorem pullVec_pullVec_symm :
    pullVec (F t) (pullVec (F.symm t) f) = f := by
  funext x
  rw [← pullVec_comp (F.symm.diff t _) (F.diff t x),
    show (fun y => F.symm t (F t y)) = id from funext (F.left_inv t), pullVec_id]

@[simp] theorem pullVec_symm_pullVec :
    pullVec (F.symm t) (pullVec (F t) f) = f :=
  F.symm.pullVec_pullVec_symm ..

@[simp] theorem pullOne_pullOne_symm :
    pullOne (F t) (pullOne (F.symm t) f) = f := by
  funext x
  rw [← pullOne_comp (F.symm.diff t _) (F.diff t x),
    show (fun y => F.symm t (F t y)) = id from funext (F.left_inv t), pullOne_id]

@[simp] theorem pullOne_symm_pullOne :
    pullOne (F.symm t) (pullOne (F t) f) = f :=
  F.symm.pullOne_pullOne_symm ..

namespace Per

variable {F} {L : ℝ}

theorem D (h : F.Per L) (t) : IsPer L (F.D t) := h.fderiv t

theorem B (h : F.Per L) (t) : IsPer L (F.B t) :=
  h.comp t (h.symm.D t)

variable {f}

theorem pullVec (h : F.Per L) (t) (hf : IsPer L f) : IsPer L (pullVec (F t) f) := by
  intro i x
  rw [pullVec_apply, pullVec_apply, h.B, h.add, hf]

theorem pullOne (h : F.Per L) (t) (hf : IsPer L f) : IsPer L (pullOne (F t) f) := by
  intro i x
  rw [pullOne_apply, pullOne_apply, h.D, h.add, hf]

end Per

variable {f} {k : ℕ∞ω}

theorem contDiff_pullVec (hf : ContDiff ℝ k f) (hk : k ≤ ∞ := by simp) :
    ContDiff ℝ k (pullVec (F t) f) := by
  exact VectorCalculus.contDiff_pullVec (F.smooth_at t) hf ((add_le_add_left hk 1).trans (by simp))
    (fun _ => by simp [jacobian_eq])

theorem contDiff_pullOne (hf : ContDiff ℝ k f) (hk : k ≤ ∞ := by simp) :
    ContDiff ℝ k (pullOne (F t) f) := by
  exact VectorCalculus.contDiff_pullOne (F.smooth_at t) hf ((add_le_add_left hk 1).trans (by simp))

end Motion

/-! ### Transport identities -/

namespace Motion

variable {𝕜 : Type} [RCLike 𝕜] (F : Motion) (t : ℝ) {u f : R3 → V 3 𝕜}

private theorem two : ContDiff ℝ 2 (F t) := (F.smooth_at t).of_le (by decide)

theorem coordDivergence_pullVec (hf : ContDiff ℝ 1 f) :
    coordDivergence (pullVec (F t) f) = coordDivergence f ∘ F t := by
  funext x
  rw [← F.pullTwo_eq, coordDivergence_pullTwo (F.two t).contDiffAt (hf.differentiable one_ne_zero _)]
  simp [F.jacobian_eq]

theorem curl_pullOne (hf : ContDiff ℝ 1 f) :
    curl (pullOne (F t) f) = pullVec (F t) (curl f) := by
  funext x
  rw [VectorCalculus.curl_pullOne (F.two t).contDiffAt
    (hf.differentiable one_ne_zero _), F.pullTwo_eq]

private theorem cross_pull :
    (fun x => cross (pullVec (F t) u x) (pullVec (F t) f x)) =
      pullOne (F t) (fun x => cross (u x) (f x)) := by
  funext x
  rw [F.pullVec_apply, F.pullVec_apply, F.pullOne_apply, ← cof_cross, cof,
    ← ofRealMat_adjug, adjug_eq_inverse (by simp), det_B, one_smul, inverse_B, ofRealMat_transp]

-- Establish naturality via the exterior calculus identities:
-- express the bracket using curl and divergence.
private theorem bracket (hu : ContDiff ℝ 1 u) (hf : ContDiff ℝ 1 f) (x) :
    lieBracket u f x =
      curl (fun y => cross (f y) (u y)) x +
        coordDivergence f x • u x - coordDivergence u x • f x := by
  rw [curl_cross (hf.differentiable one_ne_zero _) (hu.differentiable one_ne_zero _),
    sub_add_cancel, add_sub_cancel_right, lieBracket]

/-- Naturality of Lie bracket (via curl and divergence). -/
theorem pullVec_lieBracket (hu : ContDiff ℝ 1 u) (hf : ContDiff ℝ 1 f) :
    pullVec (F t) (lieBracket u f) = lieBracket (pullVec (F t) u) (pullVec (F t) f) := by
  funext x
  rw [pullVec_apply, bracket hu hf,
    bracket (F.contDiff_pullVec t hu) (F.contDiff_pullVec t hf),
    cross_pull, curl_pullOne _ _ (contDiff_cross hf hu),
      coordDivergence_pullVec _ _ hu, coordDivergence_pullVec _ _ hf]
  simp only [pullVec_apply, Function.comp_apply, map_sub, map_add, map_smul]

end Motion

/-! ### Bounds -/

section

private lemma muls {a b : ℝ} (h : a ≤ 1) (hb : 0 ≤ b) {c} (hc : 0 ≤ c) :
    a * b * c ≤ b * c :=
  mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hb h) hc

private theorem norm_fderiv_bilin {E F G H : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    {x : E} {f : E → F} {g : E → G} (B : F →L[ℝ] G →L[ℝ] H)
    (hB : ‖B‖ ≤ 1) (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    ‖fderiv ℝ (fun y => B (f y) (g y)) x‖ ≤
      ‖f x‖ * ‖fderiv ℝ g x‖ + ‖fderiv ℝ f x‖ * ‖g x‖ := by
  rw [B.fderiv_of_bilinear hf hg]
  exact (norm_add_le ..).trans (add_le_add
    (((B.precompR E).le_opNorm₂ ..).trans
      (muls ((B.norm_precompR_le E).trans hB) (norm_nonneg _) (norm_nonneg _)))
    (((B.precompL E).le_opNorm₂ ..).trans
      (muls ((B.norm_precompL_le E).trans hB) (norm_nonneg _) (norm_nonneg _))))

variable {𝕜 : Type} [RCLike 𝕜]

namespace Motion

/-- Bilinear action after extending scalars. -/
def matrixAction (𝕜 : Type) [RCLike 𝕜] : Mat 3 3 →L[ℝ] V 3 𝕜 →L[ℝ] V 3 𝕜 :=
  (ContinuousLinearMap.restrictScalarsL 𝕜 _ _ ℝ ℝ).comp (ofRealMatCLM 𝕜)

theorem matrixAction_apply (A : Mat 3 3) (v : V 3 𝕜) :
    matrixAction 𝕜 A v = ofRealMat 𝕜 A v := rfl

theorem norm_matrixAction (𝕜 : Type) [RCLike 𝕜] : ‖matrixAction 𝕜‖ ≤ 1 := by
  refine (matrixAction 𝕜).opNorm_le_bound zero_le_one fun A => ?_
  change ‖(ofRealMat 𝕜 A).restrictScalars ℝ‖ ≤ _
  rw [ContinuousLinearMap.norm_restrictScalars, norm_ofRealMat, one_mul]

variable (F : Motion) (t : ℝ) (f : R3 → V 3 𝕜) (x : R3)

theorem norm_pullVec : ‖pullVec (F t) f x‖ ≤ ‖F.B t x‖ * ‖f (F t x)‖ := by
  rw [pullVec_apply]
  apply ContinuousLinearMap.le_of_opNorm_le
  rw [norm_ofRealMat]

theorem norm_of_pullVec :
    ‖f (F t x)‖ ≤ ‖F.D t x‖ * ‖pullVec (F t) f x‖ := by
  rw [← F.map_pullVec t f x]
  apply ContinuousLinearMap.le_of_opNorm_le
  rw [norm_ofRealMat]

theorem norm_pullOne : ‖pullOne (F t) f x‖ ≤ ‖F.D t x‖ * ‖f (F t x)‖ := by
  rw [pullOne_apply]
  apply ContinuousLinearMap.le_of_opNorm_le
  rw [norm_ofRealMat, norm_transp]

variable {f x}

theorem norm_fderiv_pullVec (hf : DifferentiableAt ℝ f (F t x)) :
    ‖fderiv ℝ (pullVec (F t) f) x‖ ≤
      ‖F.B t x‖ * ‖(fderiv ℝ f (F t x)).comp (F.D t x)‖ +
      ‖fderiv ℝ (F.B t) x‖ * ‖f (F t x)‖ := by
  have p : pullVec (F t) f = fun x => matrixAction 𝕜 (F.B t x) ((f ∘ F t) x) :=
    funext fun x => by rw [matrixAction_apply, pullVec_apply]; rfl
  rw [p, D, ← fderiv_comp x hf (F.diff t x)]
  have h : ContDiff ℝ ∞ (F.B t) :=
    F.smooth_B.comp (contDiff_const.prodMk contDiff_id)
  exact norm_fderiv_bilin _ (norm_matrixAction 𝕜)
    (h.differentiable (by simp) x) (hf.comp x (F.diff t x))

theorem norm_fderiv_pullVec' (hf : DifferentiableAt ℝ f (F t x)) :
    ‖fderiv ℝ (pullVec (F t) f) x‖ ≤
      ‖F.B t x‖ * (‖fderiv ℝ f (F t x)‖ * ‖F.D t x‖) +
      ‖fderiv ℝ (F.B t) x‖ * ‖f (F t x)‖ :=
  (F.norm_fderiv_pullVec t hf).trans (add_le_add
    (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le ..) (norm_nonneg _))
    le_rfl)

end Motion

theorem JetBoundAt.matrixAction {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : E} {k} {σ r A B : ℝ} {f : E → Mat 3 3} {g : E → V 3 𝕜}
    (hf : JetBoundAt k σ r f x A) (hg : JetBoundAt k σ r g x B) :
    JetBoundAt k σ r (fun y => ofRealMat 𝕜 (f y) (g y)) x (A*B) := by
  simpa only [Motion.matrixAction_apply] using hf.bilin_one _ (Motion.norm_matrixAction 𝕜) hg

/-! ### Linear operations -/

variable (F : R3 → R3) (f g : R3 → V 3 𝕜)

theorem pullVec_add : pullVec F (f + g) = pullVec F f + pullVec F g :=
  funext fun _ => map_add _ _ _

theorem pullVec_sub : pullVec F (f - g) = pullVec F f - pullVec F g :=
  funext fun _ => map_sub _ _ _

theorem pullVec_smul (c : 𝕜) : pullVec F (c • f) = c • pullVec F f :=
  funext fun _ => by simp only [pullVec, Pi.smul_apply, map_smul]

theorem pullVec_sum {ι : Type*} (s : Finset ι) (f : ι → R3 → V 3 𝕜) :
    pullVec F (∑ i ∈ s, f i) = ∑ i ∈ s, pullVec F (f i) :=
  funext fun _ => by simp only [pullVec, Finset.sum_apply, map_sum]

end

/-! ### Measure and pairings -/

open Set _root_.MeasureTheory

theorem volume_stable (g : R3 ≃ₜ R3) (d : Differentiable ℝ g)
    (det : ∀ x, (fderiv ℝ g x).det = 1) : MeasurePreserving g where
  measurable := g.measurable
  map_eq := by
    have h : range g = univ := range_eq_univ.mpr g.surjective
    simpa [det, h] using
      map_withDensity_abs_det_fderiv_eq_addHaar volume (s := univ) .univ
        (fun x _ => (d x).hasFDerivAt.hasFDerivWithinAt) g.injective.injOn

theorem integral_perBox_stable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L : ℝ} {g : R3 → R3} {f : R3 → E}
    (hL : 0 < L) (hf : IsPer L f) (h : MeasurePreserving g)
    (e : MeasurableEmbedding g) (s : IsPer L (fun x => g x - x)) :
    ∫ x in perBox L, f (g x) = ∫ x in perBox L, f x := by
  refine integral_perBox_comp hL hf h e (.refl _) ?_
  intro a x
  rw [sub_eq_iff_eq_add.mp (s.vadd a x)]
  change _ - _ + (a.val + _) = a.val + _
  abel

namespace Motion

variable (F : Motion) (t : ℝ)
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {𝕜 : Type} [RCLike 𝕜] (f g : R3 → V 3 𝕜)

def homeomorph : R3 ≃ₜ R3 where
  toFun := F t
  invFun := F.symm t
  left_inv := F.left_inv t
  right_inv := F.right_inv t
  continuous_toFun := (F.smooth_at t).continuous
  continuous_invFun := (F.symm.smooth_at t).continuous

theorem measurableEmbedding : MeasurableEmbedding (F t) :=
  (F.homeomorph t).measurableEmbedding

theorem measurePreserving : MeasurePreserving (F t) :=
  volume_stable (F.homeomorph t) (F.diff t) (F.det t)

theorem dot_pull (x) :
    dot (pullOne (F t) f x) (pullVec (F t) g x) = dot (f (F t x)) (g (F t x)) := by
  rw [pullOne_apply, ofRealMat_transp, dot_transp, map_pullVec]

variable {F f g} {L : ℝ}

theorem Per.integral_perBox_comp (h : F.Per L) (hL : 0 < L) {u : R3 → E}
    (hu : IsPer L u) :
    ∫ x in perBox L, u (F t x) = ∫ x in perBox L, u x :=
  integral_perBox_stable hL hu (F.measurePreserving t) (F.measurableEmbedding t) (h t)

theorem Per.samplePair_pull (h : F.Per L) (hL : 0 < L)
    (hf : IsPer L f) (hg : IsPer L g) :
    samplePair L (VectorCalculus.pullOne (F t) f)
      (VectorCalculus.pullVec (F t) g) = samplePair L f g := by
  simp_rw [samplePair, dot_pull]
  exact h.integral_perBox_comp t hL (u := fun x => dot (f x) (g x))
    (fun i x => congrArg₂ dot (hf i x) (hg i x))

end Motion

/-! ## Time-dependent fields -/

open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {L : ℝ} {F : Motion} {I : Set ℝ} {k : ℕ∞ω} {𝕜 : Type} [RCLike 𝕜]

namespace Motion

theorem cxOn (F : Motion) : SpatialContDiffOn ∞ (fun t x => F t x) (I ×ˢ univ) :=
  cxOn_of_contDiff F.smooth

theorem Per.cxPer_displacement (h : F.Per L) :
    CxPer ∞ L (fun t x => F t x - x) I :=
  ⟨F.cxOn.sub cxOn_id, fun t _ => h t⟩

theorem Per.cxPer_velocity (h : F.Per L) :
    CxPer ∞ L F.velocity I :=
  ⟨cxOn_of_contDiff F.smooth_velocity, fun t _ => h.velocity t⟩

theorem Per.cxPer_B (h : F.Per L) :
    CxPer ∞ L F.B I :=
  ⟨cxOn_of_contDiff F.smooth_B, fun t _ => h.B t⟩

theorem Per.cxPer_D (h : F.Per L) :
    CxPer ∞ L F.D I :=
  ⟨cxOn_of_contDiff F.smooth_D, fun t _ => h.D t⟩

end Motion

/-! ### Regularity of composition -/

variable {u : ℝ → R3 → E}

theorem SpatialContDiffOn.compMotion (h : SpatialContDiffOn k u (I ×ˢ univ))
    (F : Motion) (hk : k ≤ ∞) :
    SpatialContDiffOn k (fun t x => u t (F t x)) (I ×ˢ univ) :=
  h.comp (F.cxOn.of_le hk) fun _ hx => ⟨hx.1,trivial⟩

theorem CxPer.compMotion (h : CxPer k L u I) (hF : F.Per L) (hk : k ≤ ∞) :
    CxPer k L (fun t x => u t (F t x)) I :=
  ⟨SpatialContDiffOn.compMotion h.toSpatialContDiffOn F hk, fun t ht => hF.comp t (h.per t ht)⟩

theorem CxRPer.compMotion (h : CxRPer k L u I) (hF : F.Per L) (hk : k ≤ ∞)
    (hL : 0 < L) (hI : IsCompact I) :
    CxRPer k L (fun t x => u t (F t x)) I := by
  refine CxRPer.of_cxPer hL ?_ ?_
  · have h' := h.cxPer hL
    have hx : SpatialContDiffOn k (fun (t : TimeR) => F t.time) ((TimeR.time ⁻¹' I) ×ˢ univ) :=
      ((F.cxOn (I := I)).of_le hk).param _
        (TimeR.continuous_time.comp continuous_fst).continuousOn (fun _ ha => ha)
    exact ⟨h'.toSpatialContDiffOn.comp hx (fun _ hx => ⟨hx.1,trivial⟩),
      fun _ ht => hF.comp _ (h'.per _ ht)⟩
  · intro m hm
    obtain ⟨A,hA⟩ := (h.of_le hm).exists_jetOn hL
    obtain ⟨B,hB⟩ :=
      (((hF.cxPer_displacement.of_le (nat_le_infty m)).cxRPer hL hI)).exists_jetOn hL
    refine ⟨(B+1)^m * A, fun t ht => JetBoundOn.sup_le ?_ univ_nonempty⟩
    intro x hx
    have hb := hB _ ht _ hx
    refine (hA _ ht (F t x) trivial).comp_scale
      (((F.smooth_at t).of_le (nat_le_infty m)).contDiffAt)
      (le_add_of_nonneg_left hb.nonneg) ?_
    rw [mul_one, show F t = fun y => (F t y - y) + y by funext; simp]
    exact (jetSeminorm_add hb.smooth contDiffAt_id).trans
      (add_le_add hb.hle (jetSeminorm_id.trans (max_le zero_le_one le_rfl)))

variable {v : ℝ → R3 → V 3 𝕜}

theorem SpatialContDiffOn.motionPull (h : SpatialContDiffOn k v (I ×ˢ univ))
    (F : Motion) (hk : k ≤ ∞) :
    SpatialContDiffOn k (fun t => pullVec (F t) (v t)) (I ×ˢ univ) := by
  rw [show (fun t => pullVec (F t) (v t)) = _
    from funext (fun t => funext (F.pullVec_apply t (v t)))]
  exact (((cxOn_of_contDiff F.smooth_B).of_le hk).postcomp _
    (Motion.matrixAction 𝕜).contDiff).clm_apply (SpatialContDiffOn.compMotion h F hk)

theorem CxPer.motionPull (h : CxPer k L v I) (hF : F.Per L) (hk : k ≤ ∞) :
    CxPer k L (fun t => pullVec (F t) (v t)) I :=
  ⟨SpatialContDiffOn.motionPull h.toSpatialContDiffOn F hk, fun t ht => hF.pullVec t (h.per t ht)⟩

theorem CxRPer.motionPull (h : CxRPer k L v I) (hF : F.Per L) (hk : k ≤ ∞)
    (hL : 0 < L) (hI : IsCompact I) :
    CxRPer k L (fun t => pullVec (F t) (v t)) I := by
  rw [show (fun t => pullVec (F t) (v t)) = _
    from funext (fun t => funext (F.pullVec_apply t (v t)))]
  exact ((hF.cxPer_B.cxRPer hL hI).of_le hk).bil0 (CxRPer.compMotion h hF hk hL hI) hL
    (.bilin (Motion.matrixAction 𝕜)) hk

/-! ### Time derivatives -/

variable {u' : ℝ → R3 → E}

theorem HasDtR.compMotion (d : HasDtR u u' I) (h : SpatialContDiffOn 1 u (I ×ˢ univ))
    (F : Motion) :
    HasDtR (fun t x => u t (F t x))
      (fun t x => u' t (F t x) + advect (F.velocity t) (u t) (F t x)) I := by
  intro x
  refine ⟨(SpatialContDiffOn.compMotion h F (by simp)).fiber (mem_univ x), ?_⟩
  intro t ht
  dsimp only
  rw [advect_eq_fderiv]
  exact h.chain ht Filter.univ_mem
    (Filter.mem_of_superset self_mem_nhdsWithin inter_subset_left)
    (F.hasDerivAt t x).hasDerivWithinAt ((d _).deriv t ht)

/-- Inverse frame: easiest not to differentiate through the inverse,
but check by composing in space at the given time. -/
theorem HasDtR.compMotion_symm (d : HasDtR u u' I) (h : SpatialContDiffOn 1 u (I ×ˢ univ))
    (F : Motion) :
    HasDtR (fun t y => u t (F.symm t y))
      (fun t y => u' t (F.symm t y) -
        advect (F.velocity t) (fun z => u t (F.symm t z)) y) I := by
  have hs := SpatialContDiffOn.compMotion h F.symm (by simp)
  intro y
  refine ⟨hs.fiber (mem_univ y), ?_⟩
  intro t ht
  obtain ⟨x,rfl⟩ := (F.bijective t).surjective y
  dsimp only
  rw [advect_eq_fderiv]
  refine (hs.chain_iff ht Filter.univ_mem
    (Filter.mem_of_superset self_mem_nhdsWithin inter_subset_left)
    (F.hasDerivAt t x).hasDerivWithinAt _).mp ?_
  simpa only [sub_add_cancel, F.symm_apply_apply] using (d x).deriv t ht

/-- For contravariant fields the differentiation rule involves Lie bracket. -/
theorem HasDtR.motionPull {v' : ℝ → R3 → V 3 𝕜}
    (d : HasDtR v v' I) (h : SpatialContDiffOn 1 v (I ×ˢ univ)) (F : Motion) :
    HasDtR (fun t => pullVec (F t) (v t))
      (fun t => pullVec (F t) (v' t +
        lieBracket (fun y => ofRealVec 𝕜 (F.velocity t y)) (v t))) I := by
  intro x
  refine ⟨(SpatialContDiffOn.motionPull h F (by simp)).fiber (mem_univ x), ?_⟩
  intro t ht
  simp only [F.pullVec_apply]
  refine (ContinuousLinearMap.hasDerivWithinAt_of_bilinear (B := Motion.matrixAction 𝕜)
    (F.hasDerivAt_B t x).hasDerivWithinAt ((HasDtR.compMotion d h F x).deriv t ht)).congr_deriv ?_
  have hneg (A : Mat 3 3) : ofRealMat 𝕜 (-A) = -ofRealMat 𝕜 A := by
    simpa only [zero_sub, ofRealMat_zero] using ofRealMat_sub 𝕜 0 A
  simp only [Motion.matrixAction_apply, hneg, neg_apply, ofRealMat_mul, mul_apply_eq_comp,
    Pi.add_apply, lieBracket, advect_ofRealVec, advect_eq_jacobian (v t),
    jacobian_ofRealVec, jacobian_eq_fderiv, ← add_sub_assoc, map_sub,
    ← sub_eq_add_neg]

end VolumePreserving

end

end OAI.Analysis.IncompressibleFlow
