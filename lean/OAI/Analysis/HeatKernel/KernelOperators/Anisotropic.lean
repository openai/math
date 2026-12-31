module

public import OAI.Analysis.HeatKernel.Positive
public import OAI.Analysis.Calculus.JetBounds.VectorCalculus
public import OAI.Analysis.Calculus.JetBounds.Integral
public import OAI.Analysis.HeatKernel.Action
public import OAI.Analysis.VectorCalculus.Identities
import OAI.Analysis.VectorCalculus.RayIntegrals

/-! # Spatial and mixed regularity, matrix case -/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Calculus.JointSpatial
open OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.Analysis

@[expose] public noncomputable section

open _root_.MeasureTheory Filter Set
open scoped Topology ContDiff ENNReal Real

namespace HeatKernel

open scoped FastNormed FastVector FastMatOrder

namespace KernelOperators

section

variable {d : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {t : ℝ} {S T : Mat d d} {k : ℕ} {f : V d → E}

lemma aniso_shift (S : Mat d d) (f : V d → E) :
    anisoHeat S f = fun x => ∫ y, f (-factor S y + x) ∂law 1 := by
  funext x
  simp_rw [aniso_law, sub_eq_neg_add]

section
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {g : V d → X} {f : X → E}

lemma smooth_shift (hf : BoundedContDiff k f) (hg : Continuous g) :
    SmoothIntegrand k (fun y x => f (g y + x)) (law 1) univ := by
  refine smoothIntegrand_of_jetNorm isOpen_univ zero_lt_one (integrable_const _)
    (Eventually.of_forall fun y => hf.bound.shift (g y)) ?_
  intro i hi x _
  simp_rw [iteratedFDeriv_comp_add_left]
  exact ((hf.contDiff.continuous_iteratedFDeriv (Nat.cast_le.mpr hi)).comp
    (hg.add continuous_const)).aestronglyMeasurable

lemma jetOn_shift_integral (hf : BoundedContDiff k f) (hg : Continuous g) {σ r A : ℝ}
    (h : JetBoundOn k σ r f univ A) :
    JetBoundOn k σ r (fun x => ∫ y, f (g y + x) ∂law 1) univ A := by
  intro x hx
  have hb := (SmoothIntegrand.integralJetAt (smooth_shift hf hg) hx).bound (integrable_const A)
    (Eventually.of_forall fun y => h.shift (g y) x hx)
  simpa using hb

end

lemma smooth_aniso (hf : BoundedContDiff k f) (S : Mat d d) :
    SmoothIntegrand k (fun y x => f (-factor S y + x)) (law 1) univ :=
  smooth_shift hf (factor S).continuous.neg

lemma anisoHeat_jetOn (hf : BoundedContDiff k f) {σ r A : ℝ}
    (h : JetBoundOn k σ r f univ A) (S : Mat d d) :
    JetBoundOn k σ r (anisoHeat S f) univ A := by
  rw [aniso_shift]
  exact jetOn_shift_integral hf (factor S).continuous.neg h

lemma bc_anisoHeat (hf : BoundedContDiff k f) (S : Mat d d) : BoundedContDiff k (anisoHeat S f) :=
  ⟨_, anisoHeat_jetOn hf hf.bound S⟩

lemma iteratedFDeriv_anisoHeat (hf : BoundedContDiff k f) (S : Mat d d) :
    iteratedFDeriv ℝ k (anisoHeat S f) = anisoHeat S (iteratedFDeriv ℝ k f) := by
  funext x
  rw [aniso_shift, aniso_shift, (smooth_aniso hf S).iter_integral (mem_univ x) le_rfl]
  simp_rw [iteratedFDeriv_comp_add_left]

lemma continuousOn_aniso_comp (hf : BoundedContDiff 0 f) {X : Type} [TopologicalSpace X]
    {I : Set X} {S : X → Mat d d}
    (hS : ContinuousOn S I) (hpos : ∀ t ∈ I, 0 ≤ S t) :
    ContinuousOn (fun p : X × V d => anisoHeat (S p.1) f p.2) (I ×ˢ univ) :=
  (continuousOn_aniso hf).comp' (f := fun p : X × V d => (S p.1, p.2))
    (hS.prodMap continuousOn_id)
    (fun _ hp => ⟨hpos _ hp.1, mem_univ _⟩)

lemma cx_anisoHeat (hf : BoundedContDiff k f) {X : Type} [TopologicalSpace X]
    {I : Set X} {S : X → Mat d d}
    (hS : ContinuousOn S I) (hpos : ∀ t ∈ I, 0 ≤ S t) :
    SpatialContDiffOn k (fun t => anisoHeat (S t) f) (I ×ˢ univ) := by
  refine ⟨fun _ => (bc_anisoHeat hf _).contDiff.contDiffAt, ?_⟩
  intro i hi
  have hf' := hf.order (Nat.cast_le.mp hi)
  have hb : BoundedContDiff 0 (iteratedFDeriv ℝ i f) :=
    BoundedContDiffOn.iter (f := f) (k := 0) (m := i) (by simpa)
  simp_rw [iteratedFDeriv_anisoHeat hf']
  exact continuousOn_aniso_comp (f := iteratedFDeriv ℝ i f) hb hS hpos

lemma coordDivergence_anisoHeat {𝕜 : Type} [RCLike 𝕜]
    {f : V d → V d 𝕜} (hf : BoundedContDiff 1 f) (S : Mat d d) :
    coordDivergence (anisoHeat S f) = anisoHeat S (coordDivergence f) := by
  rw [aniso_shift, aniso_shift]
  funext x
  rw [op_integral coordDivergence_op (smooth_aniso hf S) (by simp)]
  simp_rw [coordDivergence_op.comp_add_left]

private lemma advect_twice (b : V d) (hf : ContDiff ℝ 2 f) (x) :
    advect (fun _ => b) (advect (fun _ => b) f) x =
      ∑ i, ∑ j, (b i * b j) • partialDeriv i (partialDeriv j f) x := by
  rw [advect]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have hz : partialDeriv i (fun _ : V d => b) = 0 := funext (partialDeriv_const i b)
  rw [partialDeriv_advect i (differentiableAt_const _) hf.contDiffAt,
    hz, advect_zero_left, Pi.zero_apply,
      zero_add, advect, Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [partialDeriv_comm j i hf.contDiffAt, smul_smul]

lemma matrixLap_factor (A : Mat d d) (hf : ContDiff ℝ 2 f) (x) :
    matrixLap (A * transp A) f x =
      ∑ i, advect (fun _ => A (unitVec i)) (advect (fun _ => A (unitVec i)) f) x := by
  simp_rw [matrixLap, mentry_mul, mentry_transp, advect_twice _ hf, Finset.sum_smul]
  symm
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun i _ => Finset.sum_comm)

lemma matrixLap_factor_coordLaplacian (A : Mat d d) (hf : ContDiff ℝ 2 f) (x) :
    matrixLap (A * transp A) f x = coordLaplacian (fun y => f (x + A y)) 0 := by
  rw [matrixLap_factor A hf, coordLaplacian]
  refine Finset.sum_congr rfl fun i _ => ?_
  let b := A (unitVec i)
  have he (g : V d → E) (hg : Differentiable ℝ g) :
      partialDeriv i (fun y => g (x + A y)) = (fun y => advect (fun _ => b) g (x + A y)) := by
    funext y
    have he' := A.differentiableAt (x := y)
    rw [partialDeriv_comp (f := fun y => x + A y) i (hg _)
      (he'.const_add x), advect_eq_fderiv, partialDeriv,
        fderiv_const_add, A.fderiv]
  have hg : ContDiff ℝ 1 (advect (fun _ => b) f) :=
    contDiff_advect contDiff_const hf (by decide)
  rw [he f (hf.differentiable (by decide)), he _ (hg.differentiable (by decide))]
  dsimp only
  rw [map_zero, add_zero]

end

/-! ## Differentiation in the matrix time

To differentiate up to the boundary of the cone of PSD matrices, we
first differentiate along positive rays. This is enough since any two
matrix times can be compared to a nearby later time.
-/

section Cone

open Metric

variable {X E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [PartialOrder X] [IsOrderedAddMonoid X] [IsOrderedModule ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Derivative candidate which works on positive rays. -/
def OnRays (f : X → E) (g : X → X →L[ℝ] E) : Prop :=
  ∀ ⦃x v⦄, 0 ≤ x → 0 ≤ v → ∀ t : ℝ, 0 < t →
    HasDerivAt (fun s => f (x + s • v)) (g (x + t • v) v) t

variable {f : X → E} {g : X → X →L[ℝ] E}

private lemma interval_mvt {u u' : ℝ → E} {C : ℝ}
    (hu : ContinuousOn u (Ici 0))
    (hd : ∀ t ∈ Ioc (0 : ℝ) 1, HasDerivAt u (u' t) t)
    (hb : ∀ t ∈ Ioc (0 : ℝ) 1, ‖u' t‖ ≤ C) :
    ‖u 1 - u 0‖ ≤ C := by
  have hs : MapsTo Neg.neg (Ico (-1) 0) (Ioc (0 : ℝ) 1) :=
    fun _ h => ⟨neg_pos.mpr h.2, neg_le.mp h.1⟩
  have hm := norm_image_sub_le_of_norm_deriv_right_le_segment
    (hu.comp continuous_neg.continuousOn (fun _ h => neg_nonneg.mpr h.2))
    (fun t h => ((hd _ (hs h)).scomp t (hasDerivAt_neg t)).hasDerivWithinAt)
    (fun t h => by simpa using hb _ (hs h)) 0 (right_mem_Icc.mpr (by norm_num))
  rw [norm_sub_rev]
  simpa using hm

lemma OnRays.error (hf : ContinuousOn f (Ici 0)) (h : OnRays f g)
    {S : Set X} (hS : Convex ℝ S) {C : ℝ} {L : X →L[ℝ] E}
    (hb : ∀ z, 0 ≤ z → z ∈ S → ‖g z - L‖ ≤ C)
    {x y : X} (hx : 0 ≤ x) (hxy : x ≤ y) (h₁ : x ∈ S) (h₂ : y ∈ S) :
    ‖(f y - L y) - (f x - L x)‖ ≤ C * ‖y - x‖ := by
  let p (t : ℝ) := x + t • (y - x)
  have hp (t) : HasDerivAt p (y - x) t := hasDerivAt_add_smul ..
  have hm : MapsTo p (Ici 0) (Ici 0) :=
    fun _ ht => add_nonneg hx (smul_nonneg ht (sub_nonneg.mpr hxy))
  have hc : ContinuousOn (fun t => f (p t) - L (p t)) (Ici 0) :=
    (hf.sub L.continuous.continuousOn).comp (fun t _ => (hp t).continuousAt.continuousWithinAt) hm
  have he : ‖(f (p 1) - L (p 1)) - (f (p 0) - L (p 0))‖ ≤ C * ‖y - x‖ := by
    refine interval_mvt (u' := fun t => (g (p t) - L) (y - x)) hc
      (fun t ht => (h hx (sub_nonneg.mpr hxy) t ht.1).sub
        (L.hasFDerivAt.comp_hasDerivAt t (hp t))) (fun t ht => ?_)
    exact ((g (p t) - L).le_opNorm _).trans (mul_le_mul_of_nonneg_right
      (hb _ (hm ht.1.le) (hS.add_smul_sub_mem h₁ h₂ (Ioc_subset_Icc_self ht))) (norm_nonneg _))
  simpa [p] using he

lemma OnRays.deriv (h : OnRays f g)
    (hf : ContinuousOn f (Ici 0)) (hg : ContinuousOn g (Ici 0))
    {x} (hx : 0 ≤ x)
    (hj : ∀ y, 0 ≤ y → ∃ z, x ≤ z ∧ y ≤ z ∧ ‖z - x‖ ≤ ‖y - x‖) :
    HasFDerivWithinAt f (g x) (Ici 0) x := by
  rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨r, hr, hb⟩ := Metric.continuousWithinAt_iff.mp (hg x hx) (ε / 3) (by positivity)
  have hb' : ∀ z, 0 ≤ z → z ∈ ball x r → ‖g z - g x‖ ≤ ε / 3 := by
    simp_rw [← dist_eq_norm]
    exact fun _ hz hz' => (hb hz hz').le
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x hr)] with y hy hy'
  obtain ⟨z, hxz, hyz, hz⟩ := hj y hy
  have hz' : z ∈ ball x r := by
    rw [mem_ball, dist_eq_norm] at hy' ⊢
    exact hz.trans_lt hy'
  have h₁ := h.error hf (convex_ball ..) hb' hx hxz (mem_ball_self hr) hz'
  have h₂ := h.error hf (convex_ball ..) hb' hy hyz hy' hz'
  have hn : ‖z - y‖ ≤ ‖y - x‖ + ‖y - x‖ := by
    simpa using (norm_sub_le (z - x) (y - x)).trans (add_le_add hz le_rfl)
  rw [map_sub]
  let R (z) := f z - (g x) z
  have he : f y - f x - ((g x) y - (g x) x) = (R z - R x) - (R z - R y) := by unfold R; abel
  rw [he]
  exact (norm_sub_le ..).trans ((add_le_add
    (h₁.trans (mul_le_mul_of_nonneg_left hz (by positivity)))
    (h₂.trans (mul_le_mul_of_nonneg_left hn (by positivity)))).trans_eq (by ring))

end Cone

variable {d : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {t : ℝ} {S T : Mat d d} {f : V d → E}

/-- Matrix Laplacian, bundled in the matrix argument. -/
def matrixL (f : V d → E) (x : V d) : Mat d d →L[ℝ] E :=
  ∑ i, ∑ j, ContinuousLinearMap.smulRightL ℝ (Mat d d) E (mentryCLM ℝ i j)
    (partialDeriv i (partialDeriv j f) x)

lemma matrixL_apply (f : V d → E) (x : V d) (G) :
    matrixL f x G = matrixLap G f x := by
  simp [matrixL, matrixLap]

lemma norm_matrixL (hf : ContDiff ℝ 2 f) (x : V d) :
    ‖matrixL f x‖ ≤ d * (d * ‖iteratedFDeriv ℝ 2 f x‖) := by
  refine (matrixL f x).opNorm_le_bound (by positivity) (fun G => ?_)
  rw [matrixL_apply, matrixLap, mul_assoc, mul_assoc]
  have h (i j) :
      ‖mentry G i j • partialDeriv i (partialDeriv j f) x‖ ≤ ‖iteratedFDeriv ℝ 2 f x‖ * ‖G‖ := by
    rw [norm_smul, mul_comm]
    exact mul_le_mul (norm_iteratedPartialDeriv_le [i, j] (by simpa using hf.contDiffAt (x := x)))
      (norm_mentry_le ..) (norm_nonneg _) (norm_nonneg _)
  simpa using norm_sum_le_of_le Finset.univ
    (fun i _ => norm_sum_le_of_le Finset.univ (fun j _ => h i j))

lemma continuousOn_iteratedPartialDeriv {X : Type} [TopologicalSpace X] {S : Set (X × V d)}
    {k : ℕ∞ω} {u : X → V d → E} (hu : SpatialContDiffOn k u S)
    (is : List (Fin d)) (hi : is.length ≤ k) :
    ContinuousOn (fun p => iteratedPartialDeriv is (u p.1) p.2) S := by
  let L := ContinuousMultilinearMap.apply ℝ (fun _ => V d) E (fun j => unitVec (is.get j))
  exact (L.continuous.comp_continuousOn (hu.cont _ hi)).congr
    (fun _ hp => iteratedPartialDeriv_eq_iteratedFDeriv is ((hu.smooth hp).of_le hi))

lemma continuousOn_matrixL {X : Type} [TopologicalSpace X] {S : Set (X × V d)}
    {u : X → V d → E} (hu : SpatialContDiffOn 2 u S) :
    ContinuousOn (fun p => matrixL (u p.1) p.2) S := by
  unfold matrixL
  refine continuousOn_finsetSum _ (fun i _ => continuousOn_finsetSum _ (fun j _ => ?_))
  exact (ContinuousLinearMap.smulRightL ℝ (Mat d d) E (mentryCLM ℝ i j)).continuous.comp_continuousOn
    (continuousOn_iteratedPartialDeriv hu [i, j] (by simp))

lemma psd_join (hS : 0 ≤ S) (hT : 0 ≤ T) :
    ∃ P, S ≤ P ∧ T ≤ P ∧ ‖P - S‖ ≤ ‖T - S‖ := by
  refine ⟨‖T - S‖ • (1 : Mat d d) + S,
    le_add_of_nonneg_left (psd_smul psd_one (norm_nonneg _)), ?_, ?_⟩
  · have h := lower_diff hT hS
    rw [norm_sub_rev, neg_smul] at h
    rw [add_comm]
    exact (neg_le_sub_iff_le_add.mp h)
  · rw [add_sub_cancel_right, norm_smul, norm_norm]
    exact mul_le_of_le_one_right (norm_nonneg _) ContinuousLinearMap.norm_id_le

lemma heat_affine (ht : 0 < t) (A : Mat d d) (x) (hf : Continuous f) :
    heat t (fun y => f (x + A y)) =
      (fun y => anisoHeat (t • (A * transp A)) f (x + A y)) := by
  funext y
  rw [aniso_eq ht A hf, heat_eq ht]
  simp_rw [map_sub, add_sub_assoc]


lemma derivative_ray (hf : BoundedContDiff 2 f) (hS : 0 ≤ S) (ht : 0 < t) (x) :
    HasDerivAt (fun r => anisoHeat (r • S) f x)
      (matrixL (anisoHeat (t • S) f) x S) t := by
  obtain ⟨A, rfl⟩ : ∃ A : Mat d d, A * transp A = S := ⟨factor S, factor_mul hS⟩
  rw [matrixL_apply, matrixLap_factor_coordLaplacian A (bc_anisoHeat hf _).contDiff]
  have hc := hf.contDiff.continuous
  rw [← heat_affine ht A x hc]
  have hm : MemLp (fun y => f (x + A y)) ⊤ volume :=
    memLp_top_of_bound (hc.comp (continuous_const.add A.continuous)).aestronglyMeasurable
      _ (Eventually.of_forall fun _ => hf.norm_le (mem_univ _))
  refine (evolutionOperator_heat.deriv ht le_top hm 0).congr_of_eventuallyEq ?_
  filter_upwards [eventually_gt_nhds ht] with r hr
  simp [heat_affine hr A x hc]

lemma aniso_onRays (hf : BoundedContDiff 2 f) (x) :
    OnRays (fun S => anisoHeat S f x) (fun S => matrixL (anisoHeat S f) x) := by
  intro S T hS hT t ht
  have he (r : ℝ) (hr : 0 < r) :
      anisoHeat (S + r • T) f = anisoHeat (r • T) (anisoHeat S f) := by
    rw [add_comm, anisoHeat_add (hf.order (by decide)) (psd_smul hT hr.le) hS]
  dsimp only
  rw [he t ht]
  refine (derivative_ray (bc_anisoHeat hf S) hT ht x).congr_of_eventuallyEq ?_
  filter_upwards [eventually_gt_nhds ht] with r hr
  rw [he r hr]

private lemma section_cont {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (u : X → Y → Z) {s : Set X}
    (hu : ContinuousOn (fun p => u p.1 p.2) (s ×ˢ univ)) (y : Y) :
    ContinuousOn (fun x => u x y) s :=
  hu.comp (continuousOn_id.prodMk continuousOn_const) (fun _ h => ⟨h, mem_univ _⟩)

lemma aniso_derivative (hf : BoundedContDiff 2 f) (hS : 0 ≤ S) (x) :
    HasFDerivWithinAt (fun T => anisoHeat T f x)
      (matrixL (anisoHeat S f) x) (Ici 0) S := by
  have hc : SpatialContDiffOn 2 (fun T => anisoHeat T f) (Ici 0 ×ˢ univ) :=
    cx_anisoHeat hf continuousOn_id (fun _ h => h)
  have hh := continuousOn_matrixL hc
  exact (aniso_onRays hf x).deriv
    (section_cont (fun T => anisoHeat T f) hc.continuousOn x)
    (section_cont (fun T => matrixL (anisoHeat T f)) hh x)
    hS (fun _ => psd_join hS)

lemma hasDeriv_anisoHeat (hf : BoundedContDiff 2 f) {S : ℝ → Mat d d} {G : Mat d d}
    {I : Set ℝ} (ht : t ∈ I) (hS : HasDerivWithinAt S G I t)
    (hpos : ∀ s ∈ I, 0 ≤ S s) (x) :
    HasDerivWithinAt (fun s => anisoHeat (S s) f x)
      (matrixLap G (anisoHeat (S t) f) x) I t := by
  rw [← matrixL_apply]
  exact (aniso_derivative hf (hpos t ht) x).comp_hasDerivWithinAt t hS (fun s hs => hpos s hs)

/-! ## Estimates for matrix diffusion -/

lemma anisoHeat_scalar [CompleteSpace E] (hf : BoundedContDiff 0 f) (ht : 0 ≤ t) :
    anisoHeat (t • 1) f = heat t f :=
  aniso_scalar hf.contDiff.continuous ht

lemma scalar_le_psd (hS : 0 ≤ S) {c : ℝ} (h : ∀ x, c * ‖x‖ ^ 2 ≤ inner ℝ (S x) x) :
    c • 1 ≤ S :=
  scalar_le_symm (symm_psd hS) h

lemma bc_zero (hf : Continuous f) {M : ℝ} (hb : ∀ x, ‖f x‖ ≤ M) : BoundedContDiff 0 f :=
  ⟨M, fun x _ => ⟨(contDiff_zero.mpr hf).contDiffAt, by simpa using hb x⟩⟩

lemma norm_iter_heat (k : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ {f : V d → E}, BoundedContDiff 0 f → ∀ {M : ℝ}, (∀ x, ‖f x‖ ≤ M) →
      ∀ {t : ℝ}, 0 < t → ∀ x, ‖iteratedFDeriv ℝ k (heat t f) x‖ ≤ C * (√t ^ k)⁻¹ * M := by
  choose C hC hb using fun is => integral_norm_iteratedPartialDeriv_gaussianKernel_le
    (𝕜 := ℝ) (d := d) is (le_refl 0) 1
  refine ⟨(∑ is ∈ pdLists d k, C is) + 1,
    add_pos_of_nonneg_of_pos (Finset.sum_nonneg (fun i _ => (hC i).le)) zero_lt_one, ?_⟩
  intro f hf M hm t ht x
  have hM := (norm_nonneg _).trans (hm 0)
  have hf' := bc_memLp hf
  have hs := evolutionOperator_heat.bc (z := t) ht le_top hf' k
  refine (norm_iteratedFDeriv_le_sum_iteratedPartialDeriv k hs.contDiff.contDiffAt).trans ?_
  rw [add_mul, add_mul]
  refine (le_add_of_le_of_nonneg ?_ (by positivity))
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun is hi => ?_
  have h := hb is (z := t) ht (sector_ofReal (𝕜 := ℝ) ht.le)
  simp only [Real.rpow_zero, one_mul, mem_pdLists.mp hi] at h
  rw [evolutionOperator_heat.iteratedPartialDeriv_eq (z := t) ht le_top hf']
  change ‖∫ y, iteratedPartialDeriv is (gaussianKernel t) y • f (x - y)‖ ≤ _
  refine (norm_integral_le_of_norm_le (h.1.mul_const M)
    (Eventually.of_forall fun y => by
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (hm _) (norm_nonneg _))).trans ?_
  rw [integral_mul_const]
  refine (mul_le_mul_of_nonneg_right h.2 hM).trans_eq ?_
  rw [show RCLike.re t = t from rfl, zero_sub, neg_div, Real.rpow_neg ht.le,
      show (k : ℝ) / 2 = 1 / 2 * (k : ℝ) by ring, Real.rpow_mul ht.le,
      Real.rpow_natCast, Real.sqrt_eq_rpow]

/-- Global continuity bound for bounded Hessian input. -/
lemma aniso_lipschitz (hf : BoundedContDiff 2 f) {B : ℝ} (hb : ∀ x, ‖iteratedFDeriv ℝ 2 f x‖ ≤ B)
    (hS : 0 ≤ S) (hT : 0 ≤ T) (x) :
    ‖anisoHeat S f x - anisoHeat T f x‖ ≤ (d * (d * B)) * ‖S - T‖ := by
  refine (convex_Ici (0 : Mat d d)).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f := fun U => anisoHeat U f x)
    (fun U hU => aniso_derivative hf hU x) (fun U _ => ?_) hT hS
  refine (norm_matrixL (bc_anisoHeat hf U).contDiff x).trans ?_
  rw [iteratedFDeriv_anisoHeat hf]
  gcongr
  exact norm_anisoHeat_le hb _ _

section
variable [CompleteSpace E]

lemma peel (hf : BoundedContDiff 0 f) (ht : 0 < t) (hS : t • 1 ≤ S) :
    anisoHeat S f = heat t (anisoHeat (S - t • 1) f) ∧
    anisoHeat S f = anisoHeat (S - t • 1) (heat t f) := by
  have hp := psd_smul (psd_one (d := d)) ht.le
  have hq := sub_nonneg.mpr hS
  constructor
  · rw [← aniso_scalar (bc_anisoHeat hf _).contDiff.continuous ht.le, ← anisoHeat_add hf hp hq,
        add_sub_cancel]
  · rw [← aniso_scalar hf.contDiff.continuous ht.le, ← anisoHeat_add hf hq hp, sub_add_cancel]

lemma contDiff_anisoHeat (hf : BoundedContDiff 0 f) (ht : 0 < t) (hS : t • 1 ≤ S) :
    ContDiff ℝ ∞ (anisoHeat S f) := by
  rw [(peel hf ht hS).1]
  exact evolutionOperator_heat.smooth ht le_top (bc_memLp (bc_anisoHeat hf _))

lemma iteratedFDeriv_anisoHeat_le (k : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ {f : V d → E}, Continuous f → ∀ {M : ℝ}, (∀ x, ‖f x‖ ≤ M) →
      ∀ {S : Mat d d} {t : ℝ}, 0 < t → t • 1 ≤ S → ∀ x,
        ‖iteratedFDeriv ℝ k (anisoHeat S f) x‖ ≤ C * (√t ^ k)⁻¹ * M := by
  obtain ⟨C, hC, hb⟩ := norm_iter_heat (d := d) (E := E) k
  refine ⟨C, hC, ?_⟩
  intro f hc M hm S t ht hS x
  have hf := bc_zero hc hm
  rw [(peel hf ht hS).1]
  exact hb (bc_anisoHeat hf _) (norm_anisoHeat_le hm _) ht x

lemma norm_anisoHeat_sub_heat_le : ∃ C : ℝ, 0 < C ∧
    ∀ {f : V d → E}, Continuous f → ∀ {M : ℝ}, (∀ x, ‖f x‖ ≤ M) →
      ∀ {S : Mat d d} {t δ : ℝ}, 0 ≤ S → 0 < t → δ ≤ 1 / 2 →
        ‖S - t • 1‖ ≤ δ * t → ∀ x,
          ‖anisoHeat S f x - heat t f x‖ ≤ C * δ * M := by
  obtain ⟨B, hB, hb⟩ := norm_iter_heat (d := d) (E := E) 2
  let C := (d : ℝ) ^ 2 * B * 2
  refine ⟨max 1 C, by unfold C; positivity, ?_⟩
  intro f hc M hm S t δ hS ht hδ hn x
  have hδ0 : 0 ≤ δ := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans hn) ht
  have hM := (norm_nonneg _).trans (hm x)
  have hf := bc_zero hc hm
  have ho := psd_one (d := d)
  have ht' := half_pos ht
  have h₁ : (t / 2) • 1 ≤ S := by
    rw [← sub_le_sub_iff_right (t • 1), ← sub_smul]
    refine le_trans ?_ (lower_diff (psd_smul ho ht.le) hS)
    exact smul_le_smul_of_nonneg_right (by
      linarith only [hn, mul_le_mul_of_nonneg_right hδ ht.le]) ho
  have h₂ : (t / 2) • (1 : Mat d d) ≤ t • 1 :=
    smul_le_smul_of_nonneg_right (half_le_self ht.le) ho
  rw [← aniso_scalar hc ht.le, (peel hf ht' h₁).2, (peel hf ht' h₂).2]
  have hg := evolutionOperator_heat.bc (z := t / 2) ht' le_top (bc_memLp hf) 2
  refine (aniso_lipschitz hg (hb hf hm ht') (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂) x).trans ?_
  rw [Real.sq_sqrt ht'.le, sub_sub_sub_cancel_right]
  calc
    _ ≤ _ * (δ * t) := mul_le_mul_of_nonneg_left hn (by positivity)
    _ = C * δ * M := by unfold C; field_simp
    _ ≤ _ := by gcongr; exact le_max_right ..

end

lemma gaussianKernel_tail (ht : 0 < t) (y : V d) {R : ℝ}
    (hR : 16 + d ≤ R) (hy : R ≤ ‖y‖ / √t) :
    gaussianKernel t y ≤ gaussianKernel (4 * t) y * Real.exp (-R) := by
  let u := ‖y‖ / √t
  have he : (d : ℝ) + -‖y‖ ^ 2 / (4 * t) ≤ -‖y‖ ^ 2 / (4 * (4 * t)) + -R := by
    have heq : u ^ 2 * t = ‖y‖ ^ 2 := by
      rw [show u ^ 2 = ‖y‖ ^ 2 / t by rw [← Real.sq_sqrt ht.le, ← div_pow]]
      field_simp
    have hu : 16 ≤ u := ((le_add_of_nonneg_right (Nat.cast_nonneg _)).trans hR).trans hy
    rw [← heq, ← neg_mul, mul_div_mul_right _ _ ht.ne', ← mul_assoc (4 : ℝ),
        mul_div_mul_right _ _ ht.ne']
    change R ≤ u at hy
    linarith only [hR, hy, mul_le_mul_of_nonneg_right hu (by linarith only [hu])]
  have ha : (2 : ℝ) ^ d ≤ Real.exp d := by
    simpa [← Real.exp_nat_mul] using pow_le_pow_left₀
      (by norm_num) (show (2 : ℝ) ≤ Real.exp 1 by linarith only [Real.add_one_le_exp 1]) d
  have hs : (√(4 * π * t))⁻¹ = (√(4 * π * (4 * t)))⁻¹ * 2 := by
    rw [mul_left_comm (4 * π) 4, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
        show √(4 : ℝ) = 2 by rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]; norm_num]
    field_simp
  rw [gaussianKernel_real, gaussianKernel_real, hs, mul_pow, mul_assoc,
      mul_assoc _ _ (Real.exp (-R)), ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (mul_le_mul_of_nonneg_right ha (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add]
  exact Real.exp_le_exp.mpr he

lemma heat_tail : ∃ C : ℝ, 0 < C ∧
    ∀ {f : V d → E} {M : ℝ}, (∀ x, ‖f x‖ ≤ M) →
      ∀ {x : V d} {t r : ℝ}, 0 < t → C ≤ r / √t →
        (∀ y ∈ Metric.ball x r, f y = 0) →
        ‖heat t f x‖ ≤ Real.exp (-(r / √t)) * M := by
  refine ⟨16 + d, by positivity, ?_⟩
  intro f M hm x t r ht hr hz
  have hs : 0 < 4 * t := by positivity
  have hM := (norm_nonneg _).trans (hm x)
  have hi : Integrable (gaussianKernel (d := d) (4 * t)) :=
    integrable_gaussianKernel hs
  rw [heat_eq ht]
  refine (norm_integral_le_of_norm_le ((hi.mul_const (Real.exp (-(r / √t)))).mul_const M)
    (Eventually.of_forall fun y => ?_)).trans ?_
  · have hy := gaussianKernel_nonneg (4 * t) y
    rcases lt_or_ge ‖y‖ r with h | h
    · rw [hz _ (by simpa [Metric.mem_ball, dist_eq_norm, sub_right_comm x y] using h),
          smul_zero, norm_zero]
      positivity
    · rw [norm_smul, Real.norm_of_nonneg (gaussianKernel_nonneg ..)]
      exact mul_le_mul (gaussianKernel_tail ht y hr (by gcongr)) (hm _)
        (norm_nonneg _) (by positivity)
  · rw [integral_mul_const, integral_mul_const, integral_gaussianKernel hs, one_mul]

end KernelOperators

export KernelOperators (anisoHeat_jetOn iteratedFDeriv_anisoHeat cx_anisoHeat hasDeriv_anisoHeat
  contDiff_anisoHeat iteratedFDeriv_anisoHeat_le norm_anisoHeat_sub_heat_le matrixLap_factor
  coordDivergence_anisoHeat heat_tail anisoHeat_scalar scalar_le_psd bc_anisoHeat)

end HeatKernel

end

end OAI.Analysis
