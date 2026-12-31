module

public import OAI.Analysis.Calculus.JointSpatial.Calculus
public import OAI.Analysis.NormEstimates.ScopedInstances
public import Mathlib.Analysis.Calculus.ParametricIntegral
import OAI.Analysis.Calculus.JetBounds.Limit

/-!
# Differentiating under the integral

`SmoothIntegrand k f μ S`: spatially C^k for almost every parameter on the
open set `S`, with local integrable bounds for each spatial derivative.
Differentiation under the integral is valid at all orders through `k`.

Also:
* A criterion (`SmoothIntegrand`) via compactness, including
  integrable kernels acting on a `SpatialContDiffOn` family on a compact set.
* Continuity in parameters, also for an integral with moving endpoint.

For jet bounds see `JetBounds.Integral`.
-/

open OAI.Analysis.Calculus.JetBounds
open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis.Calculus

@[expose] public noncomputable section

open Filter Set
open scoped Topology ContDiff NormEstimates.FastNormed

namespace JointSpatial

open _root_.MeasureTheory

variable {A E F : Type*} [MeasurableSpace A] {μ : Measure A}

/-! ## Local domination -/

section Domination
variable [TopologicalSpace E] [NormedAddCommGroup F] {f : A → E → F}
  {S : Set E} {x : E}

/-- Measurability in parameter and integrable bound locally uniform in space. -/
structure DominatedOn (f : A → E → F) (μ : Measure A) (S : Set E) : Prop where
  meas : ∀ x ∈ S, AEStronglyMeasurable (fun a => f a x) μ
  bound : ∀ x ∈ S, ∃ U ∈ 𝓝[S] x, ∃ B : A → ℝ, Integrable B μ ∧
    ∀ᵐ a ∂μ, ∀ y ∈ U, ‖f a y‖ ≤ B a

lemma DominatedOn.integrable (hf : DominatedOn f μ S) (hx : x ∈ S) :
    Integrable (fun a => f a x) μ := by
  obtain ⟨_, hU, _, hi, hb⟩ := hf.bound x hx
  exact hi.mono' (hf.meas x hx)
    (hb.mono fun _ h => h x (mem_of_mem_nhdsWithin hx hU))

lemma DominatedOn.continuousWithinAt [NormedSpace ℝ F] [FirstCountableTopology E]
    (hf : DominatedOn f μ S) (hx : x ∈ S)
    (hc : ∀ᵐ a ∂μ, ContinuousWithinAt (f a) S x) :
    ContinuousWithinAt (fun x => ∫ a, f a x ∂μ) S x := by
  obtain ⟨_, hU, _, hi, hb⟩ := hf.bound x hx
  refine continuousWithinAt_of_dominated
    (eventually_mem_nhdsWithin.mono hf.meas) ?_ hi hc
  filter_upwards [hU] with y hy
  exact hb.mono fun _ h => h y hy

lemma DominatedOn.of_bound
    (hm : ∀ x ∈ S, AEStronglyMeasurable (fun a => f a x) μ)
    {B : A → ℝ} (hi : Integrable B μ)
    (hb : ∀ᵐ a ∂μ, ∀ x ∈ S, ‖f a x‖ ≤ B a) :
    DominatedOn f μ S :=
  ⟨hm, fun _ _ => ⟨S, self_mem_nhdsWithin, B, hi, hb⟩⟩

lemma DominatedOn.mono_measure (hf : DominatedOn f μ S) {ν : Measure A} (h : ν ≤ μ) :
    DominatedOn f ν S := by
  refine ⟨fun x hx => (hf.meas x hx).mono_measure h, ?_⟩
  intro x hx
  obtain ⟨_, hU, _, hi, hb⟩ := hf.bound x hx
  exact ⟨_, hU, _, hi.mono_measure h, ae_mono h hb⟩

end Domination

section Operations
variable {X : Type*} [TopologicalSpace X] [NormedAddCommGroup E] [NormedAddCommGroup F]

namespace DominatedOn

variable {f g : A → X → E} {S : Set X}

theorem ae_congr (hf : DominatedOn f μ S)
    (he : ∀ᵐ a ∂μ, EqOn (f a) (g a) S) : DominatedOn g μ S := by
  refine ⟨fun x hx => (hf.meas x hx).congr (he.mono fun _ h => h hx), ?_⟩
  intro x hx
  obtain ⟨U, hU, B, hB, hb⟩ := hf.bound x hx
  refine ⟨U ∩ S, inter_mem hU self_mem_nhdsWithin, B, hB, ?_⟩
  filter_upwards [he, hb] with a he₁ h y hy
  rw [← he₁ hy.2]
  exact h y hy.1

theorem add (hf : DominatedOn f μ S) (hg : DominatedOn g μ S) :
    DominatedOn (fun a x => f a x + g a x) μ S := by
  refine ⟨fun x hx => (hf.meas x hx).add (hg.meas x hx), ?_⟩
  intro x hx
  obtain ⟨U, hU, B, hB, hb⟩ := hf.bound x hx
  obtain ⟨V, hV, C, hC, hc⟩ := hg.bound x hx
  refine ⟨U ∩ V, inter_mem hU hV, B + C, hB.add hC, ?_⟩
  filter_upwards [hb, hc] with a h h' y hy
  exact (norm_add_le ..).trans (add_le_add (h y hy.1) (h' y hy.2))

theorem sum {ι : Type*} {f : ι → A → X → E} (s : Finset ι)
    (hf : ∀ i ∈ s, DominatedOn (f i) μ S) :
    DominatedOn (fun a x => ∑ i ∈ s, f i a x) μ S := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp_rw [Finset.sum_empty]
    exact of_bound (fun _ _ => aestronglyMeasurable_const) (integrable_zero ..) (by simp)
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    rw [Finset.forall_mem_insert] at hf
    exact hf.1.add (ih hf.2)

theorem comp_clm {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [NormedSpace 𝕜 E] [NormedSpace 𝕜 F] (hf : DominatedOn f μ S) (L : E →L[𝕜] F) :
    DominatedOn (fun a x => L (f a x)) μ S := by
  refine ⟨fun x hx => L.continuous.comp_aestronglyMeasurable (hf.meas x hx), ?_⟩
  intro x hx
  obtain ⟨U, hU, B, hB, hb⟩ := hf.bound x hx
  refine ⟨U, hU, _, hB.const_mul ‖L‖, ?_⟩
  exact hb.mono fun _ h y hy => (L.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (h y hy) (norm_nonneg _))

end DominatedOn
end Operations

/-! ## Smoothness -/

section Smooth

variable [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {f : A → E → F}
  {S : Set E} {x : E} {k : ℕ∞ω}

private theorem DominatedOn.deriv
    {g : A → E → E →L[ℝ] F}
    (hf : DominatedOn f μ S) (hg : DominatedOn g μ S)
    (hx : S ∈ 𝓝 x) (h : ∀ᵐ a ∂μ, ∀ y ∈ S, HasFDerivAt (f a) (g a y) y) :
    HasFDerivAt (fun y => ∫ a, f a y ∂μ) (∫ a, g a x ∂μ) x := by
  have hx' := mem_of_mem_nhds hx
  obtain ⟨_, hU, _, hB, hb⟩ := hg.bound x hx'
  rw [nhdsWithin_eq_nhds.mpr hx] at hU
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le (inter_mem hx hU)
    (mem_of_superset hx hf.meas) (hf.integrable hx') (hg.meas x hx')
    (hb.mono fun _ ha y hy => ha y hy.2) hB (h.mono fun _ ha y hy => ha y hy.1)

structure SmoothIntegrand (k : ℕ∞ω) (f : A → E → F) (μ : Measure A) (S : Set E) : Prop where
  order : k ≤ ∞
  isOpen : IsOpen S
  smooth : ∀ᵐ a ∂μ, ∀ x ∈ S, ContDiffAt ℝ k (f a) x
  dom : ∀ i : ℕ, i ≤ k → DominatedOn (fun a => iteratedFDeriv ℝ i (f a)) μ S

namespace SmoothIntegrand

lemma iter_integrable (hf : SmoothIntegrand k f μ S) (hx : x ∈ S)
    {i : ℕ} (hi : i ≤ k) :
    Integrable (fun a => iteratedFDeriv ℝ i (f a) x) μ :=
  (hf.dom i hi).integrable hx

lemma integrable (hf : SmoothIntegrand k f μ S) (hx : x ∈ S) :
    Integrable (fun a => f a x) μ := by
  rw [← (continuousMultilinearCurryFin0 ℝ E F).symm.toContinuousLinearEquiv.integrable_comp_iff]
  simpa [iteratedFDeriv_zero_eq_comp] using hf.iter_integrable hx (i := 0) (by simp)

private theorem integral_iso (L : E ≃ₗᵢ[ℝ] F) (g : A → E) :
    L (∫ a, g a ∂μ) = ∫ a, L (g a) ∂μ :=
  (L.toContinuousLinearEquiv.integral_comp_comm g).symm

private theorem through (hf : SmoothIntegrand k f μ S) :
    ContDiffOn ℝ k (fun y => ∫ a, f a y ∂μ) S ∧ ∀ i : ℕ, i ≤ k → EqOn
      (iteratedFDeriv ℝ i (fun y => ∫ a, f a y ∂μ))
      (fun y => ∫ a, iteratedFDeriv ℝ i (f a) y ∂μ) S := by
  refine of_iter_tower (hf.order.trans_lt (by simp)).ne hf.isOpen _ ?_ ?_ ?_
  · intro x _
    rw [integral_iso]
    simp_rw [iterBase_eq]
  · intro i hi x hx
    exact (hf.dom i hi).continuousWithinAt hx
      (hf.smooth.mono fun _ h => ((h x hx).continuousAt_iteratedFDeriv hi).continuousWithinAt)
  · intro i hi x hx
    rw [integral_iso]
    have hd := hf.dom _ (ENat.add_one_natCast_le_withTop_of_lt hi)
    exact (hf.dom i hi.le).deriv
      (hd.comp_clm (iterPeel E F i).toLinearIsometry.toContinuousLinearMap)
      (hf.isOpen.mem_nhds hx) (hf.smooth.mono fun _ h y hy => iterHasDeriv (h y hy) hi)

theorem contDiffAt (hf : SmoothIntegrand k f μ S) (hx : x ∈ S) :
    ContDiffAt ℝ k (fun y => ∫ a, f a y ∂μ) x :=
  hf.through.1.contDiffAt (hf.isOpen.mem_nhds hx)

theorem iter_integral (hf : SmoothIntegrand k f μ S) (hx : x ∈ S)
    {i : ℕ} (hi : i ≤ k) :
    iteratedFDeriv ℝ i (fun y => ∫ a, f a y ∂μ) x =
      ∫ a, iteratedFDeriv ℝ i (f a) x ∂μ :=
  hf.through.2 _ hi hx

end SmoothIntegrand
end Smooth

/-! ## Compact parameter and weights -/

section Compact

variable [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

variable {P : Type*} [MeasurableSpace P]
variable {μ : Measure P}
variable [TopologicalSpace P] [T2Space P] [OpensMeasurableSpace P]
  {T : Type*} [TopologicalSpace T] {I : Set T} {U : Set P}
variable {K : P → F →L[ℝ] G}

omit [T2Space P] [OpensMeasurableSpace P] [MeasurableSpace P] [NormedSpace ℝ F] in
private theorem compact_equicont {g : P → T → F} (hU : IsCompact U)
    (hg : ContinuousOn (Function.uncurry g) (U ×ˢ I)) {t : T} (ht : t ∈ I)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in 𝓝[I] t, ∀ p ∈ U, dist (g p s) (g p t) < ε := by
  have hc : ContinuousOn (Function.uncurry (fun s p => g p s)) (I ×ˢ U) :=
    hg.comp (continuousOn_snd.prodMk continuousOn_fst) (fun _ h => ⟨h.2, h.1⟩)
  obtain ⟨w, hw, h⟩ := hU.mem_uniformity_of_prod hc ht (Metric.dist_mem_uniformity hε)
  exact eventually_of_mem hw h

private theorem dom_cont_weighted {g : P → T → F} {w : P → T → G}
    (hU : IsCompact U) (hg : ContinuousOn (Function.uncurry g) (U ×ˢ I))
    (hK : IntegrableOn K U μ)
    (hw : ∀ t ∈ I, ∀ p ∈ U, w p t = K p (g p t)) :
    DominatedOn w (μ.restrict U) I ∧ ContinuousOn (fun t => ∫ p in U, w p t ∂μ) I := by
  have hu := ae_restrict_mem (μ := μ) hU.measurableSet
  have hc : ∀ t ∈ I, ContinuousOn (fun p => g p t) U :=
    fun _ ht => hg.comp (continuousOn_id.prodMk continuousOn_const) (fun _ hp => ⟨hp, ht⟩)
  have hd : DominatedOn w (μ.restrict U) I := by
    constructor
    · intro t ht
      have co : Continuous (fun q : (F →L[ℝ] G) × F => q.1 q.2) :=
        continuous_fst.clm_apply continuous_snd
      exact (co.comp_aestronglyMeasurable (hK.1.prodMk
        ((hc t ht).aestronglyMeasurable_of_isCompact hU hU.measurableSet))).congr
        (hu.mono fun p hp => (hw t ht p hp).symm)
    · intro t ht
      obtain ⟨C, hC⟩ := hU.exists_bound_of_continuousOn (hc t ht)
      refine ⟨_, inter_mem self_mem_nhdsWithin (compact_equicont hU hg ht zero_lt_one),
        _, hK.norm.mul_const (1 + C), hu.mono fun p hp s hs => ?_⟩
      rw [hw s hs.1 p hp]
      refine ((K p).le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg (K p)))
      exact (norm_le_norm_sub_add _ (g p t)).trans
        (add_le_add ((dist_eq_norm ..).ge.trans (hs.2 p hp).le) (hC p hp))
  refine ⟨hd, fun t ht => Metric.continuousWithinAt_iff'.mpr fun ε hε => ?_⟩
  obtain ⟨δ, hδ, h⟩ := exists_pos_mul_lt hε (∫ p in U, ‖K p‖ ∂μ)
  filter_upwards [compact_equicont hU hg ht hδ, self_mem_nhdsWithin] with s he hs
  rw [← integral_mul_const] at h
  rw [dist_eq_norm, ← integral_sub (hd.integrable hs) (hd.integrable ht)]
  refine (norm_integral_le_of_norm_le (hK.norm.mul_const δ) (hu.mono fun p hp => ?_)).trans_lt h
  rw [hw s hs p hp, hw t ht p hp, ← map_sub]
  exact ((K p).le_opNorm _).trans (mul_le_mul_of_nonneg_left
    ((dist_eq_norm ..).ge.trans (he p hp).le) (norm_nonneg (K p)))

omit [OpensMeasurableSpace P] [T2Space P] in
private lemma int_id [IsFiniteMeasureOnCompacts μ] (hU : IsCompact U) :
    IntegrableOn (fun _ => ContinuousLinearMap.id ℝ F) U μ :=
  integrableOn_const hU.measure_ne_top

theorem continuousOn_compact_integral
    [IsFiniteMeasureOnCompacts μ] {g : P → T → F} (hU : IsCompact U)
    (hg : ContinuousOn (Function.uncurry g) (U ×ˢ I)) :
    ContinuousOn (fun t => ∫ p in U, g p t ∂μ) I :=
  (dom_cont_weighted (K := fun _ => .id ℝ F) hU hg
    (int_id hU) (fun _ _ _ _ => rfl)).2

variable [NormedAddCommGroup E] [NormedSpace ℝ E] {f : P → E → F} {V : Set E}
variable {m : ℕ∞ω}

private theorem dom_cont_bilin {g : P → T → F} {w : P → T → G} {k : P → E}
    (L : E →L[ℝ] F →L[ℝ] G)
    (hU : IsCompact U) (hg : ContinuousOn (Function.uncurry g) (U ×ˢ I))
    (hK : IntegrableOn k U μ)
    (hw : ∀ t ∈ I, ∀ p ∈ U, w p t = L (k p) (g p t)) :
    DominatedOn w (μ.restrict U) I ∧ ContinuousOn (fun t => ∫ p in U, w p t ∂μ) I :=
  dom_cont_weighted hU hg (K := fun p => L (k p)) (L.integrable_comp hK) hw

/-- Version where the variable t controls both spatial center X(t) and function family. -/
private theorem iter_weighted {g : P → T → E → F} {X : T → E}
    {i : ℕ} (hU : IsCompact U)
    (hc : ContinuousOn (Function.uncurry (fun p t => iteratedFDeriv ℝ i (g p t) (X t))) (U ×ˢ I))
    (hd : ∀ t ∈ I, ∀ p ∈ U, ContDiffAt ℝ i (g p t) (X t))
    (hK : IntegrableOn K U μ) :
    let w p t := iteratedFDeriv ℝ i (fun y => K p (g p t y)) (X t)
    DominatedOn w (μ.restrict U) I ∧ ContinuousOn (fun t => ∫ p in U, w p t ∂μ) I := by
  let L : (F →L[ℝ] G) →L[ℝ] (E [×i]→L[ℝ] F) →L[ℝ] E [×i]→L[ℝ] G :=
    ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ => E) F G
  refine dom_cont_bilin (E := F →L[ℝ] G) (F := E [×i]→L[ℝ] F) (G := E [×i]→L[ℝ] G)
    L hU hc (k := K) hK ?_
  intro t ht p hp
  dsimp only [L]
  rw [ContinuousLinearMap.compContinuousMultilinearMapL_apply]
  exact (K p).iteratedFDeriv_comp_left (hd t ht p hp) le_rfl

theorem SpatialContDiffOn.weightedSmooth (hf : SpatialContDiffOn m f (U ×ˢ V)) (hm : m ≤ ∞)
    (hU : IsCompact U) (hV : IsOpen V) (hK : IntegrableOn K U μ) :
    SmoothIntegrand m (fun p y => K p (f p y)) (μ.restrict U) V :=
  ⟨hm, hV,
   (ae_restrict_mem hU.measurableSet).mono fun p hp y hy =>
     (K p).contDiff.comp_contDiffAt y (hf.smooth ⟨hp, hy⟩),
   fun i hi => (iter_weighted (g := fun p _ => f p) (X := id) hU (hf.cont i hi)
     (fun _ hy _ hp => (hf.smooth ⟨hp, hy⟩).of_le hi) hK).1⟩

theorem SpatialContDiffOn.weighted_param {f : P × T → E → F}
    (hf : SpatialContDiffOn m f ((U ×ˢ I) ×ˢ V))
    (hm : m ≤ ∞) (hU : IsCompact U) (hV : IsOpen V) (hK : IntegrableOn K U μ) :
    SpatialContDiffOn m (fun t x => ∫ p in U, K p (f (p, t) x) ∂μ) (I ×ˢ V) := by
  have ht : ∀ t ∈ I, SmoothIntegrand m (fun p y => K p (f (p, t) y)) (μ.restrict U) V :=
    fun t ht => (hf.param (S' := U ×ˢ V) (fun p => (p, t))
      (continuousOn_fst.prodMk continuousOn_const) (fun _ h => ⟨⟨h.1, ht⟩, h.2⟩)).weightedSmooth
      hm hU hV hK
  refine ⟨fun h => (ht _ h.1).contDiffAt h.2, fun i hi => ?_⟩
  refine (iter_weighted (I := I ×ˢ V) (i := i) (g := fun p z => f (p, z.1)) (X := Prod.snd)
    hU ?_ (fun _ hz _ hp => (hf.smooth ⟨⟨hp, hz.1⟩, hz.2⟩).of_le hi) hK).2.congr
    (fun _ hz => (ht _ hz.1).iter_integral hz.2 hi)
  exact (hf.cont i hi).comp
    ((continuousOn_fst.prodMk continuousOn_snd.fst).prodMk continuousOn_snd.snd)
    (fun _ h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩)

variable (μ) in
theorem SpatialContDiffOn.integral_param [IsFiniteMeasureOnCompacts μ]
    {f : P × T → E → F} (hf : SpatialContDiffOn m f ((U ×ˢ I) ×ˢ V))
    (hm : m ≤ ∞) (hU : IsCompact U) (hV : IsOpen V) :
    SpatialContDiffOn m (fun t x => ∫ p in U, f (p, t) x ∂μ) (I ×ˢ V) :=
  hf.weighted_param (K := fun _ => .id ℝ F) hm hU hV (int_id hU)

end Compact

variable [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {f : A → E → F}
  {S : Set E} {x : E} {k : ℕ∞ω}

lemma SmoothIntegrand.mono_measure (hf : SmoothIntegrand k f μ S) {ν : Measure A} (h : ν ≤ μ) :
    SmoothIntegrand k f ν S :=
  ⟨hf.order, hf.isOpen, ae_mono h hf.smooth, fun i hi => (hf.dom i hi).mono_measure h⟩

lemma SmoothIntegrand.of_le {j : ℕ∞ω} (hf : SmoothIntegrand k f μ S) (hle : j ≤ k) :
    SmoothIntegrand j f μ S :=
  ⟨hle.trans hf.order, hf.isOpen, hf.smooth.mono (fun _ h x hx => (h x hx).of_le hle),
    fun i hi => hf.dom i (hi.trans hle)⟩

lemma SpatialContDiffOn.smoothIntegrand [TopologicalSpace A] [T2Space A] [OpensMeasurableSpace A]
    [IsFiniteMeasureOnCompacts μ] {K : Set A}
    (hf : SpatialContDiffOn k f (K ×ˢ S)) (hk : k ≤ ∞) (hK : IsCompact K) (hS : IsOpen S) :
    SmoothIntegrand k f (μ.restrict K) S :=
  hf.weightedSmooth (K := fun _ => .id ℝ F) hk hK hS (int_id hK)

/-! ## Intervals -/

section Interval

variable {v : ℝ → E → F} {ν : Measure ℝ} {a b s t : ℝ}

lemma SmoothIntegrand.contDiffAt_interval
    (h : SmoothIntegrand k v (ν.restrict (uIoc s t)) S) (hx : x ∈ S) :
    ContDiffAt ℝ k (fun y => ∫ r in s..t, v r y ∂ν) x := by
  rcases le_total s t with hst | hst
  · simpa only [intervalIntegral.integral_of_le hst, uIoc_of_le hst] using h.contDiffAt hx
  · simp only [intervalIntegral.integral_of_ge hst, ← uIoc_of_ge hst]
    exact (h.contDiffAt hx).neg

lemma SmoothIntegrand.iter_interval
    (h : SmoothIntegrand k v (ν.restrict (uIoc s t)) S) (hx : x ∈ S)
    {i : ℕ} (hi : i ≤ k) :
    iteratedFDeriv ℝ i (fun y => ∫ r in s..t, v r y ∂ν) x =
      ∫ r in s..t, iteratedFDeriv ℝ i (v r) x ∂ν := by
  rcases le_total s t with hst | hst
  · simp only [intervalIntegral.integral_of_le hst, ← uIoc_of_le hst, h.iter_integral hx hi]
  · simp only [intervalIntegral.integral_of_ge hst, ← uIoc_of_ge hst]
    rw [← h.iter_integral hx hi]
    exact congrFun iteratedFDeriv_neg x

lemma SpatialContDiffOn.smoothIntegrand_interval [IsFiniteMeasureOnCompacts ν]
    (h : SpatialContDiffOn k v (uIcc s t ×ˢ S)) (hk : k ≤ ∞) (hS : IsOpen S) :
    SmoothIntegrand k v (ν.restrict (uIoc s t)) S :=
  (h.smoothIntegrand hk isCompact_uIcc hS).mono_measure
    (Measure.restrict_mono uIoc_subset_uIcc le_rfl)

variable {X : Type*} [TopologicalSpace X] {U : Set X}

omit [NormedSpace ℝ F] in
lemma DominatedOn.norm_base_sub {v : A → X → F}
    (h : DominatedOn v μ U) {x : X} (hx : x ∈ U) :
    DominatedOn (fun a y => ‖v a x - v a y‖) μ U := by
  refine ⟨fun y hy => ((h.meas x hx).sub (h.meas y hy)).norm, ?_⟩
  intro y hy
  obtain ⟨W, hW, B, hB, hb⟩ := h.bound y hy
  refine ⟨W, hW, _, (h.integrable hx).norm.add hB, ?_⟩
  exact hb.mono fun a ha z hz => by
    rw [norm_norm]
    exact (norm_sub_le ..).trans (add_le_add le_rfl (ha z hz))

variable [NullSingletonClass ν]

lemma DominatedOn.continuousOn_primitive [FirstCountableTopology X] {v : ℝ → X → F}
    (h : DominatedOn v (ν.restrict (uIoc a b)) U)
    (hc : ∀ᵐ r ∂ν.restrict (uIoc a b), ContinuousOn (v r) U) (hs : s ∈ uIcc a b) :
    ContinuousOn (fun p => ∫ r in s..p.1, v r p.2 ∂ν) (uIcc a b ×ˢ U) := by
  have hi (x : X) (hx : x ∈ U) : IntervalIntegrable (fun r => v r x) ν a b :=
    intervalIntegrable_iff.mpr (h.integrable hx)
  intro p hp
  have h₁ := (intervalIntegral.continuousOn_primitive_interval' (hi _ hp.2) hs).comp
    continuousOn_fst (s := uIcc a b ×ˢ U) (fun _ h => h.1)
  apply (h₁ p hp).tendsto.congr_dist
  have h₂ := (h.norm_base_sub hp.2).continuousWithinAt hp.2
    (hc.mono fun _ hr => (continuousWithinAt_const.sub (hr _ hp.2)).norm)
  have hl : Tendsto (fun q => ∫ r in uIoc a b, ‖v r p.2 - v r q.2‖ ∂ν)
      (𝓝[uIcc a b ×ˢ U] p) (𝓝 0) := by
    simpa [ContinuousWithinAt, Function.comp_def] using h₂.comp continuousWithinAt_snd
      (show MapsTo Prod.snd (uIcc a b ×ˢ U) U from fun _ h => h.2)
  apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _ hl
  filter_upwards [self_mem_nhdsWithin] with q hq
  have hs' := uIcc_subset_uIcc hs hq.1
  rw [dist_eq_norm, Function.comp_apply, ← intervalIntegral.integral_sub
    ((hi _ hp.2).mono_set hs') ((hi _ hq.2).mono_set hs')]
  refine intervalIntegral.norm_integral_le_integral_norm_uIoc.trans (setIntegral_mono_set
    ((h.integrable hp.2).sub (h.integrable hq.2)).norm
    (Eventually.of_forall fun _ => norm_nonneg _) ?_)
  exact Eventually.of_forall (uIoc_subset_uIoc_of_uIcc_subset_uIcc hs')

theorem SmoothIntegrand.cxOn_primitive (h : SmoothIntegrand k v (ν.restrict (uIoc a b)) S)
    (hs : s ∈ uIcc a b) :
    SpatialContDiffOn k (fun t x => ∫ r in s..t, v r x ∂ν) (uIcc a b ×ˢ S) := by
  have hi {t} (ht : t ∈ uIcc a b) :=
    h.mono_measure (Measure.restrict_mono (uIoc_subset_uIoc_of_uIcc_subset_uIcc
      (uIcc_subset_uIcc hs ht)) le_rfl)
  refine ⟨fun hx => (hi hx.1).contDiffAt_interval hx.2, fun i hk => ?_⟩
  have hc := (h.dom i hk).continuousOn_primitive (h.smooth.mono fun _ hv x hx =>
    ((hv x hx).continuousAt_iteratedFDeriv hk).continuousWithinAt) hs
  exact hc.congr fun _ hp => (hi hp.1).iter_interval hp.2 hk

theorem SpatialContDiffOn.primitive [IsFiniteMeasureOnCompacts ν]
    (h : SpatialContDiffOn k v (uIcc a b ×ˢ S)) (hk : k ≤ ∞) (hS : IsOpen S)
    (hs : s ∈ uIcc a b) :
    SpatialContDiffOn k (fun t x => ∫ r in s..t, v r x ∂ν) (uIcc a b ×ˢ S) :=
  (h.smoothIntegrand_interval hk hS).cxOn_primitive hs

end Interval

end JointSpatial

end

end OAI.Analysis.Calculus
