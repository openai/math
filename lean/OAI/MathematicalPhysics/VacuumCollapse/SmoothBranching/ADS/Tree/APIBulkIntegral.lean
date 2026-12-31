module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tree.APIAlg
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Diamond tree: differentiating packets

Calculus tools to pass plane-wave computations through a packet integral; in
particular compact linearized Einstein operators commute with integration.
Here our wave families depend smoothly on parameters in a vector space and
are compactly supported in the parameters, uniformly in the base point.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tree

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix

open Function Matrix Filter
open scoped ContDiff Topology Matrix.Norms.Elementwise ComplexConjugate
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

open MeasureTheory

section

variable {E F G X : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Family for building a smooth packet. -/
structure WaveIntegral (f : E → X → F) : Prop where
  smooth : ContDiff ℝ ∞ (uncurry f)
  compact : ∃ K : Set E, IsCompact K ∧ ∀ t ∉ K, f t = 0

namespace WaveIntegral

variable {f : E → X → F}

theorem smooth_at_param (hf : WaveIntegral f) (t : E) :
    ContDiff ℝ ∞ (f t) :=
  Plane.smooth_uncurry_comp hf.smooth contDiff_const contDiff_id

theorem smooth_slice (hf : WaveIntegral f) (x : X) :
    ContDiff ℝ ∞ (fun t ↦ f t x) :=
  Plane.smooth_uncurry_comp hf.smooth contDiff_id contDiff_const

theorem compact_slice (hf : WaveIntegral f) (x : X) :
    HasCompactSupport (fun t ↦ f t x) := by
  obtain ⟨K, hK, h⟩ := hf.compact
  apply HasCompactSupport.of_support_subset_isCompact hK
  intro t ht
  by_contra hn
  exact ht (congrFun (h t hn) x)

/-- Typical way to build a packet. -/
theorem of_smul {R : Type} [NormedRing R] [NormedAlgebra ℝ R]
    [Module R F] [IsBoundedSMul R F] [IsScalarTower ℝ R F]
    {a : E → R} (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a)
    (hf : ∀ t ∈ tsupport a, ∀ x, ContDiffAt ℝ ∞ (uncurry f) (t, x)) :
    WaveIntegral (fun t x ↦ a t • f t x) where
  smooth := contDiff_iff_contDiffAt.mpr (by
    rintro ⟨t, x⟩
    by_cases ht : t ∈ tsupport a
    · exact (ha.comp contDiff_fst).contDiffAt.smul (hf t ht x)
    · apply contDiffAt_const (c := (0 : F)) |>.congr_of_eventuallyEq
      filter_upwards [continuous_fst.continuousAt.eventually
        (notMem_tsupport_iff_eventuallyEq.mp ht)] with p hp
      change a p.1 • _ = _
      rw [hp, Pi.zero_apply, zero_smul])
  compact := ⟨_, hc, by intro t ht; funext; simp [image_eq_zero_of_notMem_tsupport ht]⟩

theorem pre {g : G → X} (hf : WaveIntegral f) (hg : ContDiff ℝ ∞ g) :
    WaveIntegral (fun t x ↦ f t (g x)) where
  smooth := hf.smooth.comp₂ contDiff_fst (hg.comp contDiff_snd)
  compact :=
    let ⟨_, hK, h⟩ := hf.compact
    ⟨_, hK, fun t ht ↦ funext fun x ↦ congrFun (h t ht) (g x)⟩

theorem post (hf : WaveIntegral f) (L : F →L[ℝ] G) :
    WaveIntegral (fun t x ↦ L (f t x)) where
  smooth := L.contDiff.comp hf.smooth
  compact :=
    let ⟨_, hK, h⟩ := hf.compact
    ⟨_, hK, by intro t ht; funext; simp [h t ht]⟩

theorem add {g : E → X → F} (hf : WaveIntegral f) (hg : WaveIntegral g) :
    WaveIntegral (fun t x ↦ f t x + g t x) where
  smooth := hf.smooth.add hg.smooth
  compact := by
    obtain ⟨_, hK, h⟩ := hf.compact
    obtain ⟨_, hL, h'⟩ := hg.compact
    refine ⟨_, hK.union hL, fun t ht ↦ ?_⟩
    funext
    simp [h t (fun hk ↦ ht (Or.inl hk)), h' t (fun hl ↦ ht (Or.inr hl))]

theorem zero : WaveIntegral (fun _ : E ↦ fun _ : X ↦ (0 : F)) :=
  ⟨contDiff_const, ∅, isCompact_empty, fun _ _ ↦ rfl⟩

theorem sum {ι : Type*} (s : Finset ι) {g : ι → E → X → F}
    (hg : ∀ i, WaveIntegral (g i)) :
    WaveIntegral (fun t x ↦ ∑ i ∈ s, g i t x) := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact zero
  | @insert i s hi ih => simp only [Finset.sum_insert hi]; exact (hg i).add ih

theorem diff (hf : WaveIntegral f) :
    WaveIntegral (fun t ↦ fderiv ℝ (f t)) where
  smooth := by
    have h : ContDiff ℝ ∞ (uncurry fun p : E × X ↦ f p.1) :=
      hf.smooth.comp₂ contDiff_fst.fst contDiff_snd
    exact h.fderiv contDiff_snd (by simp)
  compact := by
    obtain ⟨K, hK, h⟩ := hf.compact
    exact ⟨_, hK, fun t ht ↦ by rw [h t ht]; simp⟩

theorem diff_apply (hf : WaveIntegral f) (v : X) :
    WaveIntegral (fun t x ↦ fderiv ℝ (f t) x v) :=
  hf.diff.post (.apply ℝ F v)

variable [MeasurableSpace E] [OpensMeasurableSpace E] (μ : Measure E)
    [IsFiniteMeasureOnCompacts μ]

theorem integrable (hf : WaveIntegral f) (x : X) : Integrable (fun t ↦ f t x) μ :=
  (hf.smooth_slice x).continuous.integrable_of_hasCompactSupport (hf.compact_slice x)

theorem bound (hf : WaveIntegral f) {s} (hs : IsCompact s) :
    ∃ b : E → ℝ, Integrable b μ ∧ ∀ t x, x ∈ s → ‖f t x‖ ≤ b t := by
  obtain ⟨K, hK, h⟩ := hf.compact
  obtain ⟨C, hC⟩ := (hK.prod hs).exists_bound_of_continuousOn
    hf.smooth.continuous.continuousOn
  refine ⟨K.indicator (fun _ ↦ C), (integrable_indicator_iff hK.measurableSet).mpr
    (integrableOn_const hK.measure_lt_top.ne), fun t x hx ↦ ?_⟩
  by_cases ht : t ∈ K
  · rw [Set.indicator_of_mem ht]
    exact hC (t, x) ⟨ht, hx⟩
  · rw [Set.indicator_of_notMem ht, h t ht]
    exact norm_zero.le

variable [FiniteDimensional ℝ X]

theorem hasFDerivAt (hf : WaveIntegral f) (x : X) :
    HasFDerivAt (fun y ↦ ∫ t, f t y ∂μ) (∫ t, fderiv ℝ (f t) x ∂μ) x := by
  obtain ⟨s, hs, hx⟩ := exists_compact_mem_nhds x
  obtain ⟨b, hb, h⟩ := hf.diff.bound μ hs
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F' := fun y t ↦ fderiv ℝ (f t) y) hx
    (Eventually.of_forall fun y ↦ (hf.integrable μ y).1)
    (hf.integrable μ x)
    (hf.diff.integrable μ x).1
    (Eventually.of_forall h) hb
    (Eventually.of_forall fun t y _ ↦
      ((hf.smooth_at_param t).differentiable (by simp) y).hasFDerivAt)

theorem differentiable (hf : WaveIntegral f) :
    Differentiable ℝ (fun x ↦ ∫ t, f t x ∂μ) :=
  fun x ↦ (hf.hasFDerivAt μ x).differentiableAt

/-- The integrated packet is smooth. -/
theorem contDiff (hf : WaveIntegral f) :
    ContDiff ℝ ∞ (fun x ↦ ∫ t, f t x ∂μ) := by
  rw [contDiff_infty]
  intro n
  induction n generalizing F with
  | zero => simpa using (hf.differentiable μ).continuous
  | succ n ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
    refine ⟨hf.differentiable μ, by simp, ?_⟩
    rw [show fderiv ℝ _ = _ from funext fun x ↦ (hf.hasFDerivAt μ x).fderiv]
    exact ih hf.diff

protected theorem fderiv (hf : WaveIntegral f) (x : X) :
    fderiv ℝ (fun y ↦ ∫ t, f t y ∂μ) x = ∫ t, fderiv ℝ (f t) x ∂μ :=
  (hf.hasFDerivAt μ x).fderiv

variable [CompleteSpace F]

theorem fderiv_apply (hf : WaveIntegral f) (x v : X) :
    fderiv ℝ (fun y ↦ ∫ t, f t y ∂μ) x v = ∫ t, fderiv ℝ (f t) x v ∂μ := by
  rw [hf.fderiv μ x]
  exact ((ContinuousLinearMap.apply ℝ F v).integral_comp_comm (hf.diff.integrable μ x)).symm

protected theorem iteratedDeriv {p : E → ℝ → F} (hp : WaveIntegral p) (n : ℕ) (x : ℝ) :
    iteratedDeriv n (fun y ↦ ∫ t, p t y ∂μ) x = ∫ t, iteratedDeriv n (p t) x ∂μ := by
  induction n generalizing p with
  | zero => simp
  | succ n ih =>
    simp only [iteratedDeriv_succ']
    have e : deriv (fun y ↦ ∫ t, p t y ∂μ) = fun y ↦ ∫ t, deriv (p t) y ∂μ :=
      funext fun y ↦ hp.fderiv_apply μ y 1
    rw [e]
    exact ih (hp.diff_apply 1)

end WaveIntegral

/-! ## Representation of the jet at a fixed point -/

variable [MeasurableSpace E]

/-- A quantity represented by the integral of a test function. -/
structure Mixed (μ : Measure E) (y : F) (f : E → F) : Prop where
  smooth : ContDiff ℝ ∞ f
  compact : HasCompactSupport f
  eq : y = ∫ t, f t ∂μ

variable [OpensMeasurableSpace E]

namespace Mixed

variable {μ : Measure E} [IsFiniteMeasureOnCompacts μ]
    {f : E → F} {g : E → G} {h : E → F} {y y' : F} {z : G}

omit [OpensMeasurableSpace E] [IsFiniteMeasureOnCompacts μ] in
theorem zero : Mixed μ (0 : F) (fun _ ↦ 0) :=
  ⟨contDiff_const, HasCompactSupport.zero, (integral_zero _ _).symm⟩

theorem integrable (hf : Mixed μ y f) : Integrable f μ :=
  hf.smooth.continuous.integrable_of_hasCompactSupport hf.compact

theorem add (hf : Mixed μ y f) (hh : Mixed μ y' h) :
    Mixed μ (y + y') (fun t ↦ f t + h t) :=
  ⟨hf.smooth.add hh.smooth, hf.compact.add hh.compact,
    by rw [hf.eq, hh.eq, integral_add hf.integrable hh.integrable]⟩

theorem sub (hf : Mixed μ y f) (hh : Mixed μ y' h) :
    Mixed μ (y - y') (fun t ↦ f t - h t) :=
  ⟨hf.smooth.sub hh.smooth, hf.compact.sub hh.compact,
    by rw [hf.eq, hh.eq, integral_sub hf.integrable hh.integrable]⟩

theorem sum {ι : Type*} {Y : ι → F} {p : ι → E → F} (s : Finset ι)
    (hp : ∀ i, Mixed μ (Y i) (p i)) :
    Mixed μ (∑ i ∈ s, Y i) (fun t ↦ ∑ i ∈ s, p i t) := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact zero
  | @insert i s hi ih => simp only [Finset.sum_insert hi]; exact (hp i).add ih

variable [FiniteDimensional ℝ F] [FiniteDimensional ℝ G]

theorem post (hf : Mixed μ y f) (L : F →L[ℝ] G) :
    Mixed μ (L y) (fun t ↦ L (f t)) :=
  ⟨L.contDiff.comp hf.smooth, hf.compact.comp_left (map_zero L),
    by rw [hf.eq, L.integral_comp_comm hf.integrable]⟩

theorem lin (hf : Mixed μ y f) {L : F → G} (hL : Lin L) :
    Mixed μ (L y) (fun t ↦ L (f t)) := hf.post hL.clm

theorem smul [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
    (hf : Mixed μ y f) (c : ℂ) :
    Mixed μ (c • y) (fun t ↦ c • f t) :=
  hf.post (c • ContinuousLinearMap.id ℝ F)

theorem prod (hf : Mixed μ y f) (hg : Mixed μ z g) :
    Mixed μ (y, z) (fun t ↦ (f t, g t)) := by
  have h := (hf.post (.inl ℝ F G)).add (hg.post (.inr ℝ F G))
  simpa using h

theorem pi {ι : Type} [Fintype ι] {Y : ι → F} {p : E → ι → F}
    (hp : ∀ i, Mixed μ (Y i) (fun t ↦ p t i)) :
    Mixed μ Y p := by
  classical
  have h := sum Finset.univ (fun i ↦ (hp i).post (.single ℝ (fun _ ↦ F) i))
  simpa [Finset.univ_sum_single] using h

end Mixed

namespace WaveIntegral

open Ext.EE.Spot

variable (μ : Measure E)

omit [OpensMeasurableSpace E] in
theorem mixed {f : E → X → F} (hf : WaveIntegral f) (x : X) :
    Mixed μ (∫ t, f t x ∂μ) (fun t ↦ f t x) :=
  ⟨hf.smooth_slice x, hf.compact_slice x, rfl⟩

variable [IsFiniteMeasureOnCompacts μ]
    {ι : Type} [Fintype ι] [DecidableEq ι] {h : E → WAction.Tensor ι ℝ ℂ}

theorem dm_eq {g : WAction.Tensor ι ℝ ℂ} (hg : ContDiff ℝ ∞ g) (x) (i) :
    dm g x i = fderiv ℝ g x (Pi.single i 1) :=
  ext fun _ _ ↦ ((Cal.SmoothNear.of_contDiff hg).fderiv_matrix ..).symm

omit [MeasurableSpace E] [OpensMeasurableSpace E] in
theorem dm_family (hh : WaveIntegral h) (i) :
    WaveIntegral (fun t x ↦ dm (h t) x i) := by
  simp only [dm_eq (hh.smooth_at_param _)]
  exact hh.diff_apply _

protected theorem dm (hh : WaveIntegral h) (x) (i) :
    dm (fun y ↦ ∫ t, h t y ∂μ) x i = ∫ t, dm (h t) x i ∂μ := by
  simp only [dm_eq (hh.smooth_at_param _), dm_eq (hh.contDiff μ)]
  exact hh.fderiv_apply μ x _

theorem mixed_dm (hh : WaveIntegral h) (x) (i) :
    Mixed μ (dm (fun y ↦ ∫ t, h t y ∂μ) x i) (fun t ↦ dm (h t) x i) := by
  rw [hh.dm μ]
  exact (hh.dm_family i).mixed μ x

theorem mixed_ddm (hh : WaveIntegral h) (x) (i j) :
    Mixed μ (ddm (fun y ↦ ∫ t, h t y ∂μ) x i j) (fun t ↦ ddm (h t) x i j) := by
  simp only [ddm, hh.dm μ]
  exact (hh.dm_family j).mixed_dm μ x i

theorem mixed_jet (hh : WaveIntegral h) (x) :
    Mixed μ (WAction.jet (fun y ↦ ∫ t, h t y ∂μ) x) (fun t ↦ WAction.jet (h t) x) :=
  (hh.mixed μ x).prod (.prod (.pi (hh.mixed_dm μ x))
    (.pi (fun i ↦ .pi (hh.mixed_ddm μ x i))))

theorem mixed_wjet (hh : WaveIntegral h) (z) (x) :
    Mixed μ (WAction.wjet z (fun y ↦ ∫ t, h t y ∂μ) x)
      (fun t ↦ WAction.wjet z (h t) x) := by
  have hv := hh.mixed μ x
  have hd := hh.mixed_dm μ x
  refine hv.prod (.prod (.pi ?_) (.pi (fun i ↦ .pi ?_)))
  · intro i
    exact ((hd i).smul _).sub (hv.smul _)
  · intro j
    exact .add (.sub ((hh.mixed_ddm μ x i j).smul _)
      ((((hv.smul _).add ((hd i).smul _)).add ((hd j).smul _)).smul _)) (hv.smul _)

theorem wjet (hh : WaveIntegral h) (z) (x) :
    WAction.wjet z (fun y ↦ ∫ t, h t y ∂μ) x = ∫ t, WAction.wjet z (h t) x ∂μ :=
  (hh.mixed_wjet μ z x).eq

theorem dT (hh : WaveIntegral h) (o z a g x)
    (hl : Lin (WAction.Raw.dT o (WAction.data z a g x))) :
    WAction.dT o z a g (fun y ↦ ∫ t, h t y ∂μ) x =
      ∫ t, WAction.dT o z a g (h t) x ∂μ :=
  ((hh.mixed_wjet μ z x).lin hl).eq

end WaveIntegral
end

/-! ## Fubini for wave computations

In representing an expression built from waves, we may want to
track a scalar amplitude that's integrated against; in addition
we may want a sum over sign choices. This form of representation
passes nicely through bilinear operations, by Fubini; we tensor the
amplitudes and take the product of the sign spaces. In particular
we can combine two *different* amplitudes and iterate.
-/

namespace Plane

variable {S T U : Type} {A B C : Type}

/-- Tensor two amplitudes. -/
def joinAmp (p : S → A → ℂ) (q : T → B → ℂ) (s : S × T) (a : A × B) : ℂ :=
  p s.1 a.1 * q s.2 a.2

variable [Fintype S] [Fintype T] [Fintype U]
    [MeasureSpace A] [MeasureSpace B] [MeasureSpace C]
    {E F G : Type}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℂ G] [NormedSpace ℝ G]

/-- Packet-integral representation with an amplitude and a finite sum over signs. -/
structure Rep (p : S → A → ℂ) (x : E) (f : S → A → E) : Prop where
  integrable (s) : Integrable (fun a ↦ p s a • f s a)
  eq : x = ∑ s, ∫ a, p s a • f s a

namespace Rep

variable {p : S → A → ℂ} {q : T → B → ℂ} {r' : U → C → ℂ}
    {x x' : E} {y : F} {f f' : S → A → E} {g : T → B → F}

theorem vanish (hf : Rep p x f)
    (h : ∀ s a, p s a ≠ 0 → f s a = 0) : x = 0 := by
  have hz (s a) : p s a • f s a = 0 := by
    by_cases hp : p s a = 0
    · exact hp ▸ zero_smul ..
    · rw [h s a hp, smul_zero]
  rw [hf.eq]
  simp [hz]

theorem add (hf : Rep p x f) (hf' : Rep p x' f') :
    Rep p (x + x') (fun s a ↦ f s a + f' s a) where
  integrable s := by
    simp only [smul_add]
    exact (hf.integrable s).add (hf'.integrable s)
  eq := by
    rw [hf.eq, hf'.eq, ← Finset.sum_add_distrib]
    simp only [smul_add, integral_add (hf.integrable _) (hf'.integrable _)]

theorem reindex (hf : Rep p x f) (σ : T ≃ S) (φ : B ≃ᵐ A)
    (hφ : MeasurePreserving φ) (h : ∀ s b, q s b = p (σ s) (φ b)) :
    Rep q x (fun s b ↦ f (σ s) (φ b)) where
  integrable s := by
    simp only [h]
    have hi := hf.integrable (σ s)
    exact (hφ.integrable_comp hi.1).mpr hi
  eq := by
    rw [hf.eq, ← σ.sum_comp]
    simp only [h]
    exact Finset.sum_congr rfl fun s _ ↦
      (hφ.integral_comp φ.measurableEmbedding (fun a ↦ p (σ s) a • f (σ s) a)).symm

theorem swap [SFinite (volume : Measure A)] [SFinite (volume : Measure B)]
    {h} (hh : Rep (joinAmp p q) x h) :
    Rep (joinAmp q p) x (fun s a ↦ h s.swap a.swap) :=
  hh.reindex (Equiv.prodComm ..) .prodComm Measure.measurePreserving_swap
    (fun _ _ ↦ mul_comm ..)

theorem assoc [SFinite (volume : Measure B)] [SFinite (volume : Measure C)]
    {h} (hh : Rep (joinAmp (joinAmp p q) r') x h) :
    Rep (joinAmp p (joinAmp q r')) x
      (fun s a ↦ h ((s.1, s.2.1), s.2.2) ((a.1, a.2.1), a.2.2)) :=
  hh.reindex (Equiv.prodAssoc ..).symm MeasurableEquiv.prodAssoc.symm
    volume_preserving_prodAssoc.symm (fun _ _ ↦ (mul_assoc ..).symm)

theorem unassoc [SFinite (volume : Measure B)] [SFinite (volume : Measure C)]
    {h} (hh : Rep (joinAmp p (joinAmp q r')) x h) :
    Rep (joinAmp (joinAmp p q) r') x
      (fun s a ↦ h (s.1.1, s.1.2, s.2) (a.1.1, a.1.2, a.2)) :=
  hh.reindex (Equiv.prodAssoc ..) .prodAssoc volume_preserving_prodAssoc
    (fun _ _ ↦ mul_assoc ..)

theorem post [CompleteSpace E] [CompleteSpace F] (hf : Rep p x f) (L : E →L[ℂ] F) :
    Rep p (L x) (fun s a ↦ L (f s a)) where
  integrable s := by
    simp only [← map_smul]
    exact L.integrable_comp (hf.integrable s)
  eq := by
    rw [hf.eq, map_sum]
    simp only [← map_smul, L.integral_comp_comm (hf.integrable _)]

theorem bil [SFinite (volume : Measure A)] [SFinite (volume : Measure B)]
    [CompleteSpace E] [CompleteSpace F] [CompleteSpace G]
    (hf : Rep p x f) (hg : Rep q y g) (L : E →L[ℂ] F →L[ℂ] G) :
    Rep (joinAmp p q) (L x y)
      (fun s a ↦ L (f s.1 a.1) (g s.2 a.2)) := by
  let k (s : S) (t : T) (a : A × B) :=
    L (p s a.1 • f s a.1) (q t a.2 • g t a.2)
  have hi (s t) : Integrable (k s t) (volume.prod volume) :=
    (Integrable.op_fst_snd L.isBoundedBilinearMap.continuous ⟨_, L.le_opNorm₂⟩
      (hf.integrable s) (hg.integrable t) : _)
  have e (s) (a : A × B) :
      joinAmp p q s a • L (f s.1 a.1) (g s.2 a.2) = k s.1 s.2 a := by
    unfold joinAmp k
    rw [map_smul L, _root_.smul_apply, map_smul, mul_smul]
  constructor
  · intro s
    simp only [e]
    exact hi ..
  · simp only [e, Fintype.sum_prod_type]
    rw [hf.eq, hg.eq, map_sum L, _root_.sum_apply]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ((integral_prod _ (hi s t)).trans ?_).symm
    simp only [k, ContinuousLinearMap.integral_comp_comm _ (hg.integrable t)]
    exact (L.flip _).integral_comp_comm (hf.integrable s)

omit [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℝ G] in
private theorem linear_clm {L : E → F →L[ℂ] G}
    (h : ∀ y, IsLinearMap ℂ (fun x ↦ L x y)) : IsLinearMap ℂ L :=
  ⟨fun _ _ ↦ ContinuousLinearMap.ext fun y ↦ (h y).map_add ..,
    fun _ _ ↦ ContinuousLinearMap.ext fun y ↦ (h y).map_smul ..⟩

variable [FiniteDimensional ℂ E] [CompleteSpace E]

theorem map [CompleteSpace F] (hf : Rep p x f)
    (L : E → F) (h : IsLinearMap ℂ L) :
    Rep p (L x) (fun s a ↦ L (f s a)) :=
  hf.post (h.mk' _).toContinuousLinearMap

variable [FiniteDimensional ℂ F] [CompleteSpace F]
    [SFinite (volume : Measure A)] [SFinite (volume : Measure B)]

theorem map₂ [CompleteSpace G] (hf : Rep p x f) (hg : Rep q y g)
    (L : E → F → G)
    (h₁ : ∀ y, IsLinearMap ℂ (fun x ↦ L x y))
    (h₂ : ∀ x, IsLinearMap ℂ (L x)) :
    Rep (joinAmp p q) (L x y)
      (fun s a ↦ L (f s.1 a.1) (g s.2 a.2)) :=
  let K x := ((h₂ x).mk' _).toContinuousLinearMap
  have hk : IsLinearMap ℂ K := linear_clm h₁
  hf.bil hg (hk.mk' _).toContinuousLinearMap

variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H] [NormedSpace ℝ H]
    [CompleteSpace H] [FiniteDimensional ℂ G] [CompleteSpace G]
    [SFinite (volume : Measure C)] {z : G} {h : U → C → G}

theorem map₃ (hf : Rep p x f) (hg : Rep q y g) (hh : Rep r' z h)
    (L : E → F → G → H)
    (h₁ : ∀ y z, IsLinearMap ℂ (fun x ↦ L x y z))
    (h₂ : ∀ x z, IsLinearMap ℂ (fun y ↦ L x y z))
    (h₃ : ∀ x y, IsLinearMap ℂ (L x y)) :
    Rep (joinAmp (joinAmp p q) r') (L x y z)
      (fun s a ↦ L (f s.1.1 a.1.1) (g s.1.2 a.1.2) (h s.2 a.2)) :=
  let K x y := ((h₃ x y).mk' _).toContinuousLinearMap
  have hk := hf.map₂ hg K (fun y ↦ linear_clm (h₁ y)) (fun x ↦ linear_clm (h₂ x))
  hk.bil hh (.id ℂ (G →L[ℂ] H))

end Rep
end Plane

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tree
