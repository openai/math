module

public import OAI.Analysis.IncompressibleFlow.Vorticity.Statements
public import OAI.Analysis.Fourier.RectangularTorus.Lattice
public import OAI.Analysis.Fourier.RectangularTorus.Integral
public import OAI.Analysis.Calculus.JetBounds.BoundedUniformContinuity
public import OAI.Analysis.Calculus.JointSpatial.TimeDependence
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! # Periodic function spaces

In particular, continuity of all spatial derivatives through k for a path
of periodic functions amounts to continuity of the path in `BUC k`.

* `IncompressibleFlow.Vorticity.SpatiallyPeriodic.bc`, `IncompressibleFlow.Vorticity.SpatiallyPeriodic.buc`: smooth periodic functions in BUC
* `perBUC`: periodic subspace of BUC
* `IncompressibleFlow.Vorticity.CxPer.continuousOn_buc`, `IncompressibleFlow.Vorticity.CxPer.continuousOn_toBUC`, `IncompressibleFlow.Vorticity.CxPer.of_buc`
* `IncompressibleFlow.Vorticity.CxRPer.brcOn_buc`, `IncompressibleFlow.Vorticity.CxRPer.brcOn_toBUC`, `IncompressibleFlow.Vorticity.CxRPer.of_buc`
* `IncompressibleFlow.Vorticity.CxPer.cxRPer`, `IncompressibleFlow.Vorticity.CxRPer.cxROn`, `IncompressibleFlow.Vorticity.CxROn.cxRPer`
* `IncompressibleFlow.Vorticity.MeasPer.histOn_toBUC`: measurability from pointwise measurability
  (using Polishness of the periodic subspace)
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Calculus.JointSpatial
open OAI.Analysis.Calculus.RightDerivative OAI.Analysis.Fourier.RectangularTorus
open OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.Analysis.IncompressibleFlow

@[expose] public noncomputable section

open Filter Set _root_.MeasureTheory
open scoped Topology ContDiff FastVector

namespace Vorticity

open scoped FastNormed FastVorticity

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {T : Type*} [TopologicalSpace T] {I : Set T}
variable {d : ℕ} {L : ℝ} {k m : ℕ} {j : ℕ∞ω}

/-! ## Total map into BUC -/

/-- Attempt to lift a function to BUC (returns a junk value on failure).
Useful for paths defined on an interval. -/
def toBUC (k : ℕ) (f : E → F) : BUC k E F :=
  Function.invFun (fun g : BUC k E F => ⇑g) f

@[simp] theorem toBUC_coe (f : BUC k E F) : toBUC k ⇑f = f :=
  Function.leftInverse_invFun DFunLike.coe_injective f

/-! ## Single functions -/

theorem IsPer.jetNorm {f : V d → E} (hp : IsPer L f) (k : ℕ) (σ r : ℝ) :
    IsPer L (jetNorm k σ r f) := by
  intro i x
  exact Finset.sum_congr rfl fun n _ => by rw [hp.iteratedFDeriv n i x]

section PerX

variable {f : V d → E}

theorem perX_infty_iff : SpatiallyPeriodic ∞ L f ↔ ∀ k : ℕ, SpatiallyPeriodic k L f :=
  ⟨fun h _ => h.of_le (nat_le_infty _), fun h =>
    ⟨contDiff_infty.mpr (fun k => (h k).smooth), (h 0).per⟩⟩

private theorem via_finite (P : ℕ∞ω → Prop) (h : (∀ k : ℕ, P k) → P ∞)
    (hj : j ≤ ∞) (hk : ∀ k : ℕ, k ≤ j → P k) : P j := by
  cases j using WithTop.recTopCoe with
  | top => simp at hj
  | coe j =>
    cases j using ENat.recTopCoe with
    | top => exact h fun k => hk k (nat_le_infty _)
    | coe j => exact hk j le_rfl

theorem SpatiallyPeriodic.of_finite (hj : j ≤ ∞)
    (h : ∀ k : ℕ, k ≤ j → SpatiallyPeriodic k L f) : SpatiallyPeriodic j L f :=
  via_finite (SpatiallyPeriodic · L f) perX_infty_iff.mpr hj h

theorem SpatiallyPeriodic.continuous (h : SpatiallyPeriodic j L f) : Continuous f :=
  h.smooth.continuous

theorem SpatiallyPeriodic.uniformContinuous (h : SpatiallyPeriodic j L f)
    (hL : 0 < L) : UniformContinuous f :=
  h.per.uniformContinuous hL h.continuous

theorem SpatiallyPeriodic.bc (h : SpatiallyPeriodic k L f) (hL : 0 < L) : BoundedContDiff k f := by
  have hc : Continuous (jetNorm k 1 1 f) :=
    continuous_iff_continuousAt.mpr fun _ => continuousAt_jetNorm_of_contDiffAt h.smooth.contDiffAt
  obtain ⟨C, hC⟩ := (IsPer.jetNorm h.per k 1 1).exists_norm_le hL hc
  exact ⟨C, fun x _ => ⟨h.smooth.contDiffAt, le_trans (le_abs_self _) (hC x)⟩⟩

def SpatiallyPeriodic.buc (h : SpatiallyPeriodic k L f) (hL : 0 < L) : BUC k (V d) E :=
  ⟨f, h.bc hL, fun i hi => (h.per.iteratedFDeriv i).uniformContinuous hL
    (h.smooth.continuous_iteratedFDeriv (by exact_mod_cast hi))⟩

@[simp] theorem SpatiallyPeriodic.coe_buc (h : SpatiallyPeriodic k L f)
    (hL : 0 < L) : ⇑(h.buc hL) = f :=
  rfl

theorem SpatiallyPeriodic.coe_toBUC (h : SpatiallyPeriodic k L f) (hL : 0 < L) : ⇑(toBUC k f) = f :=
  congrArg _ (toBUC_coe (h.buc hL))

theorem SpatiallyPeriodic.norm_toBUC (h : SpatiallyPeriodic k L f)
    (hL : 0 < L) : ‖toBUC k f‖ = bcNorm k f := by
  rw [BUC.norm_eq, h.coe_toBUC hL]

theorem SpatiallyPeriodic.jetOn (h : SpatiallyPeriodic k L f) (hL : 0 < L) :
    JetBoundOn k 1 1 f univ (bcNorm k f) :=
  (h.buc hL).jetOn

theorem SpatiallyPeriodic.norm_le (h : SpatiallyPeriodic k L f) (hL : 0 < L) (x : V d) :
    ‖f x‖ ≤ bcNorm k f :=
  (h.buc hL).norm_apply_le x

theorem SpatiallyPeriodic.bcNorm_mono (h : SpatiallyPeriodic k L f) (hL : 0 < L) (hm : m ≤ k) :
    bcNorm m f ≤ bcNorm k f :=
  (h.buc hL).norm_order_le hm

theorem BUC.perX {u : BUC k (V d) E} (hp : IsPer L ⇑u) : SpatiallyPeriodic k L ⇑u :=
  ⟨u.contDiff, hp⟩

end PerX

/-! ## Periodic subspace -/

section Subspace

variable {𝕜 : Type*} [RCLike 𝕜]
  [NormedSpace 𝕜 E]

variable (𝕜) in
/-- Periodic subspace of `BUC k`. -/
def perBUC (k : ℕ) (L : ℝ) (d : ℕ) (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedSpace 𝕜 E] :
    Submodule 𝕜 (BUC k (V d) E) where
  carrier := {u | IsPer L ⇑u}
  add_mem' := IsPer.add
  zero_mem' := IsPer.zero (L := L)
  smul_mem' c _ h := (IsPer.const c).smul h

theorem mem_perBUC {f : BUC k (V d) E} : f ∈ perBUC 𝕜 k L d E ↔ IsPer L ⇑f :=
  Iff.rfl

theorem perBUC.isClosed : IsClosed (perBUC 𝕜 k L d E : Set (BUC k (V d) E)) := by
  change IsClosed {f : BUC k (V d) E | ∀ _ _, _}
  simp only [ofPred_forall]
  exact isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_eq (BUC.evalCLM ℝ _).continuous (BUC.evalCLM ℝ _).continuous

instance [CompleteSpace E] : CompleteSpace (perBUC 𝕜 k L d E) :=
  perBUC.isClosed.completeSpace_coe

end Subspace

/-! ## Topology

On periodic functions, compact convergence of derivatives gives convergence in BUC.
-/

/-- Spatial derivatives as continuous functions. -/
def BUC.iterMap (u : BUC k E F) (i : ℕ) (hi : i ≤ k) :
    C(E, E [×i]→L[ℝ] F) :=
  ⟨_, (u.uc i hi).continuous⟩

@[simp] theorem BUC.iterMap_apply (u : BUC k E F) (i : ℕ) (hi : i ≤ k) (x : E) :
    (BUC.iterMap u) i hi x = iteratedFDeriv ℝ i (⇑u) x := rfl

theorem BUC.continuous_iterMap (i : ℕ) (hi : i ≤ k) :
    Continuous (fun u : BUC k E F => BUC.iterMap u i hi) := by
  refine continuous_iff_continuousAt.mpr fun u =>
    ContinuousMap.tendsto_of_tendstoLocallyUniformly ?_
  exact (BUC.tendsto_iff.mp tendsto_id i hi).tendstoLocallyUniformly

theorem BUC.tendsto_of_per {ι : Type*} {p : Filter ι} (hL : 0 < L)
    {U : ι → BUC k (V d) E} {u : BUC k (V d) E}
    (hU : ∀ᶠ n in p, IsPer L ⇑(U n)) (hu : IsPer L ⇑u)
    (ht : ∀ i (hi : i ≤ k), Tendsto (fun n => BUC.iterMap (U n) i hi) p (𝓝 (BUC.iterMap u i hi))) :
    Tendsto U p (𝓝 u) := by
  refine BUC.tendsto_iff.mpr fun i hi => ?_
  have h : TendstoUniformlyOn (fun n => iteratedFDeriv ℝ i ⇑(U n)) (iteratedFDeriv ℝ i ⇑u)
      p (closure (perBox L)) :=
    ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp
      (ht i hi) _ (isCompact_closure_perBox L)
  intro s hs
  filter_upwards [hU, h s hs] with n hp hn x
  obtain ⟨a, ha⟩ := exists_shift_mem_perBox hL x
  rw [← (hu.iteratedFDeriv i).perShift x a, ← (hp.iteratedFDeriv i).perShift x a]
  exact hn _ (subset_closure ha)

theorem BUC.cxOn [LocallyCompactSpace E]
    {u : T → BUC k E F} (h : ContinuousOn u I) :
    SpatialContDiffOn k (fun t => ⇑(u t)) (I ×ˢ univ) := by
  refine ⟨fun {t} _ _ => (u t).contDiff.contDiffAt, fun i hi => ?_⟩
  have hu : ContinuousOn (fun p : T × E => u p.1) (I ×ˢ univ) :=
    h.comp continuousOn_fst (fun _ hp => hp.1)
  exact ((continuous_iterMap i (by exact_mod_cast hi)).comp_continuousOn hu).eval
    continuousOn_snd

/-! ## Parameter continuity -/

section CxPer

variable {f : T → V d → E} {u : T → BUC k (V d) E}

theorem CxPer.param (h : CxPer j L f I)
    {S : Type*} [TopologicalSpace S] {J : Set S} (p : S → T)
    (hc : ContinuousOn p J) (hm : MapsTo p J I) :
    CxPer j L (fun t => f (p t)) J :=
  ⟨h.toSpatialContDiffOn.param p (hc.comp continuousOn_fst fun _ ht => ht.1)
    (fun _ ht => ⟨hm ht.1, ht.2⟩), fun _ ht => h.per _ (hm ht)⟩

theorem cxPer_infty_iff : CxPer ∞ L f I ↔ ∀ k : ℕ, CxPer k L f I :=
  ⟨fun h _ => h.of_le (nat_le_infty _), fun h =>
    ⟨cxOn_infty_iff.mpr (fun k => (h k).toSpatialContDiffOn), (h 0).per⟩⟩

theorem CxPer.of_finite (hj : j ≤ ∞)
    (h : ∀ k : ℕ, k ≤ j → CxPer k L f I) : CxPer j L f I :=
  via_finite (CxPer · L f I) cxPer_infty_iff.mpr hj h

theorem SpatiallyPeriodic.cxPer {g : V d → E}
    (h : SpatiallyPeriodic j L g) : CxPer j L (fun _ => g) I :=
  ⟨cxOn_space (fun _ _ _ => h.smooth.contDiffAt), fun _ _ => h.per⟩

theorem CxPer.continuousOn_apply (h : CxPer j L f I) (x : V d) :
    ContinuousOn (fun t => f t x) I :=
  h.toSpatialContDiffOn.continuousOn.comp (continuousOn_id.prodMk continuousOn_const)
    (fun _ ht => ⟨ht, trivial⟩)

theorem CxPer.of_buc (hc : ContinuousOn u I) (hp : ∀ t ∈ I, IsPer L ⇑(u t)) :
    CxPer k L (fun t => ⇑(u t)) I :=
  ⟨BUC.cxOn hc, hp⟩

theorem CxPer.of_lift (hp : ∀ t ∈ I, IsPer L (f t)) (hu : ContinuousOn u I)
    (he : ∀ t ∈ I, ⇑(u t) = f t) :
    CxPer k L f I :=
  (CxPer.of_buc hu (fun _ ht => he _ ht ▸ hp _ ht)).congr fun _ ht => (he _ ht).symm

theorem CxPer.continuousOn_buc (h : CxPer k L (fun t => ⇑(u t)) I) (hL : 0 < L) :
    ContinuousOn u I := by
  intro t ht
  refine BUC.tendsto_of_per hL (eventually_mem_nhdsWithin.mono (fun s hs => h.per s hs))
    (h.per t ht) (fun i hi => ?_)
  have hc : ContinuousOn (fun s => BUC.iterMap (u s) i hi) I :=
    ContinuousMap.continuousOn_of_continuousOn_uncurry _ (h.cont i (by exact_mod_cast hi))
  exact hc t ht

theorem CxPer.coe_toBUC (h : CxPer k L f I) (hL : 0 < L) (t) (ht : t ∈ I) :
    ⇑(toBUC k (f t)) = f t :=
  (h.slice t ht).coe_toBUC hL

theorem CxPer.continuousOn_toBUC (h : CxPer k L f I) (hL : 0 < L) :
    ContinuousOn (fun t => toBUC k (f t)) I :=
  (h.congr (fun t ht => h.coe_toBUC hL t ht)).continuousOn_buc hL

theorem CxPer.exists_buc (h : CxPer k L f I) (hL : 0 < L) :
    ∃ u : T → BUC k (V d) E, ContinuousOn u I ∧ ∀ t ∈ I, ⇑(u t) = f t :=
  ⟨_, h.continuousOn_toBUC hL, h.coe_toBUC hL⟩

theorem CxPer.continuousOn_bcNorm (h : CxPer k L f I) (hL : 0 < L) :
    ContinuousOn (fun t => bcNorm k (f t)) I :=
  (h.continuousOn_toBUC hL).norm.congr (fun t ht => ((h.slice t ht).norm_toBUC hL).symm)

theorem CxPer.bdd (h : CxPer k L f I) (hL : 0 < L) (hc : IsCompact I) :
    ∃ C, ∀ t ∈ I, bcNorm k (f t) ≤ C :=
  let ⟨C, hC⟩ := hc.bddAbove_image (h.continuousOn_bcNorm hL)
  ⟨C, fun _ ht => hC (mem_image_of_mem _ ht)⟩

theorem CxPer.tendsto (h : CxPer k L f I) (hL : 0 < L) (t) (ht : t ∈ I) :
    Tendsto (fun s => bcNorm k (f s - f t)) (𝓝[I] t) (𝓝 0) := by
  obtain ⟨u, hu, he⟩ := h.exists_buc hL
  refine (tendsto_iff_norm_sub_tendsto_zero.mp (hu t ht)).congr' ?_
  filter_upwards [eventually_mem_nhdsWithin] with s hs
  rw [← he t ht, ← he s hs]
  rfl

end CxPer

/-! ## Right continuity -/

variable {I : Set ℝ}

section
variable {f : ℝ → V d → E} {u : ℝ → BUC k (V d) E}

/-- Only slice regularity is needed in addition to the finite-order properties. -/
theorem CxRPer.of_slice (hs : ∀ t ∈ I, SpatiallyPeriodic j L (f t))
    (h : ∀ k : ℕ, k ≤ j → CxRPer k L f I) : CxRPer j L f I :=
  ⟨hs, fun k hk => (h k hk).bdd k le_rfl, fun k hk => (h k hk).tendsto k le_rfl⟩

theorem cxRPer_infty_iff : CxRPer ∞ L f I ↔ ∀ k : ℕ, CxRPer k L f I :=
  ⟨fun h _ => h.of_le (nat_le_infty _), fun h =>
    .of_slice (fun _ ht => perX_infty_iff.mpr fun k => (h k).slice _ ht) (fun k _ => h k)⟩

theorem CxRPer.of_finite (hj : j ≤ ∞)
    (h : ∀ k : ℕ, k ≤ j → CxRPer k L f I) : CxRPer j L f I :=
  via_finite (CxRPer · L f I) cxRPer_infty_iff.mpr hj h

theorem CxRPer.brcOn_buc (h : CxRPer k L (fun t => ⇑(u t)) I) : BRCOn u I :=
  ⟨fun t ht => tendsto_iff_norm_sub_tendsto_zero.mpr (h.tendsto k le_rfl t ht),
    h.bdd k le_rfl⟩

theorem CxRPer.coe_toBUC (h : CxRPer k L f I) (hL : 0 < L) (t) (ht : t ∈ I) :
    ⇑(toBUC k (f t)) = f t :=
  (h.slice t ht).coe_toBUC hL

theorem CxRPer.brcOn_toBUC (h : CxRPer k L f I) (hL : 0 < L) :
    BRCOn (fun t => toBUC k (f t)) I :=
  (h.congr (fun t ht => h.coe_toBUC hL t ht)).brcOn_buc

theorem CxRPer.exists_buc (h : CxRPer k L f I) (hL : 0 < L) :
    ∃ u : ℝ → BUC k (V d) E, BRCOn u I ∧ ∀ t ∈ I, ⇑(u t) = f t :=
  ⟨_, h.brcOn_toBUC hL, h.coe_toBUC hL⟩

theorem CxRPer.of_buc (hu : BRCOn u I) (hp : ∀ t ∈ I, IsPer L ⇑(u t)) :
    CxRPer k L (fun t => ⇑(u t)) I := by
  have ho (m : ℕ) (hm : (m : ℕ∞ω) ≤ k) :=
    hu.map (BUC.orderCLM ℝ (show m ≤ k by exact_mod_cast hm))
  exact ⟨fun _ ht => BUC.perX (hp _ ht), fun m hm => (ho m hm).bdd,
    fun m hm t ht => tendsto_iff_norm_sub_tendsto_zero.mp ((ho m hm).cont t ht)⟩

theorem CxRPer.of_lift (hp : ∀ t ∈ I, IsPer L (f t)) (hu : BRCOn u I)
    (he : ∀ t ∈ I, ⇑(u t) = f t) :
    CxRPer k L f I :=
  (CxRPer.of_buc hu (fun _ ht => he _ ht ▸ hp _ ht)).congr fun _ ht => (he _ ht).symm

theorem CxRPer.cxPer (h : CxRPer j L f I) (hL : 0 < L) :
    CxPer j L (fun t : TimeR => f t.time) (TimeR.time ⁻¹' I) := by
  refine ⟨⟨fun {_ _} hp => (h.slice _ hp.1).smooth.contDiffAt, ?_⟩, fun _ ht => h.per _ ht⟩
  intro m hm
  obtain ⟨u, hu, he⟩ := (h.of_le hm).exists_buc hL
  have hh : CxPer m L (fun t : TimeR => f t.time) (TimeR.time ⁻¹' I) :=
    .of_lift (fun _ ht => h.per _ ht) hu.cont.comp_time (fun _ ht => he _ ht)
  exact hh.cont m le_rfl

theorem CxRPer.of_cxPer (hL : 0 < L)
    (h : CxPer j L (fun t : TimeR => f t.time) (TimeR.time ⁻¹' I))
    (hb : ∀ m : ℕ, m ≤ j → ∃ M, ∀ t ∈ I, bcNorm m (f t) ≤ M) : CxRPer j L f I := by
  refine ⟨fun t ht => h.slice ⟨t⟩ ht, hb, fun m hm t ht => ?_⟩
  have ht := (h.of_le hm).tendsto hL ⟨t⟩ ht
  rw [TimeR.nhdsWithin_eq, tendsto_map'_iff] at ht
  exact ht

theorem CxPer.cxRPer (h : CxPer j L f I) (hL : 0 < L) (hc : IsCompact I) : CxRPer j L f I :=
  CxRPer.of_cxPer hL (h.param TimeR.time TimeR.continuous_time.continuousOn (fun _ ht => ht))
    (fun _ hm => (h.of_le hm).bdd hL hc)

theorem CxRPer.continuousOnR_apply (h : CxRPer j L f I) (hL : 0 < L) (x : V d) :
    ContinuousOnR (fun t => f t x) I :=
  TimeR.continuousOn_time_iff.mp ((h.cxPer hL).continuousOn_apply x)

theorem CxRPer.continuousOnR_bcNorm (h : CxRPer k L f I) (hL : 0 < L) :
    ContinuousOnR (fun t => bcNorm k (f t)) I :=
  TimeR.continuousOn_time_iff.mp ((h.cxPer hL).continuousOn_bcNorm hL)

theorem SpatiallyPeriodic.cxRPer {g : V d → E}
    (h : SpatiallyPeriodic j L g) : CxRPer j L (fun _ => g) I := by
  refine ⟨fun _ _ => h, fun _ _ => ⟨_, fun _ _ => le_rfl⟩, ?_⟩
  intro m _ t _
  have hz : bcNorm m (0 : V d → E) = 0 := norm_zero (E := BUC m (V d) E)
  simp only [sub_self, hz]
  exact tendsto_const_nhds

theorem CxRPer.exists_jetOn (h : CxRPer k L f I) (hL : 0 < L) :
    ∃ C, ∀ t ∈ I, JetBoundOn k 1 1 (f t) univ C := by
  obtain ⟨C, hC⟩ := h.bdd k le_rfl
  exact ⟨C, fun _ ht => ((h.slice _ ht).jetOn hL).weaken (hC _ ht)⟩

theorem CxRPer.cxROn (h : CxRPer ∞ L f I) (hL : 0 < L) : CxROn f I univ :=
  ⟨(h.cxPer hL).toSpatialContDiffOn, fun _ hs _ m =>
    let ⟨C, hC⟩ := (h.of_le (nat_le_infty m)).exists_jetOn hL
    ⟨C, fun _ ht _ hx => hC _ ht _ (hs hx)⟩⟩

theorem CxROn.cxRPer (h : CxROn f I univ) (hL : 0 < L) (hp : ∀ t ∈ I, IsPer L (f t)) :
    CxRPer ∞ L f I := by
  refine CxRPer.of_cxPer hL ⟨h.cx, fun _ ht => hp _ ht⟩ ?_
  intro m hm
  obtain ⟨C, hC⟩ := h.jets (subset_univ _) (isCompact_closure_perBox L) m
  refine ⟨C, fun t ht => csSup_le (univ_nonempty.image _) ?_⟩
  rintro _ ⟨x, -, rfl⟩
  obtain ⟨k, hk⟩ := exists_shift_mem_perBox hL x
  rw [← (IsPer.jetNorm (hp t ht) m 1 1).perShift x k]
  exact (hC ⟨t⟩ ht _ (subset_closure hk)).le

end

open TopologicalSpace Topology

/-! ## Second countability -/

section
variable {𝕜 : Type*} [RCLike 𝕜] [NormedSpace 𝕜 E] [SecondCountableTopology E]

private theorem secondCurry {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] (k : ℕ) :
    SecondCountableTopology (F [×k]→L[ℝ] E) := by
  induction k with
  | zero =>
    exact (continuousMultilinearCurryFin0 ℝ F E).toHomeomorph.secondCountableTopology
  | succ k ih =>
    exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => F)
      E).toHomeomorph.secondCountableTopology

theorem perBUC.secondCountableTopology (hL : 0 < L) :
    SecondCountableTopology (perBUC 𝕜 k L d E) := by
  let J (u : {u : BUC k (V d) E // IsPer L ⇑u}) (i : {i : ℕ // i ≤ k}) :=
    BUC.iterMap u.val i.val i.property
  have hc : Continuous J :=
    continuous_pi fun i => (BUC.continuous_iterMap _ i.property).comp continuous_subtype_val
  have h : IsInducing J := by
    refine isInducing_iff_nhds.mpr fun u => le_antisymm (hc.tendsto u).le_comap ?_
    rw [← tendsto_id', tendsto_subtype_rng]
    exact BUC.tendsto_of_per hL (Eventually.of_forall fun w => w.property) u.property
      (fun i hi => tendsto_pi_nhds.mp (show Tendsto J _ (𝓝 (J u)) from tendsto_comap) ⟨i, hi⟩)
  have : ∀ i, SecondCountableTopology (V d [×i]→L[ℝ] E) := secondCurry
  exact h.secondCountableTopology

end

/-! ## Measurability -/

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

theorem aestronglyMeasurable_of_separates {X Y ι : Type*}
    [TopologicalSpace X] [PolishSpace X]
    [TopologicalSpace Y] [SecondCountableTopology Y] [MetrizableSpace Y]
    [Countable ι] (p : ι → X → Y)
    (hc : ∀ i, Continuous (p i)) (hs : ∀ x y, (∀ i, p i x = p i y) → x = y)
    {f : α → X} (hm : ∀ i, AEStronglyMeasurable (p i ∘ f) μ) :
    AEStronglyMeasurable f μ := by
  borelize X Y
  have he : MeasurableEmbedding (fun x i => p i x) :=
    (continuous_pi hc).measurableEmbedding (fun x y e => hs x y (congrFun e))
  exact (he.aemeasurable_comp_iff.mp
    (aemeasurable_pi_iff.mpr fun i => (hm i).aemeasurable)).aestronglyMeasurable

theorem BUC.aestronglyMeasurable_of_per [SecondCountableTopology E] [CompleteSpace E]
    (hL : 0 < L) {f : α → BUC k (V d) E}
    (hp : ∀ᵐ a ∂μ, IsPer L ⇑(f a))
    (hm : ∀ x, AEStronglyMeasurable (fun a => f a x) μ) :
    AEStronglyMeasurable f μ := by
  classical
  let M := perBUC ℝ k L d E
  let g (a : α) : M := if h : f a ∈ M then ⟨f a, h⟩ else 0
  have he : ∀ᵐ a ∂μ, (g a).val = f a :=
    hp.mono fun a ha => by simp [g, show f a ∈ M from ha]
  have : SecondCountableTopology M := perBUC.secondCountableTopology hL
  have hg : AEStronglyMeasurable g μ := by
    refine aestronglyMeasurable_of_separates (fun i u => u.val (denseSeq (V d) i))
      (fun i => (BUC.evalCLM ℝ _).continuous.comp continuous_subtype_val) ?_ ?_
    · exact fun u v h => Subtype.ext (DFunLike.coe_injective
        ((denseRange_denseSeq _).equalizer u.val.continuous v.val.continuous (funext h)))
    · intro i
      refine (hm (denseSeq _ i)).congr (he.mono fun _ ha => ?_)
      simp only [Function.comp_apply, ha]
  exact (continuous_subtype_val.comp_aestronglyMeasurable hg).congr he

/-! ## Bounded measurable inputs -/

section MeasPer
variable {f g : ℝ → V d → E} {u : ℝ → BUC k (V d) E}

theorem MeasPer.per (h : MeasPer k L f I) (t) (ht : t ∈ I) : IsPer L (f t) :=
  (h.slice t ht).per

theorem MeasPer.of_le (h : MeasPer k L f I) (hL : 0 < L) {m : ℕ} (hm : m ≤ k) :
    MeasPer m L f I :=
  ⟨fun _ ht => (h.slice _ ht).of_le (by exact_mod_cast hm),
    h.bdd.imp fun _ hb _ ht => ((h.slice _ ht).bcNorm_mono hL hm).trans (hb _ ht), h.meas⟩

theorem MeasPer.congr (h : MeasPer k L f I) (hI : MeasurableSet I)
    (he : EqOn g f I) : MeasPer k L g I :=
  ⟨fun _ ht => he ht ▸ h.slice _ ht, h.bdd.imp (fun _ h _ ht => he ht ▸ h _ ht),
    fun x => (h.meas x).congr ((ae_restrict_mem hI).mono fun _ ht => congrFun (he ht).symm x)⟩

theorem SpatiallyPeriodic.measPer {g : V d → E}
    (h : SpatiallyPeriodic k L g) : MeasPer k L (fun _ => g) I :=
  ⟨fun _ _ => h, ⟨_, fun _ _ => le_rfl⟩, fun _ => aestronglyMeasurable_const⟩

theorem CxRPer.measPer (h : CxRPer k L f I) (hL : 0 < L) (hI : MeasurableSet I) :
    MeasPer k L f I :=
  ⟨h.slice, h.bdd k le_rfl, fun x => (h.continuousOnR_apply hL x).aestronglyMeasurable hI⟩

theorem CxPer.measPer (h : CxPer k L f I) (hL : 0 < L) (hc : IsCompact I) :
    MeasPer k L f I :=
  (h.cxRPer hL hc).measPer hL hc.measurableSet

theorem MeasPer.of_buc (hu : HistOn u I) (hp : ∀ t ∈ I, IsPer L ⇑(u t)) :
    MeasPer k L (fun t => ⇑(u t)) I :=
  ⟨fun _ ht => BUC.perX (hp _ ht), hu.bdd,
    fun x => (BUC.evalCLM ℝ x).continuous.comp_aestronglyMeasurable hu.meas⟩

theorem MeasPer.of_lift (hI : MeasurableSet I) (hp : ∀ t ∈ I, IsPer L (f t))
    (hu : HistOn u I) (he : ∀ t ∈ I, ⇑(u t) = f t) :
    MeasPer k L f I :=
  (MeasPer.of_buc hu (fun _ ht => he _ ht ▸ hp _ ht)).congr hI fun _ ht => (he _ ht).symm

theorem MeasPer.coe_toBUC (h : MeasPer k L f I) (hL : 0 < L) (t) (ht : t ∈ I) :
    ⇑(toBUC k (f t)) = f t :=
  (h.slice t ht).coe_toBUC hL

variable [SecondCountableTopology E] [CompleteSpace E]

theorem MeasPer.histOn_buc (h : MeasPer k L (fun t => ⇑(u t)) I)
    (hL : 0 < L) (hI : MeasurableSet I) : HistOn u I :=
  ⟨BUC.aestronglyMeasurable_of_per hL ((ae_restrict_mem hI).mono h.per) h.meas, h.bdd⟩

theorem MeasPer.histOn_toBUC (h : MeasPer k L f I) (hL : 0 < L) (hI : MeasurableSet I) :
    HistOn (fun t => toBUC k (f t)) I :=
  (h.congr hI (fun t ht => h.coe_toBUC hL t ht)).histOn_buc hL hI

theorem MeasPer.exists_buc (h : MeasPer k L f I) (hL : 0 < L) (hI : MeasurableSet I) :
    ∃ u : ℝ → BUC k (V d) E, HistOn u I ∧ ∀ t ∈ I, ⇑(u t) = f t :=
  ⟨_, h.histOn_toBUC hL hI, h.coe_toBUC hL⟩

end MeasPer

end Vorticity

end

end OAI.Analysis.IncompressibleFlow
