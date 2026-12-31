module

public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.TubeLemmas
public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Schedule.Statement
public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.TrackingTheory
public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.SobolevFlow
import Mathlib.Topology.Baire.BaireMeasurable
import Mathlib.Analysis.Convex.PartitionOfUnity

/-!
# Settings and realization (V §§16.1–2)

* The common basin, settings map and ancient section.
* `measurements`: physical meaning.
* `targets`, `Good.realize`: to prepare settings it suffices to
  prepare velocities in L⁴. Uniform transfer around any compact
  family of targets in the auxiliary basin Ω; also an ingredient
  of §17 (with a relative constraint).
-/

open OAI.Analysis.Fourier.WeightedSobolev OAI.Analysis.VectorCalculus
open OAI.MathematicalPhysics.NavierStokes.StableCascade
open scoped OAI.Analysis.NormEstimates

@[expose] public noncomputable section
namespace OAI.MathematicalPhysics.NavierStokes.ReturningProfiles

open Set Filter Topology
open scoped Analysis.NormEstimates.FastNormed Analysis.VectorCalculus.FastVector
  Analysis.HeatKernel.FastLp Analysis.Fourier.WeightedSobolev.FastSob FastSpace

/-!
## Some tools for continuous families
-/

section

variable {X K Y : Type*} [TopologicalSpace X] [TopologicalSpace K] [TopologicalSpace Y]

/-- Curried continuous family: semantics where the original is continuous. -/
theorem mkD_on {s : Set X} (f : X → K → Y) (g : C(K, Y))
    (h : ContinuousOn (Function.uncurry f) (s ×ˢ univ)) :
    ContinuousOn (fun x => ContinuousMap.mkD (f x) g) s ∧
      ∀ x ∈ s, ∀ k, ContinuousMap.mkD (f x) g k = f x k := by
  refine ⟨ContinuousMap.continuousOn_mkD_of_uncurry _ _ h, fun x hx k => ?_⟩
  have hc : Continuous (fun k : K => (x, k)) := continuous_const.prodMk continuous_id
  exact ContinuousMap.mkD_apply_of_continuous
    (show Continuous (f x) from h.comp_continuous hc (fun _ => ⟨hx, trivial⟩))

end

/-!
## Settings and the ancient section

Pointwise settings, common basin, stability, and section by ancient
slices.

`observe` is the auxiliary settings map allowing launches in L⁴
to depend on viscosity. This simplifies both preparation (V §16)
and topology (V §17). For good schedules:

* `observe` maps Ω into M continuously.
* The actual settings map Σ from B is the restriction along the
  diagonal.
* `ancient` gives a continuous section on M.
-/

namespace Schedule

variable {s : Schedule} {ν : ℝ} {P : ProfileClass} {x : E}

/-! ### Pointwise settings and ancient slices -/

theorem units_mem (hν : 0 < ν) {a : Settings} (ha : a ∈ P.settings) :
    units ν a ∈ P.settings :=
  ⟨mul_pos hν ha.1, ha.2⟩

theorem units_inv (hν : 0 < ν) (a : Settings) : units ν⁻¹ (units ν a) = a :=
  Prod.ext (inv_mul_cancel_left₀ hν.ne' _) rfl

theorem units_readout (hν : 0 < ν) (x : E) :
    units ν (readout ν x) = settingsMap (ν⁻¹ • x) :=
  Prod.ext (mul_inv_cancel_left₀ hν.ne' _) rfl

theorem continuous_units : Continuous (Function.uncurry units) :=
  (continuous_fst.mul continuous_snd.fst).prodMk continuous_snd.snd

theorem tracks_readout (hν : 0 < ν) (hx : ν⁻¹ • x ∈ P.basinE) :
    Tracks (ν⁻¹ • x) (units ν (readout ν x)) := by
  rw [units_readout hν]
  exact P.tracks hx

theorem analyticAt_readout [BasinTheory] (hP : P.Stable) (hν : 0 < ν)
    {x : E} (hx : ν⁻¹ • x ∈ P.basinE) :
    AnalyticAt ℝ (Function.uncurry readout) (ν, x) := by
  have i : AnalyticAt ℝ (fun p => p.1⁻¹) (ν, x) := analyticAt_fst.inv hν.ne'
  have a : AnalyticAt ℝ (fun p => settingsMap (p.1⁻¹ • p.2)) (ν, x) :=
    (BasinTheory.analytic_settings hP hx).comp_of_eq (i.smul analyticAt_snd) rfl
  exact (i.mul (analyticAt_fst.comp a)).prod (analyticAt_snd.comp a)

section
variable [SpaceTheory] [FlowTheory]

theorem continuousOn_sliceAt (P : ProfileClass) :
    ContinuousOn (Function.uncurry sliceAt) (Ioi 0 ×ˢ P.settings) :=
  continuousOn_fst.smul (P.continuousOn_slice.comp continuous_units.continuousOn
    fun _ hp => units_mem hp.1 hp.2)

variable [RecognitionTheory]

theorem readout_mem (hν : 0 < ν) (hx : ν⁻¹ • x ∈ P.basinE) :
    readout ν x ∈ P.settings :=
  units_mem (inv_pos.mpr hν) (P.settingsMap_mem hx)

theorem of_tracks (hν : 0 < ν) {a : Settings} (ha : a ∈ P.settings)
    (ht : Tracks (ν⁻¹ • x) (units ν a)) :
    ν⁻¹ • x ∈ P.basinE ∧ readout ν x = a :=
  ⟨⟨_, units_mem hν ha, ht⟩, by rw [readout, ht.settingsMap_eq, units_inv hν]⟩

theorem sliceAt_spec (hν : 0 < ν) {a : Settings} (ha : a ∈ P.settings) :
    ν⁻¹ • sliceAt ν a ∈ P.basinE ∧ readout ν (sliceAt ν a) = a := by
  apply of_tracks hν ha
  rw [sliceAt, inv_smul_smul₀ hν.ne']
  exact tracks_slice (units_mem hν ha).1 (P.returning ha.2.2)

end

/-! ### Schedule constraints -/

theorem continuous_inv_viscosity (s : Schedule) :
    Continuous (fun ν : s.K => ν.val⁻¹) :=
  continuous_subtype_val.inv₀ fun ν => (s.pos ν).ne'

section
variable [SpaceTheory] [FlowTheory]

theorem M_nonempty (hl : IsLocallyConstant s.assign) : s.M.Nonempty := by
  have h (P : ProfileClass) : P.settings.Nonempty :=
    ⟨(1, 0, P.nonempty.some), (zero_lt_one : (0 : ℝ) < 1), trivial, P.nonempty.some_mem⟩
  choose a ha using h
  exact ⟨⟨_, (hl.comp a).continuous⟩, fun _ => ha _⟩

variable [RecognitionTheory] [BasinTheory]

/-- A continuous path taking values in the disjoint open basins
stays in one of them (apply
`IsLocallyConstant.apply_eq_of_preconnectedSpace`). -/
theorem rigidity {X : Type} [TopologicalSpace X] {v : X → H} (hv : Continuous v)
    {P : X → ProfileClass} (hs : ∀ x, (P x).Stable) (h : ∀ x, v x ∈ (P x).basin) :
    IsLocallyConstant P := by
  refine (IsLocallyConstant.iff_eventually_eq P).mpr fun x => ?_
  filter_upwards [hv.continuousAt.eventually
    ((BasinTheory.isOpen_basin (hs x)).mem_nhds (h x))] with y hy
  exact of_not_not fun ne => disjoint_left.mp ((P y).disjoint_basin ne) (h y) hy

theorem locallyConstant {f : H} (hf : f ∈ s.B) (hs : ∀ μ, (s.assign μ).Stable) :
    IsLocallyConstant s.assign :=
  rigidity (s.continuous_inv_viscosity.smul (continuous_const (y := f))) hs hf

end

theorem meagre_unstable [BasinTheory] (μ : s.K) (hμ : ¬ (s.assign μ).Stable) : IsMeagre s.B := by
  let e : H ≃ₜ H := .smulOfNeZero _ (inv_ne_zero (s.pos μ).ne')
  exact ((BasinTheory.basin_meagre hμ).preimage_of_isOpenMap e.continuous e.isOpenMap).mono
    (fun f hf => hf μ)

/-! ### Good schedules -/

theorem continuous_diagonal (s : Schedule) :
    Continuous (fun f : H => ContinuousMap.const s.K (incl f)) :=
  ContinuousMap.const'.continuous.comp incl.continuous

theorem const_mem_Ω {f : H} : ContinuousMap.const s.K (incl f) ∈ s.Ω ↔ f ∈ s.B := by
  change (∀ ν : s.K, ν.val⁻¹ • incl f ∈ (s.assign ν).basinE) ↔
    (∀ ν : s.K, incl (ν.val⁻¹ • f) ∈ (s.assign ν).basinE)
  simp only [map_smul]

namespace Good

variable (h : s.Good)
include h

variable [BasinTheory]

theorem isOpen_Ω : IsOpen s.Ω := by
  rw [isOpen_iff_mem_nhds]
  intro w hw
  refine eventually_compact
    (p := fun (v : C(s.K, E)) μ => μ.val⁻¹ • v μ ∈ (s.assign μ).basinE) fun μ => ?_
  have c : Continuous (fun p : C(s.K, E) × s.K => p.2.val⁻¹ • p.1 p.2) :=
    (s.continuous_inv_viscosity.comp continuous_snd).smul (continuous_fst.eval continuous_snd)
  filter_upwards [continuousAt_snd.eventually (h.1.eventually_eq μ), c.continuousAt.eventually
    ((BasinTheory.isOpen_basinE (h.2 μ)).mem_nhds (hw μ))] with p he hp
  rwa [he]

theorem isOpen_B : IsOpen s.B := by
  have e : s.B = (fun f => ContinuousMap.const s.K (incl f)) ⁻¹' s.Ω :=
    Set.ext fun _ => const_mem_Ω.symm
  exact e.symm ▸ h.isOpen_Ω.preimage s.continuous_diagonal

private theorem observe_on :
    ContinuousOn s.observe s.Ω ∧ ∀ w ∈ s.Ω, ∀ μ, s.observe w μ = readout μ (w μ) := by
  refine mkD_on (fun (w : C(s.K, E)) (μ : s.K) => readout μ (w μ)) _ ?_
  rintro ⟨w, μ⟩ ⟨hw, -⟩
  have c : Continuous (fun p : C(s.K, E) × s.K => (p.2.val, p.1 p.2)) :=
    (continuous_subtype_val.comp continuous_snd).prodMk (continuous_fst.eval continuous_snd)
  exact ((analyticAt_readout (h.2 μ) (s.pos μ) (hw μ)).continuousAt.comp_of_eq
    c.continuousAt rfl).continuousWithinAt

theorem continuousOn_observe : ContinuousOn s.observe s.Ω := h.observe_on.1

theorem continuousOn_map : ContinuousOn s.map s.B :=
  h.continuousOn_observe.comp s.continuous_diagonal.continuousOn fun _ hf => const_mem_Ω.mpr hf

theorem observe_apply {w : C(s.K, E)} (hw : w ∈ s.Ω) (μ : s.K) :
    s.observe w μ = readout μ (w μ) := h.observe_on.2 w hw μ

theorem map_apply {f : H} (hf : f ∈ s.B) (μ : s.K) :
    s.map f μ = readout μ (incl f) :=
  h.observe_apply (const_mem_Ω.mpr hf) μ

variable [SpaceTheory] [FlowTheory] [RecognitionTheory]

theorem observe_mem {w : C(s.K, E)} (hw : w ∈ s.Ω) : s.observe w ∈ s.M := by
  intro μ
  rw [h.observe_apply hw]
  exact readout_mem (s.pos μ) (hw μ)

theorem map_mem {f : H} (hf : f ∈ s.B) : s.map f ∈ s.M :=
  h.observe_mem (const_mem_Ω.mpr hf)

section
omit [RecognitionTheory] [BasinTheory]

private theorem ancient_on :
    ContinuousOn s.ancient s.M ∧ ∀ a ∈ s.M, ∀ μ, s.ancient a μ = sliceAt μ (a μ) := by
  refine mkD_on (fun (a : C(s.K, Settings)) (μ : s.K) => sliceAt μ (a μ)) _ ?_
  rintro ⟨a, μ⟩ ⟨ha, -⟩
  have c : Continuous (fun p : C(s.K, Settings) × s.K => (p.2.val, p.1 p.2)) :=
    (continuous_subtype_val.comp continuous_snd).prodMk (continuous_fst.eval continuous_snd)
  have hlim : Tendsto (fun p => (p.2.val, p.1 p.2)) (𝓝[s.M ×ˢ univ] (a, μ))
      (𝓝[Ioi 0 ×ˢ (s.assign μ).settings] (μ.val, a μ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨c.continuousWithinAt, ?_⟩
    filter_upwards [self_mem_nhdsWithin,
      continuousWithinAt_snd.eventually (h.1.eventually_eq μ)] with p hp he
    exact ⟨s.pos p.2, he ▸ hp.1 p.2⟩
  exact ((continuousOn_sliceAt _ (μ.val, a μ) ⟨s.pos μ, ha μ⟩).tendsto.comp hlim : _)

theorem continuousOn_ancient : ContinuousOn s.ancient s.M := h.ancient_on.1

theorem ancient_apply {a : C(s.K, Settings)} (ha : a ∈ s.M) (μ : s.K) :
    s.ancient a μ = sliceAt μ (a μ) :=
  h.ancient_on.2 _ ha μ

end

omit [BasinTheory] in
theorem ancient_mem {a : C(s.K, Settings)} (ha : a ∈ s.M) : s.ancient a ∈ s.Ω := by
  intro μ
  rw [h.ancient_apply ha]
  exact (sliceAt_spec (s.pos μ) (ha μ)).1

theorem observe_ancient {a : C(s.K, Settings)} (ha : a ∈ s.M) :
    s.observe (s.ancient a) = a := by
  refine ContinuousMap.ext fun μ => ?_
  rw [h.observe_apply (h.ancient_mem ha), h.ancient_apply ha]
  exact (sliceAt_spec (s.pos μ) (ha μ)).2

omit [SpaceTheory] [FlowTheory] [RecognitionTheory] in
/-- Uniform tracking and cone on a neighborhood of each compact
subset of B, simultaneously at all viscosities in K. -/
theorem uniform {L : Set H} (hc : IsCompact L) (hL : L ⊆ s.B) :
    ∃ C ≥ 1, ∀ᶠ f in 𝓝ˢ L, f ∈ s.B ∧
      ∀ μ : s.K, TracksBounded C (μ.val⁻¹ • incl f) (units μ (s.map f μ)) := by
  let n (p : H × s.K) := p.2.val⁻¹ • p.1
  have cn : Continuous n :=
    (s.continuous_inv_viscosity.comp continuous_snd).smul continuous_fst
  obtain ⟨C, hC, bound⟩ := BasinTheory.compact_uniform
    ((hc.prod isCompact_univ).image cn) (by
      rintro _ ⟨⟨f, μ⟩, hf, rfl⟩
      exact ⟨_, h.2 μ, hL hf.1 μ⟩)
  refine ⟨C, hC, mem_nhdsSet_iff_forall.mpr fun f hf => ?_⟩
  have hb : ∀ᶠ g in 𝓝 f, ∀ μ,
      TracksBounded C (incl (n (g, μ))) (settingsMap (incl (n (g, μ)))) :=
    eventually_compact fun μ => by
      have mem : n (f, μ) ∈ n '' (L ×ˢ univ) := ⟨_, ⟨hf, trivial⟩, rfl⟩
      exact cn.continuousAt.eventually (bound.filter_mono (nhds_le_nhdsSet mem))
  filter_upwards [h.isOpen_B.mem_nhds (hL hf), hb] with g hg bg
  refine ⟨hg, fun μ => ?_⟩
  rw [h.map_apply hg, units_readout (s.pos μ), ← map_smul]
  exact bg μ

end Good
end Schedule

/-!
## Physical events

Relating the settings to the actual viscosity-ν regular solution.
-/

section

variable {ν : ℝ} {f : H}

private theorem singularSite_rescale {T : ℝ} {z : R3}
    {u v : ℝ → R3 → R3} (hν : 0 < ν)
    (h : ∀ t ∈ Ioo 0 T, ∀ x, v (ν * t) x = ν⁻¹ • u t x)
    (hu : SingularSite T z u) :
    SingularSite (ν * T) z v := by
  intro r hr B
  obtain ⟨t, ht, hgap, x, hx, hv⟩ := hu (min r (r / ν)) (lt_min hr (div_pos hr hν)) (ν * B)
  refine ⟨ν * t, ⟨mul_pos hν ht.1, (mul_lt_mul_iff_right₀ hν).mpr ht.2⟩, ?_,
    x, (lt_min_iff.mp hx).1, ?_⟩
  · rw [← mul_sub]
    exact (lt_div_iff₀' hν).mp (lt_min_iff.mp hgap).2
  · rw [h t ht, norm_smul_of_nonneg (inv_pos.mpr hν).le]
    exact (lt_inv_mul_iff₀ hν).mpr hv

private theorem singularSite_iff {T : ℝ} {z : R3}
    {u v : ℝ → R3 → R3} (hν : 0 < ν)
    (h : ∀ t ∈ Ioo 0 T, ∀ x, v (ν * t) x = ν⁻¹ • u t x) :
    SingularSite T z u ↔ SingularSite (ν * T) z v := by
  refine ⟨singularSite_rescale hν h, fun hv => ?_⟩
  rw [← inv_mul_cancel_left₀ hν.ne' T]
  apply singularSite_rescale (inv_pos.mpr hν) _ hv
  intro t ht x
  have hvx := h _ ⟨mul_pos (inv_pos.mpr hν) ht.1, (inv_mul_lt_iff₀ hν).mpr ht.2⟩ x
  rw [mul_inv_cancel_left₀ hν.ne'] at hvx
  rw [hvx, inv_smul_smul₀ (inv_ne_zero hν.ne')]

variable [FlowTheory]

theorem singularSite_physical_iff {T : ℝ} (hν : 0 < ν) (hl : (T : EReal) ≤ lifeH ν f)
    (z : R3) :
    SingularSite T z (fun t => SobolevSolution.solution ν 1 f.val t) ↔
    SingularSite (ν * T) z (fun t => (S t (ν⁻¹ • incl f)).bcf) :=
  singularSite_iff hν fun _ ht => speed_unit hν ht.1.le ((EReal.coe_lt_coe ht.2).trans_le hl)

namespace Schedule

variable [SpaceTheory] [RecognitionTheory]

theorem realizes_of_tracks (hν : 0 < ν) {a : Settings}
    (ht : Tracks (ν⁻¹ • incl f) (units ν a)) :
    Realizes ν f a := by
  obtain ⟨life_eq, singular⟩ := ht.recognize
  have lifeH_eq : lifeH ν f = a.1 := lifeH_eq_physical hν life_eq
  refine ⟨pos_of_mul_pos_right ht.pos hν.le, lifeH_eq, fun z => ?_, ht, fun b hb => ?_⟩
  · exact (singularSite_physical_iff hν lifeH_eq.ge z).trans (singular z)
  · rw [← units_inv hν b, hb.unique ht, units_inv hν]

theorem measurements : Measurements := by
  intro ν hν P f hf
  have h : ν⁻¹ • incl f ∈ P.basinE := by
    rw [← map_smul]
    exact hf
  exact ⟨readout_mem hν h, realizes_of_tracks hν (tracks_readout hν h)⟩

end Schedule
end

/-!
## Achieving settings by early preparation

`targets`: approximation in L⁴ by Sobolev targets (also allows
a relative constraint for V §17).

`of_regular_restart`: a regular restart subtracts elapsed time.

`transfer`: uniform control of settings near a compact family.
Apply to the ancient slices over a compact set of viscosity-time-
site-pose specifications, or directly to a compact family of curves
in the auxiliary basin Ω.

`Good.realize`: thus to approximately achieve the settings of a
target in Ω, just prepare to reach close enough to that target early
enough.
-/

namespace Schedule

/-! ### Output curves and targets -/

section
variable (s : Schedule)

structure Through (t : ℝ) (f : H) : Prop where
  nonneg : 0 ≤ t
  lt (ν : s.K) : t < lifeH ν f

def output (t : ℝ) (f : H) : C(s.K, E) :=
  ContinuousMap.mkD (fun ν => incl (SH ν t f)) 0

def Reaches (ε t : ℝ) (f : H) (x : C(s.K, E)) : Prop :=
  s.Through t f ∧ dist (s.output t f) x < ε

private theorem output_on (t : ℝ) :
    ContinuousOn (s.output t) {f | s.Through t f} ∧
    ∀ f, s.Through t f → ∀ ν, s.output t f ν = incl (SH ν t f) := by
  refine mkD_on (fun f (ν : s.K) => incl (SH ν t f)) _ ?_
  rintro ⟨f, ν⟩ ⟨(hf : s.Through t f), -⟩
  have c : ContinuousAt (fun p => SH p.2.val t p.1) (f, ν) :=
    (continuousAt_SH (x := (f, ν)) (t := fun _ => t)
      (continuous_subtype_val.comp continuous_snd).continuousAt
      continuousAt_const continuousAt_fst (s.pos ν) (hf.lt ν)).2
  exact (incl.continuous.continuousAt.comp c).continuousWithinAt

theorem continuousOn_output (t : ℝ) :
    ContinuousOn (s.output t) {f | s.Through t f} :=
  (s.output_on t).1

theorem output_apply {t : ℝ} {f : H} (hf : s.Through t f) (ν : s.K) :
    s.output t f ν = incl (SH ν t f) :=
  (s.output_on t).2 f hf ν

variable [SpaceTheory] {Q : Type} [MetricSpace Q] [CompactSpace Q]

/-- Relative approximation of a family in E by a family in H. -/
theorem approximate (w : C(Q, E)) (b : C(Q, H)) {ε : ℝ} (he : 0 < ε) :
    ∃ v : C(Q, H), ∀ q, dist (incl (v q)) (w q) < ε ∧
      (incl (b q) = w q → v q = b q) := by
  let T q : Set H := incl ⁻¹' Metric.ball (w q) ε ∩ {y | incl (b q) = w q → y = b q}
  refine exists_continuous_forall_mem_convex_of_local (t := T) (fun q => ?_) (fun q => ?_)
  · refine ((convex_ball _ _).linear_preimage incl.toLinearMap).inter ?_
    by_cases h : incl (b q) = w q
    · simpa only [h, true_implies, ofPred_eq_eq_singleton] using convex_singleton (b q)
    · simpa only [h, false_implies, ofPred_true] using convex_univ
  have cb : Continuous (fun q => incl (b q)) := incl.continuous.comp b.continuous
  by_cases h : incl (b q) = w q
  · exact ⟨_, (isOpen_lt (cb.dist w.continuous) continuous_const).mem_nhds
      (show dist (incl (b q)) (w q) < ε by simpa [h]),
      b, b.continuous.continuousOn, fun _ hv => ⟨hv, fun _ => rfl⟩⟩
  · obtain ⟨y, hy⟩ := SpaceTheory.denseRange_incl.exists_dist_lt (w q) he
    exact ⟨_, inter_mem
      (w.continuous.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball.mpr hy)))
      ((isOpen_ne_fun cb w.continuous).mem_nhds h), fun _ => y, continuousOn_const,
      fun _ hv => ⟨Metric.mem_ball'.mpr hv.1, fun heq => (hv.2 heq).elim⟩⟩

/-- Choose regular targets; hitting the chosen tolerance suffices. -/
theorem targets (w : C(Q, C(s.K, E))) (b : C(Q, H)) {ε : ℝ} (he : 0 < ε) :
    ∃ v : C(s.K × Q, Sobolev 3 R3),
      (∀ p, Solenoidal (v p)) ∧
      (∀ ν q, incl (b q) = w q ν → v (ν, q) = (b q).val) ∧
      ∃ δ > 0, ∀ q (f : H) (t : ℝ), 0 ≤ t →
        (∀ ν : s.K, t < lifeH ν f ∧ dist (SobolevSolution.solution ν 1 f.val t) (v (ν, q)) < δ) →
        s.Reaches ε t f (w q) := by
  let W : C(s.K × Q, E) := ⟨_, (w.continuous.comp continuous_snd).eval continuous_fst⟩
  obtain ⟨v, hv⟩ := approximate W ⟨_, b.continuous.comp continuous_snd⟩ (half_pos he)
  obtain ⟨δ, hd, hδ⟩ := Metric.uniformContinuous_iff.mp incl.uniformContinuous _ (half_pos he)
  refine ⟨⟨_, continuous_subtype_val.comp v.continuous⟩, fun p => (v p).solenoidal,
    fun ν q e => congrArg Subtype.val ((hv (ν, q)).2 e), δ, hd, fun q f t ht hit => ?_⟩
  have hf : s.Through t f := ⟨ht, fun ν => (hit ν).1⟩
  refine ⟨hf, (ContinuousMap.dist_lt_iff he).mpr fun ν => ?_⟩
  rw [s.output_apply hf, ← add_halves ε]
  refine (dist_triangle _ (incl (v (ν, q))) _).trans_lt (add_lt_add (hδ ?_) (hv (ν, q)).1)
  rw [Subtype.dist_eq, coe_SH (s.pos ν) ht (hf.lt ν)]
  exact (hit ν).2

end

/-! ### Regular restart -/

/-- Add back the elapsed time. -/
def delay (t : ℝ) (a : Settings) : Settings :=
  (t + a.1, a.2)

section

variable {P : ProfileClass} {ν t : ℝ} {f : H}
variable [SpaceTheory] [FlowTheory]

theorem tracks_after_iff (hν : 0 < ν) (ht : 0 ≤ t) (hl : t < lifeH ν f) {a : Settings}
    (ha : a ∈ P.settings) :
    Tracks (ν⁻¹ • incl (SH ν t f)) (units ν a) ↔
    Tracks (ν⁻¹ • incl f) (units ν (delay t a)) := by
  have h := tracks_restart_iff (z := 0) (a := units ν a) (mul_nonneg hν.le ht)
    ((lt_lifeH_iff hν).mp hl) zero_lt_one (units_mem hν ha).1 (P.returning ha.2.2)
  simpa [restart, undo, S_incl_unit hν ht hl, units, delay, mul_add] using h

variable [RecognitionTheory]

theorem of_regular_restart (hν : 0 < ν) (ht : 0 ≤ t) (hl : t < lifeH ν f)
    (h : ν⁻¹ • incl (SH ν t f) ∈ P.basinE) :
    ν⁻¹ • incl f ∈ P.basinE ∧
      readout ν (incl f) = delay t (readout ν (incl (SH ν t f))) := by
  have ha := readout_mem hν h
  exact of_tracks hν ⟨add_pos_of_nonneg_of_pos ht ha.1, ha.2⟩
    ((tracks_after_iff hν ht hl ha).mp (tracks_readout hν h))

theorem regular_restart (hν : 0 < ν) (ht : 0 ≤ t) (hl : t < lifeH ν f)
    (h : ν⁻¹ • incl f ∈ P.basinE) :
    ν⁻¹ • incl (SH ν t f) ∈ P.basinE ∧
      readout ν (incl (SH ν t f)) = delay (-t) (readout ν (incl f)) := by
  have tr := tracks_readout hν h
  have hT : t < (readout ν (incl f)).1 := by
    rwa [show lifeH ν f = (readout ν (incl f)).1 from
      lifeH_eq_physical hν tr.recognize.1, EReal.coe_lt_coe_iff] at hl
  have ha : delay (-t) (readout ν (incl f)) ∈ P.settings :=
    ⟨(neg_add_cancel t).symm.trans_lt (add_lt_add_right hT _), (readout_mem hν h).2⟩
  refine of_tracks hν ha ((tracks_after_iff hν ht hl ha).mpr ?_)
  simpa only [delay, add_neg_cancel_left]

end

/-! ### Uniform transfer -/

variable [BasinTheory] {D : Type} [MetricSpace D] [CompactSpace D]

/-- Closeness in E to a compact family ⇒ in the corresponding
basins and close in (physical) settings. -/
theorem transfer {P : D → ProfileClass} (hl : IsLocallyConstant P) (hs : ∀ d, (P d).Stable)
    {ν : D → ℝ} (hν : Continuous ν) (hp : ∀ d, 0 < ν d)
    {v : D → E} (hv : Continuous v) (h : ∀ d, (ν d)⁻¹ • v d ∈ (P d).basinE)
    {ε : ℝ} (he : 0 < ε) :
    ∃ r > 0, ∀ d x, dist x (v d) < r →
      (ν d)⁻¹ • x ∈ (P d).basinE ∧ dist (readout (ν d) x) (readout (ν d) (v d)) < ε := by
  refine tube hv fun d => ?_
  have cv : Continuous (fun z : D × E => ν z.1) := hν.comp continuous_fst
  have cn : Continuous (fun z : D × E => (ν z.1)⁻¹ • z.2) :=
    (cv.inv₀ fun _ => (hp _).ne').smul continuous_snd
  have cr := (analyticAt_readout (hs d) (hp d) (h d)).continuousAt
  have cd : ContinuousAt (fun z => dist (readout (ν z.1) z.2) (readout (ν z.1) (v z.1))) (d, v d) :=
    (cr.comp_of_eq (cv.prodMk continuous_snd).continuousAt rfl).dist
      (cr.comp_of_eq (cv.prodMk (hv.comp continuous_fst)).continuousAt rfl)
  filter_upwards [continuousAt_fst.eventually (hl.eventually_eq d),
    cn.continuousAt.eventually ((BasinTheory.isOpen_basinE (hs d)).mem_nhds (h d)),
    cd.eventually (gt_mem_nhds (by simpa))] with z heq hz hdist
  exact ⟨heq.symm ▸ hz, hdist⟩

variable [SpaceTheory] [FlowTheory] [RecognitionTheory]

/-- In particular near ancient slices (V §16.2; combine with
`of_regular_restart` for a positive-time entry). On compact sets
the same estimate measured in unit settings rather than physical
settings differs by bounded factors. -/
theorem transfer_slice {P : ProfileClass} (hs : P.Stable) {L : Set (ℝ × Settings)}
    (hc : IsCompact L) (hL : L ⊆ Ioi 0 ×ˢ P.settings) {ε : ℝ} (he : 0 < ε) :
    ∃ r > 0, ∀ ν a, (ν, a) ∈ L → ∀ x, dist x (sliceAt ν a) < r →
      ν⁻¹ • x ∈ P.basinE ∧ dist (readout ν x) a < ε := by
  have := isCompact_iff_compactSpace.mp hc
  obtain ⟨r, hr, h⟩ := transfer (D := L) (.const P)
    (fun _ => hs) continuous_subtype_val.fst (fun d => (hL d.property).1)
    (((continuousOn_sliceAt P).mono hL).domRestrict)
    (fun d => (sliceAt_spec (hL d.property).1 (hL d.property).2).1) he
  refine ⟨r, hr, fun ν a ha x hx => ?_⟩
  rw [← (sliceAt_spec (a := a) (hL ha).1 (hL ha).2).2]
  exact h ⟨_, ha⟩ x hx

/-- Achieve settings close to those of a viscosity-dependent
target launch. The entry tolerance is uniform across the compact
family. -/
theorem Good.realize {s : Schedule} (h : s.Good)
    (w : C(D, C(s.K, E))) (hw : ∀ d, w d ∈ s.Ω) {ε : ℝ} (he : 0 < ε) :
    ∃ r > 0, ∀ d f t, t < r → s.Reaches r t f (w d) →
      f ∈ s.B ∧ dist (s.map f) (s.observe (w d)) < ε := by
  obtain ⟨r, hr, fit⟩ := transfer (D := D × s.K) (h.1.comp_continuous continuous_snd)
    (fun z => h.2 z.2) (continuous_subtype_val.comp continuous_snd) (fun z => s.pos z.2)
    ((w.continuous.comp continuous_fst).eval continuous_snd) (fun z => hw z.1 z.2) (half_pos he)
  refine ⟨min r (ε / 2), lt_min hr (half_pos he), fun d f t ht reach => ?_⟩
  have per (μ : s.K) :
      μ.val⁻¹ • incl f ∈ (s.assign μ).basinE ∧
        dist (readout μ (incl f)) (readout μ (w d μ)) < ε := by
    have near := (ContinuousMap.dist_lt_iff hr).mp (lt_min_iff.mp reach.2).1 μ
    rw [s.output_apply reach.1] at near
    obtain ⟨mem, err⟩ := fit (d, μ) _ near
    obtain ⟨hf, eq⟩ := of_regular_restart (s.pos μ) reach.1.nonneg (reach.1.lt μ) mem
    have small (a : Settings) : dist (delay t a) a < ε / 2 := by
      simpa only [Prod.dist_eq, delay, dist_self, Real.dist_eq, add_sub_cancel_right,
        abs_of_nonneg reach.1.nonneg, max_eq_left reach.1.nonneg] using (lt_min_iff.mp ht).2
    refine ⟨hf, ?_⟩
    rw [eq, ← add_halves ε]
    exact (dist_triangle ..).trans_lt (add_lt_add (small _) err)
  have hf : f ∈ s.B := const_mem_Ω.mp fun μ => (per μ).1
  refine ⟨hf, (ContinuousMap.dist_lt_iff he).mpr fun μ => ?_⟩
  rw [h.map_apply hf, h.observe_apply (hw d)]
  exact (per μ).2

end Schedule
end OAI.MathematicalPhysics.NavierStokes.ReturningProfiles
