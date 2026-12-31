module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Sensor
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.ClipRad
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.MeasureTheory.Integral.DominatedConvergence
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha

/-!
# Localized tests and approximation for feedback

Ha3 test functions in a spacetime tile.

* Periodization of smooth tests supported in the tile interior.
* `Feedback.infill`: approximating forces in the mixed L¹ (time)
  L² (space) norm on a tile using local test classes.
  Chop away a null boundary, use compactly supported tests in the two
  regions separately, and conclude by dominated convergence.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section
open SmoothBranching.Extensions
open scoped SmoothBranching.RealArith
open SmoothBranching

open _root_.Set _root_.Filter MeasureTheory Branching.Ground SmoothBranching.Ground
open scoped Topology _root_.ContDiff ENat SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {P : ℝ} {z : V 4} {f : V 4 → E} {k : ℕ∞}

/-! ## Periodization -/

private theorem gap {K : Set (V 4)} (hK : IsCompact K)
    {d : V 4 → ℝ} (hd : Continuous d) {r : ℝ} (hr : ∀ z ∈ K, d z < r) :
    ∃ b < r, ∀ z ∈ K, d z ≤ b := by
  rcases K.eq_empty_or_nonempty with rfl | h
  · obtain ⟨b, hb⟩ := exists_lt r
    exact ⟨b, hb, by simp⟩
  · obtain ⟨z, hz, he⟩ := hK.exists_isMaxOn h hd.continuousOn
    exact ⟨d z, hr z hz, fun _ hx => he hx⟩

open SmoothBranching.PDE in
/-- Periodize in space, agreeing even near the edge of the cube. -/
theorem exists_tile_space (hf : ContDiff ℝ k f) (hc : HasCompactSupport f)
    (hx : ∀ z ∈ tsupport f, ‖sp z‖ < 1/2) :
    ∃ g : Ground E, Profile k g ∧ ∀ z, sp z ∈ cube → g.uncurry =ᶠ[𝓝 z] f := by
  obtain ⟨b, hb, h⟩ := gap hc continuous_sp.norm hx
  have ho (z) (hz : b < ‖sp z‖) : f z = 0 :=
    image_eq_zero_of_notMem_tsupport fun hz' => hz.not_ge (h z hz')
  refine ⟨Ground.curry (periodize4 f), ⟨?_, fun t => perOn_periodize4 (I := univ) f t trivial⟩,
    fun z hz => ?_⟩
  · rw [uncurry_curry]; exact contDiff_periodize4 hf hb ho
  · rw [uncurry_curry]
    rw [cube, Metric.mem_closedBall, dist_zero_right] at hz
    have hz' : ‖sp z‖ < 1 - b := by rarith [hz, hb]
    filter_upwards [continuous_sp.norm.continuousAt (gt_mem_nhds hz')] with y hy
    calc
      _ = f (tx (y 0) (sp y)) :=
        periodize_eq' (f := fun x => f (tx (y 0) x)) hb
          (fun x hx => ho _ (by simpa using hx)) hy
      _ = _ := by rw [tx_sp]

theorem footprint_touch {F : Type*} [Zero F] {g : Ground F} (hg : ∀ t, Micro.TPer (g t))
    {t : ℝ} {x : V 3} (hx : g t x ≠ 0) :
    ∃ n, tx t (x + Micro.grid n) ∈ footprint g := by
  obtain ⟨n, hn⟩ := PDE.exists_reduce x
  refine ⟨n, tx_mem_footprint ?_ (by rwa [hg])⟩
  rw [cube, Metric.mem_closedBall, dist_zero_right]
  exact hn ▸ PDE.norm_reduce_le x

theorem Profile.quiet {g : Ground E} (hg : Profile k g)
    {t : ℝ} (ht : ∀ z ∈ footprint g, z 0 ≠ t) : g t = 0 := by
  apply funext
  intro x
  by_contra hx
  obtain ⟨n, hn⟩ := footprint_touch hg.per hx
  exact ht _ hn (tx_zero ..)

/-! ## Periodizing also in time -/

private theorem time_gap {a b : ℝ} {K : Set (V 4)} (hK : IsCompact K)
    (ht : ∀ z ∈ K, z 0 ∈ Ioo a b) :
    ∃ δ > 0, ∀ z ∈ K, z 0 ∈ Icc (a + δ) (b - δ) := by
  let d : V 4 → ℝ := fun z => max (a - z 0) (z 0 - b)
  have hc : Continuous d := (continuous_const.sub (continuous_apply _)).max
    ((continuous_apply _).sub continuous_const)
  obtain ⟨r, hr, h⟩ := gap hK hc (fun z hz =>
    max_lt (sub_neg.mpr (ht z hz).1) (sub_neg.mpr (ht z hz).2))
  refine ⟨-r, neg_pos.mpr hr, fun z hz => ?_⟩
  obtain ⟨h1, h2⟩ := max_le_iff.mp (h z hz)
  exact ⟨by rarith [h1], by rarith [h2]⟩

private def clockPart (P t : ℝ) : ℝ := t - slabNo P t * P

private theorem clockPart_mem (hp : 0 < P) (t : ℝ) : clockPart P t ∈ Icc 0 P :=
  ⟨sub_nonneg.mpr (slabNo_le hp t), by unfold clockPart; rarith [lt_slabNo_add hp t]⟩

private theorem clockPart_eq {F : Type*} [Zero F] (hp : 0 < P)
    {w : ℝ → F} {δ : ℝ} (hd : 0 < δ)
    (hw : ∀ t, t ∉ Icc δ (P-δ) → w t = 0)
    {t : ℝ} (ht : t ∈ Ioo (-δ) (P+δ)) :
    w (clockPart P t) = w t := by
  by_cases he : slabNo P t = 0
  · simp [clockPart, he]
  rw [hw t, hw]
  · rintro ⟨hl, hr⟩
    unfold clockPart at hl hr
    rcases lt_or_gt_of_ne he with h | h
    · have : (slabNo P t : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h
      rarith [mul_le_mul_of_nonneg_right this hp.le, hr, ht.1]
    · have : (1:ℝ) ≤ slabNo P t := by exact_mod_cast Int.add_one_le_of_lt h
      rarith [mul_le_mul_of_nonneg_right this hp.le, hl, ht.2]
  · rintro ⟨hl, hr⟩
    exact he ((slabNo_eq_iff hp).mpr (by
      rw [Int.cast_zero, zero_mul, zero_add]
      exact ⟨hd.le.trans hl, hr.trans_lt (sub_lt_self _ hd)⟩))

/-- Periodize in space and time, agreeing near the tile. -/
theorem exists_tile (hp : 0 < P) (hf : ContDiff ℝ k f) (hc : HasCompactSupport f)
    (hx : ∀ z ∈ tsupport f, ‖sp z‖ < 1/2) (ht : ∀ z ∈ tsupport f, z 0 ∈ Ioo 0 P) :
    ∃ g : Ground E, Profile k g ∧ Function.Periodic g P ∧
      ∀ z, z 0 ∈ Icc 0 P → sp z ∈ cube → g.uncurry =ᶠ[𝓝 z] f := by
  obtain ⟨δ, hd, hδ⟩ := time_gap hc ht
  rw [zero_add] at hδ
  obtain ⟨w, hw, he⟩ := exists_tile_space hf hc hx
  have hz (t) (ht : t ∉ Icc δ (P-δ)) : w t = 0 := by
    apply hw.quiet
    rintro z ⟨hz, hx⟩ rfl
    apply ht
    apply hδ
    exact not_not.mp fun hn => notMem_tsupport_iff_eventuallyEq.mpr
      ((he z hx).trans (notMem_tsupport_iff_eventuallyEq.mp hn)) hz
  let g : Ground E := fun t => w (clockPart P t)
  have hper : Function.Periodic g P := by
    intro t
    have e : slabNo P (t+P) = slabNo P t + 1 := by simpa using slabNo_add hp t 1
    exact congrArg w (by rw [clockPart, clockPart, e, Int.cast_add, Int.cast_one,
      add_mul, one_mul, add_sub_add_right_eq_sub])
  have he' (z : V 4) (ht : z 0 ∈ Icc 0 P) : g.uncurry =ᶠ[𝓝 z] w.uncurry := by
    have : Ioo (-δ) (P+δ) ∈ 𝓝 (z 0) :=
      Ioo_mem_nhds ((neg_lt_zero.mpr hd).trans_le ht.1)
        (ht.2.trans_lt (lt_add_of_pos_right _ hd))
    filter_upwards [(continuous_apply 0).continuousAt this] with y hy
    exact congrFun (clockPart_eq hp hd hz hy) _
  refine ⟨g, ⟨?_, fun _ => hw.per _⟩, hper, fun z ht hx => (he' z ht).trans (he z hx)⟩
  refine contDiff_iff_contDiffAt.mpr fun z => ?_
  let shift (y : V 4) := tx (y 0 - slabNo P (z 0) * P) (sp y)
  have hshift : ContDiff ℝ k shift :=
    ((contDiff_apply ..).sub contDiff_const).tx contDiff_id.sp
  have e : g.uncurry = g.uncurry ∘ shift := by
    funext y
    exact ((uncurry_tx g _ _).trans (congrFun (hper.sub_int_mul_eq _) _)).symm
  have ht : shift z 0 ∈ Icc 0 P := clockPart_mem hp _
  rw [e]
  exact (hw.cd.contDiffAt.congr_of_eventuallyEq (he' _ ht)).comp _ hshift.contDiffAt

private theorem stamp {a b : ℝ} (hp : 0 < P) {F : Type*} [Zero F] {g : Ground F}
    (htper : ∀ t, Micro.TPer (g t)) (hg : Function.Periodic g P)
    (hs : ∀ z ∈ footprint g, z 0 ∈ Icc 0 P → z 0 ∈ Ioo a b) :
    ∃ δ > 0, ∀ t x, g t x ≠ 0 → t - slabNo P t * P ∈ Icc (a+δ) (b-δ) := by
  have hind := isCompact_Icc (a := 0) (b := P)
  have hk := ((hind.prod isCompact_cube).image (continuous_fst.tx continuous_snd)).inter_right
    (isClosed_tsupport g.uncurry)
  obtain ⟨δ, hd, hδ⟩ := time_gap (a := a) (b := b) hk (by
    rintro _ ⟨⟨⟨t, x⟩, ⟨ht, hx⟩, rfl⟩, hz⟩
    exact hs _ ⟨hz, by simpa using hx⟩ ht)
  refine ⟨δ, hd, fun t x hx => ?_⟩
  have hx' : g (clockPart P t) x ≠ 0 := by rw [clockPart, hg.sub_int_mul_eq]; exact hx
  obtain ⟨n, hn, hx⟩ := footprint_touch htper hx'
  rw [mem_preimage, sp_tx] at hx
  exact hδ _ ⟨⟨(_, _), ⟨clockPart_mem hp _, hx⟩, rfl⟩, hn⟩

theorem tile_early (hp : 0 < P) {F : Type*} [Zero F] {g : Ground F}
    (htper : ∀ t, Micro.TPer (g t)) (hg : Function.Periodic g P)
    (hs : ∀ z ∈ footprint g, z 0 ∈ Icc 0 P → z 0 ∈ Ioo 0 (P/2)) :
    ∃ pad > 0, Early P pad g := by
  obtain ⟨δ, hd, hδ⟩ := stamp hp htper hg hs
  rw [zero_add] at hδ
  exact ⟨δ, hd, hδ⟩

theorem tile_late (hp : 0 < P) {F : Type*} [Zero F] {g : Ground F}
    (htper : ∀ t, Micro.TPer (g t)) (hg : Function.Periodic g P)
    (hs : ∀ z ∈ footprint g, z 0 ∈ Icc 0 P → z 0 ∈ Ioo (P/2) P) :
    ∃ pad > 0, Late P pad g :=
  stamp hp htper hg hs

namespace Feedback

/-! ## Local approximation on a tile -/

/-- The central spacetime tile. -/
def tile (P : ℝ) : Set (V 4) :=
  {z | z 0 ∈ Icc 0 P ∧ sp z ∈ cube}

/-- Mixed norm on one spatial slice of a tile. -/
def loud (w : Ground E) (t : ℝ) : ℝ :=
  Real.sqrt (∫ x in cube, ‖w t x‖ ^ 2)

/-- L¹/L² size on a tile. -/
def volumeLevel (P : ℝ) (w : Ground E) : ℝ :=
  ∫ t in Icc 0 P, loud w t

/-- A local test class. -/
structure Tests (P : ℝ) (U : Set (V 4)) (T : Set (Ground E)) : Prop where
  isOpen : IsOpen U
  cont (g) : g ∈ T → Continuous g.uncurry
  approx (f : V 4 → E) : Continuous f → HasCompactSupport f → tsupport f ⊆ U →
    ∀ ε > 0, ∃ g ∈ T, ∀ z ∈ tile P, ‖g.uncurry z - f z‖ ≤ ε

/-- Smooth spatially periodic tests. -/
def probes (U : Set (V 4)) : Set (Ground E) :=
  {g | Profile 100 g ∧ footprint g ⊆ U}

variable {U W : Set (V 4)} {T T' : Set (Ground E)}

omit [NormedSpace ℝ E] in
theorem Tests.empty : Tests P ∅ ({0} : Set (Ground E)) where
  isOpen := isOpen_empty
  cont := by rintro _ rfl; exact continuous_const
  approx f _ _ hf ε hε := by
    rw [tsupport_eq_empty_iff.mp (subset_empty_iff.mp hf)]
    exact ⟨0, rfl, fun _ _ => show ‖(0 : E) - 0‖ ≤ ε by simpa using hε.le⟩

theorem Tests.probes (ho : IsOpen U) (hx : ∀ z ∈ U, ‖sp z‖ < 1/2) :
    Tests P U (probes (E := E) U) where
  isOpen := ho
  cont _ hg := hg.1.cd.continuous
  approx f hf hc hs ε hε := by
    obtain ⟨g, hg, hd, h⟩ := hf.exists_contDiff_approx 100 continuous_const (fun _ => hε)
    have hs' : tsupport g ⊆ tsupport f := closure_mono h
    obtain ⟨w, hw, he⟩ := exists_tile_space hg
      (hc.of_isClosed_subset (isClosed_tsupport _) hs')
      (fun z hz => hx z (hs (hs' hz)))
    refine ⟨w, ⟨hw, fun z hz => hs (hs' ?_)⟩, fun z hz => ?_⟩
    · exact not_not.mp fun hn => notMem_tsupport_iff_eventuallyEq.mpr
        ((he z hz.2).trans (notMem_tsupport_iff_eventuallyEq.mp hn)) hz.1
    · rw [(he z hz.2).self_of_nhds, ← dist_eq_norm]
      exact (hd z).le

private theorem Tests.indicator (h : Tests P U T) (hf : Continuous f) :
    ∃ g : ℕ → Ground E, (∀ n, g n ∈ T) ∧
      (∀ n z, z ∈ tile P → ‖(g n).uncurry z‖ ≤ 1 + ‖f z‖) ∧
      ∀ z ∈ tile P, Tendsto (fun n => (g n).uncurry z) atTop (𝓝 (U.indicator f z)) := by
  obtain ⟨ε, -, hε, hlim⟩ := exists_seq_strictAnti_tendsto' (zero_lt_one (α := ℝ))
  have := h.isOpen.locallyCompactSpace
  choose c he hc hs hb using fun n =>
    exists_continuousMap_one_of_isCompact_subset_isOpen
      ((isCompact_compactCovering U n).image continuous_subtype_val)
      h.isOpen (by rintro _ ⟨x, -, rfl⟩; exact x.property)
  choose g hg ha using fun n =>
    h.approx (fun z => c n z • f z) ((c n).continuous.smul hf)
      (HasCompactSupport.smul_right (f := c n) (f' := f) (hc n))
      ((tsupport_smul_subset_left (c n) f).trans (hs n)) _ (hε n).1
  refine ⟨g, hg, fun n z hz => ?_, fun z hz => ?_⟩
  · refine (norm_le_norm_sub_add _ (c n z • f z)).trans
      (add_le_add ((ha n z hz).trans (hε n).2.le) ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hb n z).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (hb n z).2
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ hlim
    have hevt : ∀ᶠ n in atTop, U.indicator f z = c n z • f z := by
      by_cases hz : z ∈ U
      · obtain ⟨m, hm⟩ := exists_mem_compactCovering (⟨z, hz⟩ : U)
        filter_upwards [eventually_ge_atTop m] with n hn
        have : c n z = 1 := he n ⟨_, compactCovering_subset _ hn hm, rfl⟩
        rw [indicator_of_mem hz, this, one_smul]
      · exact .of_forall fun n => by
          have : c n z = 0 := image_eq_zero_of_notMem_tsupport fun hv => hz (hs n hv)
          rw [indicator_of_notMem hz, this, zero_smul]
    exact hevt.mono fun n hn => hn ▸ ha n z hz

/-! ## Dominated convergence -/

private theorem vanish_integral {X : Type*} [MeasurableSpace X] [TopologicalSpace X]
    [OpensMeasurableSpace X] [T2Space X]
    (μ : Measure X) [IsLocallyFiniteMeasure μ]
    {K : Set X} (hk : IsCompact K) {u : ℕ → X → ℝ}
    (hu : ∀ n, Continuous (u n))
    {c : X → ℝ} (hc : Continuous c)
    (hb : ∀ n x, x ∈ K → ‖u n x‖ ≤ c x)
    (ht : ∀ᵐ x ∂(μ.restrict K), Tendsto (fun n => u n x) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x in K, u n x ∂μ) atTop (𝓝 0) := by
  simpa only [integral_zero] using tendsto_integral_of_dominated_convergence
    (f := fun _ => 0) c
    (fun n => (hu n).aestronglyMeasurable)
    (hc.continuousOn.integrableOn_compact hk)
    (fun n => (ae_restrict_mem hk.measurableSet).mono (hb n)) ht

section
omit [NormedSpace ℝ E]

theorem continuous_loud {w : Ground E} (hw : Continuous w.uncurry) :
    Continuous (loud w) := by
  apply Continuous.sqrt
  refine continuous_parametric_integral_of_continuous ?_ isCompact_cube
  suffices Continuous (Function.uncurry w) from this.norm.pow 2
  change Continuous (fun x : ℝ × V 3 => w x.1 x.2)
  simpa [Function.comp_def, Ground.uncurry] using
    hw.comp (continuous_fst.tx continuous_snd)

theorem continuous_slice {w : Ground E} (hw : Continuous w.uncurry) (t : ℝ) :
    Continuous (w t) := by
  simpa only [Function.comp_def, Ground.uncurry_tx] using
    hw.comp ((continuous_const (y := t)).tx continuous_id')

private theorem loud_dominated
    {w : ℕ → Ground E} (hw : ∀ n, Continuous (w n).uncurry)
    {c : Ground ℝ} (hc : Continuous c.uncurry)
    (hb : ∀ n t, t ∈ Icc 0 P → ∀ x ∈ cube, ‖w n t x‖ ≤ c t x)
    (ht : ∀ᵐ t ∂(volume.restrict (Icc 0 P)), ∀ᵐ x ∂(volume.restrict cube),
      Tendsto (fun n => w n t x) atTop (𝓝 0)) :
    Tendsto (fun n => volumeLevel P (w n)) atTop (𝓝 0) := by
  have h1 t := (continuous_slice hc t).norm.pow 2
  have h2 t n := (continuous_slice (hw n) t).norm.pow 2
  have h3 (t) (ht : t ∈ Icc 0 P) n x (hx : x ∈ cube) :
      ‖w n t x‖ ^ 2 ≤ ‖c t x‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) ((hb n t ht x hx).trans (le_abs_self _)) _
  refine vanish_integral volume isCompact_Icc (fun n => continuous_loud (hw n))
    (continuous_loud hc) (fun n t ht => ?_) ?_
  · rw [loud, loud, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt (setIntegral_mono_on
      ((h2 t n).continuousOn.integrableOn_compact isCompact_cube)
      ((h1 t).continuousOn.integrableOn_compact isCompact_cube)
      isCompact_cube.measurableSet (h3 t ht n))
  · filter_upwards [ht, ae_restrict_mem measurableSet_Icc] with t ht ht'
    rw [← Real.sqrt_zero]
    exact (vanish_integral volume isCompact_cube (h2 t) (h1 t)
      (fun n x hx => by simpa using h3 t ht' n x hx)
      (ht.mono fun x hx => by simpa using hx.norm.pow 2)).sqrt

end

theorem tx_volume :
    MeasurePreserving (fun p : ℝ × V 3 => tx p.1 p.2) (volume.prod volume) volume := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (3+1) => ℝ) 0
  have he : (fun p : ℝ × V 3 => tx p.1 p.2) = e.symm := by
    funext p
    apply e.injective
    rw [e.apply_symm_apply]
    refine Prod.ext (tx_zero p.1 p.2) (funext fun i => ?_)
    change tx p.1 p.2 ((0 : Fin 4).succAbove i) = p.2 i
    simp
  rw [he]
  exact (volume_preserving_piFinSuccAbove _ 0).symm _

private theorem holes {Z : Set (V 4)} (hZ : volume Z = 0) :
    ∀ᵐ t ∂(volume.restrict (Icc 0 P)), ∀ᵐ x ∂(volume.restrict cube),
      tx t x ∉ Z ∧ ‖sp (tx t x)‖ < 1/2 ∧ tx t x ∈ tile P := by
  have ha : ∀ᵐ t, ∀ᵐ x, tx t x ∉ Z :=
    Measure.ae_ae_of_ae_prod (tx_volume.quasiMeasurePreserving.ae
      (show ∀ᵐ z, z ∉ Z by simpa only [ae_iff, not_not, ofPred_mem_eq] using hZ))
  have hs : ∀ᵐ x : V 3, dist x 0 ≠ 1/2 := by
    simp only [ae_iff, not_ne_iff]
    exact volume.addHaar_sphere 0 _
  filter_upwards [ae_restrict_of_ae ha, ae_restrict_mem measurableSet_Icc] with t ha ht
  filter_upwards [ae_restrict_of_ae ha, ae_restrict_of_ae hs,
    ae_restrict_mem isCompact_cube.measurableSet] with x ha hs hx
  have hlt : dist x 0 < 1/2 := lt_of_le_of_ne hx hs
  simpa [tile] using And.intro ha (And.intro hlt (And.intro ht hx))

/-- Two local test classes suffice for mixed-norm approximation, provided their
disjoint regions cover the force (up to a null set Z and the cube edge). -/
theorem infill (h : Tests P U T) (h' : Tests P W T')
    (hd : Disjoint U W)
    {Z : Set (V 4)} (hZ : volume Z = 0)
    {w : Ground E} (hw : Continuous w.uncurry)
    (cover : ∀ z, z ∉ Z → ‖sp z‖ < 1/2 → z 0 ∈ Icc 0 P →
      w.uncurry z ≠ 0 → z ∈ U ∪ W) :
    ∃ g g' : ℕ → Ground E, (∀ n, g n ∈ T) ∧ (∀ n, g' n ∈ T') ∧
      Tendsto (fun n => volumeLevel P (w - (g n + g' n))) atTop (𝓝 0) := by
  obtain ⟨g, hg, hb, ht⟩ := h.indicator hw
  obtain ⟨g', hg', hb', ht'⟩ := h'.indicator hw
  let c : Ground ℝ := fun t x => ‖w t x‖ + ((1 + ‖w t x‖) + (1 + ‖w t x‖))
  have hc : Continuous c.uncurry :=
    hw.norm.add ((continuous_const.add hw.norm).add (continuous_const.add hw.norm))
  refine ⟨g, g', hg, hg', loud_dominated
    (fun n => hw.sub ((h.cont _ (hg n)).add (h'.cont _ (hg' n)))) hc ?_ ?_⟩
  · intro n t ht x hx
    have hz : tx t x ∈ tile P := by simpa [tile] using And.intro ht hx
    rw [← uncurry_tx (w - (g n + g' n)), ← uncurry_tx c]
    exact (norm_sub_le ..).trans (add_le_add le_rfl ((norm_add_le ..).trans
      (add_le_add (hb n _ hz) (hb' n _ hz))))
  · filter_upwards [holes (P := P) hZ] with t htZ
    filter_upwards [htZ] with x hx
    obtain ⟨hn, hs, hx⟩ := hx
    have he : (U ∪ W).indicator w.uncurry (tx t x) = w.uncurry (tx t x) := by
      by_cases ha : tx t x ∈ U ∪ W
      · exact indicator_of_mem ha _
      rw [indicator_of_notMem ha]
      exact (not_not.mp (mt (cover _ hn hs hx.1) ha)).symm
    simp only [indicator_union_of_disjoint hd] at he
    have hp := (ht _ hx).add (ht' _ hx)
    rw [he] at hp
    simpa only [uncurry_tx, sub_self, Pi.add_apply, Pi.sub_apply] using hp.const_sub (w.uncurry (tx t x))

end Feedback

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha
