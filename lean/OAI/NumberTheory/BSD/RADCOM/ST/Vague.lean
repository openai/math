module
public import OAI.NumberTheory.BSD.RADCOM.ST.Rotation
public import Mathlib.MeasureTheory.Measure.Support
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real

/-!
# Vague convergence

Compactness on ultrafilters and Portmanteau for locally finite measures.
We restrict to proper metric spaces for convenience.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Function Filter Topology Set
open scoped ENNReal

namespace OAI.NumberTheory.BSD.RADCOM

namespace VagueTendsto

open CompactlySupported

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]
    {ι : Type*} {μ : ι → Measure X} {l : Filter ι} {ν : Measure X}

lemma mono {l' : Filter ι} (h : VagueTendsto μ l ν) (hl : l' ≤ l) :
    VagueTendsto μ l' ν :=
  fun f hc hs ↦ (h f hc hs).mono_left hl

lemma comp {α : Type*} {u : α → ι} {l' : Filter α} (h : VagueTendsto μ l ν)
    (hu : Tendsto u l' l) :
    VagueTendsto (fun i ↦ μ (u i)) l' ν :=
  fun f hc hs ↦ (h f hc hs).comp hu

lemma of_ultrafilter
    (h : ∀ U : Ultrafilter ι, U.toFilter ≤ l → VagueTendsto μ U ν) :
    VagueTendsto μ l ν :=
  fun f hc hs ↦ (tendsto_iff_ultrafilter _ _ _).mpr fun U hU ↦ h U hU f hc hs

variable [ProperSpace X] [BorelSpace X]

lemma unique {ν' : Measure X} [l.NeBot] [IsFiniteMeasureOnCompacts ν]
    [IsFiniteMeasureOnCompacts ν'] (h : VagueTendsto μ l ν) (h' : VagueTendsto μ l ν') :
    ν = ν' :=
  Measure.ext_of_integral_eq_on_compactlySupported fun f ↦
    tendsto_nhds_unique (h f f.continuous f.hasCompactSupport)
      (h' f f.continuous f.hasCompactSupport)

omit [ProperSpace X] [BorelSpace X] in
private lemma bounded_limit [∀ i, IsFiniteMeasureOnCompacts (μ i)] (U : Ultrafilter ι)
    (hb : ∀ K, IsCompact K → ∃ C, ∀ᶠ i in U.toFilter, (μ i).real K ≤ C)
    (f : C_c(X, ℝ)) :
    ∃ r : ℝ, Tendsto (fun i ↦ ∫ x, f x ∂μ i) U (𝓝 r) := by
  have hf : IsCompact (tsupport f) := f.hasCompactSupport
  obtain ⟨C,hC⟩ := hb _ hf
  obtain ⟨D,hD⟩ := hf.bddAbove_image f.continuous.norm.continuousOn
  suffices hp : (U.map (fun i ↦ ∫ x, f x ∂μ i)).toFilter ≤ 𝓟 (Metric.closedBall 0 (|D| * C)) by
    obtain ⟨r, _, hr⟩ := isCompact_iff_ultrafilter_le_nhds.mp (isCompact_closedBall _ _) _ hp
    exact ⟨r, hr⟩
  · refine le_principal_iff.mpr (hC.mono ?_)
    intro i hi
    rw [Metric.mem_closedBall, dist_zero_right]
    beta_reduce
    rw [
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := tsupport f)
        (fun _ h ↦ image_eq_zero_of_notMem_tsupport h)]
    exact (norm_setIntegral_le_of_norm_le_const hf.measure_lt_top
      (fun x hx ↦ (hD ⟨x,hx,rfl⟩).trans (le_abs_self D))).trans
      (mul_le_mul_of_nonneg_left hi (abs_nonneg _))

lemma exists_limit [∀ i, IsFiniteMeasureOnCompacts (μ i)] (U : Ultrafilter ι)
    (hb : ∀ K, IsCompact K → ∃ C, ∀ᶠ i in U.toFilter, (μ i).real K ≤ C) :
    ∃ ν, IsFiniteMeasureOnCompacts ν ∧ VagueTendsto μ U ν := by
  choose I hI using bounded_limit U hb
  let Λ : C_c(X, ℝ) →ₚ[ℝ] ℝ :=
    { toFun := I
      map_add' := fun f g ↦ tendsto_nhds_unique (hI _) <|
        ((hI f).add (hI g)).congr fun i ↦ (integral_add f.integrable g.integrable).symm
      map_smul' := fun c f ↦ tendsto_nhds_unique (hI _) <|
        ((hI f).const_smul c).congr fun _ ↦ (integral_smul _ _).symm
      monotone' := fun f g hfg ↦ le_of_tendsto_of_tendsto'
        (hI f) (hI g) (fun _ ↦ integral_mono f.integrable g.integrable hfg) }
  refine ⟨RealRMK.rieszMeasure Λ, inferInstance, fun f hc hs ↦ ?_⟩
  let g : C_c(X, ℝ) := ⟨⟨f, hc⟩, hs⟩
  change Tendsto _ _ (𝓝 (∫ x, g x ∂_))
  rw [RealRMK.integral_rieszMeasure]
  exact hI g

lemma open_lower [IsFiniteMeasureOnCompacts ν] (h : VagueTendsto μ l ν)
    {O : Set X} (hO : IsOpen O) {c : ℝ≥0∞} (hc : c < ν O) :
    ∀ᶠ i in l, c < μ i O := by
  obtain ⟨K,hKO,hK,hcK⟩ := hO.exists_lt_isCompact hc
  obtain ⟨f,h1,h0,hs,hb⟩ := exists_continuous_one_zero_of_isCompact
    hK hO.isClosed_compl (disjoint_compl_right.mono_left hKO)
  have hf := ((ENNReal.continuous_ofReal.tendsto _).comp (h f f.continuous hs)).eventually
    (lt_mem_nhds (hcK.trans_le ((f.continuous.integrable_of_hasCompactSupport hs).measure_le_integral
      (Eventually.of_forall fun x ↦ (hb x).1) (fun _ hx ↦ (h1 hx).ge))))
  exact hf.mono fun _ hi ↦ hi.trans_le
    (integral_le_measure (fun x _ ↦ (hb x).2) (fun _ hx ↦ (h0 hx).le))

lemma compact_upper [∀ i, IsFiniteMeasureOnCompacts (μ i)] [IsFiniteMeasureOnCompacts ν]
    (h : VagueTendsto μ l ν) {K : Set X} (hK : IsCompact K) {c : ℝ≥0∞} (hc : ν K < c) :
    ∀ᶠ i in l, μ i K < c := by
  obtain ⟨O,hKO,hO,hcO⟩ := K.exists_isOpen_lt_of_lt _ hc
  obtain ⟨f,h1,h0,hs,hb⟩ := exists_continuous_one_zero_of_isCompact
    hK hO.isClosed_compl (disjoint_compl_right.mono_left hKO)
  have hf := ((ENNReal.continuous_ofReal.tendsto _).comp (h f f.continuous hs)).eventually
    (gt_mem_nhds ((integral_le_measure (fun x _ ↦ (hb x).2) (fun _ hx ↦ (h0 hx).le)).trans_lt hcO))
  exact hf.mono fun _ hi ↦ lt_of_le_of_lt
    ((f.continuous.integrable_of_hasCompactSupport hs).measure_le_integral
      (Eventually.of_forall fun x ↦ (hb x).1) (fun _ hx ↦ (h1 hx).ge)) hi

lemma measure [∀ i, IsFiniteMeasureOnCompacts (μ i)] [IsFiniteMeasureOnCompacts ν]
    (h : VagueTendsto μ l ν) {s : Set X} (hb : Bornology.IsBounded s)
    (h0 : ν (frontier s) = 0) :
    Tendsto (fun i ↦ μ i s) l (𝓝 (ν s)) := by
  have hci : ν (closure s) ≤ ν (interior s) := by
    rw [← union_sdiff_cancel (interior_subset.trans subset_closure)]
    exact (measure_union_le (μ := ν) (interior s) (frontier s)).trans_eq (by rw [h0, add_zero])
  refine tendsto_order.2 ⟨fun c hc ↦ ?_, fun c hc ↦ ?_⟩
  · exact (h.open_lower isOpen_interior (hc.trans_le
      ((measure_mono subset_closure).trans hci))).mono
      (fun _ hi ↦ hi.trans_le (measure_mono interior_subset))
  · exact (h.compact_upper hb.isCompact_closure
      ((hci.trans (measure_mono interior_subset)).trans_lt hc)).mono
      (fun _ hi ↦ lt_of_le_of_lt (measure_mono subset_closure) hi)

lemma real [∀ i, IsFiniteMeasureOnCompacts (μ i)] [IsFiniteMeasureOnCompacts ν]
    (h : VagueTendsto μ l ν) {s : Set X} (hb : Bornology.IsBounded s)
    (h0 : ν (frontier s) = 0) :
    Tendsto (fun i ↦ (μ i).real s) l (𝓝 (ν.real s)) :=
  (ENNReal.tendsto_toReal hb.measure_lt_top.ne).comp (h.measure hb h0)

omit [ProperSpace X] in
lemma withDensity (h : VagueTendsto μ l ν) {f : X → ℝ} (hc : Continuous f) (hn : ∀ x, 0 ≤ f x) :
    VagueTendsto (fun i ↦ (μ i).withDensity (fun x ↦ ENNReal.ofReal (f x))) l
      (ν.withDensity (fun x ↦ ENNReal.ofReal (f x))) := by
  intro g hg hs
  simp_rw [integral_withDensity_eq_integral_toReal_smul hc.measurable.ennreal_ofReal
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top), ENNReal.toReal_ofReal (hn _)]
  exact h _ (hc.mul hg) hs.mul_left

omit [ProperSpace X] in
lemma finite_withDensity [IsFiniteMeasureOnCompacts ν] {f : X → ℝ}
    (hc : Continuous f) (hn : ∀ x, 0 ≤ f x) :
    IsFiniteMeasureOnCompacts (ν.withDensity (fun x ↦ ENNReal.ofReal (f x))) where
  lt_top_of_isCompact K hK := by
    rw [withDensity_apply _ hK.measurableSet, ← ofReal_integral_eq_lintegral_ofReal
      (hc.continuousOn.integrableOn_compact hK) (Eventually.of_forall hn)]
    exact ENNReal.ofReal_lt_top

lemma setIntegral [∀ i, IsFiniteMeasureOnCompacts (μ i)] [IsFiniteMeasureOnCompacts ν]
    (h : VagueTendsto μ l ν) {s : Set X} (hm : MeasurableSet s)
    (hb : Bornology.IsBounded s) (h0 : ν (frontier s) = 0) {f : X → ℝ} (hc : Continuous f) :
    Tendsto (fun i ↦ ∫ x in s, f x ∂μ i) l (𝓝 (∫ x in s, f x ∂ν)) := by
  have pos (g : X → ℝ) (hg : Continuous g) (hn : ∀ x, 0 ≤ g x) :
      Tendsto (fun i ↦ ∫ x in s, g x ∂μ i) l (𝓝 (∫ x in s, g x ∂ν)) := by
    have := finite_withDensity (ν := ν) hg hn
    have fin (i : ι) := finite_withDensity (ν := μ i) hg hn
    simpa only [Measure.real, withDensity_apply _ hm,
      ← integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hn) hg.aestronglyMeasurable]
      using (h.withDensity hg hn).real hb (withDensity_absolutelyContinuous ν _ h0)
  have cp : Continuous (fun x ↦ max (f x) 0) := hc.max continuous_const
  have cn : Continuous (fun x ↦ max (-f x) 0) := hc.neg.max continuous_const
  have sub (m : Measure X) [IsFiniteMeasureOnCompacts m] :
      (∫ x in s, max (f x) 0 ∂m) - (∫ x in s, max (-f x) 0 ∂m) = ∫ x in s, f x ∂m := by
    have ip := cp.continuousOn.integrableOn_compact (μ := m) hb.isCompact_closure
    have in_ := cn.continuousOn.integrableOn_compact (μ := m) hb.isCompact_closure
    rw [← integral_sub (ip.mono_set subset_closure) (in_.mono_set subset_closure)]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ posPart_sub_negPart _)
  simpa only [sub] using (pos _ cp fun _ ↦ le_max_right ..).sub
    (pos _ cn fun _ ↦ le_max_right ..)

lemma restrict [∀ i, IsFiniteMeasureOnCompacts (μ i)] [IsFiniteMeasureOnCompacts ν]
    (h : VagueTendsto μ l ν) {s : Set X} (hm : MeasurableSet s)
    (hb : Bornology.IsBounded s) (h0 : ν (frontier s) = 0) :
    VagueTendsto (fun i ↦ (μ i).restrict s) l (ν.restrict s) :=
  fun _ hc _ ↦ h.setIntegral hm hb h0 hc

lemma ae_closed [IsFiniteMeasureOnCompacts ν] [l.NeBot] (h : VagueTendsto μ l ν)
    {s : Set X} (hs : IsClosed s) (hμ : ∀ᶠ i in l, s ∈ ae (μ i)) :
    s ∈ ae ν := by
  by_contra hn
  obtain ⟨i, hi, hi'⟩ := (hμ.and (h.open_lower hs.isOpen_compl (pos_iff_ne_zero.mpr hn))).exists
  exact hi'.ne' hi

lemma near_support [IsFiniteMeasureOnCompacts ν] (h : VagueTendsto μ l ν)
    {x : X} (hx : x ∈ ν.support) {s : Set X} (hs : s ∈ 𝓝 x) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in l, ENNReal.ofReal c ≤ μ i s := by
  have hpos := (Measure.mem_support_iff_forall _).mp hx _ (interior_mem_nhds.mpr hs)
  obtain ⟨b,hb0,hb⟩ := exists_between hpos
  have hbt := hb.trans_le le_top
  refine ⟨b.toReal, ENNReal.toReal_pos hb0.ne' hbt.ne, ?_⟩
  rw [ENNReal.ofReal_toReal hbt.ne]
  exact (h.open_lower isOpen_interior hb).mono fun _ hi ↦ hi.le.trans (measure_mono interior_subset)

variable {Y : Type*} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] {f : X → Y}

omit [ProperSpace X] in
lemma map (h : VagueTendsto μ l ν) (hf : IsProperMap f) :
    VagueTendsto (fun i ↦ Measure.map f (μ i)) l (Measure.map f ν) := by
  intro g hc hs
  simp_rw [integral_map hf.continuous.measurable.aemeasurable hc.aestronglyMeasurable]
  exact h _ (hc.comp hf.continuous) (.of_support_subset_isCompact
    (hf.isCompact_preimage hs) (fun _ hx ↦ subset_closure hx))

omit [ProperSpace X] in
lemma finite_map [IsFiniteMeasureOnCompacts ν] (hf : IsProperMap f) :
    IsFiniteMeasureOnCompacts (Measure.map f ν) where
  lt_top_of_isCompact K hK := by
    rw [Measure.map_apply hf.continuous.measurable hK.measurableSet]
    exact (hf.isCompact_preimage hK).measure_lt_top

lemma of_Ioc {μ : ι → Measure ℝ} {ν : Measure ℝ}
    [∀ i, IsFiniteMeasureOnCompacts (μ i)] [IsFiniteMeasureOnCompacts ν]
    [NullSingletonClass ν]
    (h : ∀ ⦃a b : ℝ⦄, a < b →
      Tendsto (fun i ↦ (μ i).real (Ioc a b)) l (𝓝 (ν.real (Ioc a b)))) :
    VagueTendsto μ l ν := by
  refine of_ultrafilter fun U hU ↦ ?_
  obtain ⟨m,fm,hm⟩ : ∃ m, IsFiniteMeasureOnCompacts m ∧ VagueTendsto μ U m := by
    refine exists_limit U fun K hK ↦ ?_
    obtain ⟨x,hx⟩ := hK.bddBelow
    obtain ⟨y,hy⟩ := hK.bddAbove
    obtain ⟨a,ha⟩ := exists_lt x
    let b := max y x
    have hab : a < b := ha.trans_le (le_max_right _ _)
    obtain ⟨c,hc⟩ := exists_gt (ν.real (Ioc a b))
    refine ⟨c, ?_⟩
    filter_upwards [((h hab).mono_left hU).eventually (gt_mem_nhds hc)] with i hi
    exact (measureReal_mono
      (show K ⊆ Ioc a b from fun _ hz ↦ ⟨ha.trans_le (hx hz), (hy hz).trans (le_max_left _ _)⟩)
      measure_Ioc_lt_top.ne).trans hi.le
  have ht {a b : ℝ} (hab : a < b) :
      Tendsto (fun i ↦ μ i (Ioc a b)) U.toFilter (𝓝 (ν (Ioc a b))) := by
    simpa only [Function.comp_def, Measure.real, ENNReal.ofReal_toReal measure_Ioc_lt_top.ne]
      using (ENNReal.continuous_ofReal.tendsto _).comp ((h hab).mono_left hU)
  have : NullSingletonClass m := by
    constructor
    intro x
    by_contra hx
    obtain ⟨c,hc,hcm⟩ := exists_between (pos_iff_ne_zero.mpr hx)
    obtain ⟨s,hxs,ho,hs⟩ := ({x} : Set ℝ).exists_isOpen_lt_of_lt (μ := ν) c (by simpa)
    obtain ⟨a,b,hx',hab⟩ := mem_nhds_iff_exists_Ioo_subset.mp
      (ho.mem_nhds (singleton_subset_iff.mp hxs))
    obtain ⟨y,hxy,hyb⟩ := exists_between hx'.2
    have hm' : c < m (Ioo a y) :=
      hcm.trans_le (measure_mono (singleton_subset_iff.mpr ⟨hx'.1,hxy⟩))
    have hn : ν (Ioc a y) < c :=
      lt_of_le_of_lt (measure_mono (fun _ hz ↦ hab ⟨hz.1,lt_of_le_of_lt hz.2 hyb⟩)) hs
    obtain ⟨i, hi, hi'⟩ := ((hm.open_lower isOpen_Ioo hm').and
      ((ht (hx'.1.trans hxy)).eventually (gt_mem_nhds hn))).exists
    exact hi.not_ge ((measure_mono Ioo_subset_Ioc_self).trans hi'.le)
  have heq := m.ext_of_Ioc ν fun a b hab ↦ tendsto_nhds_unique
    (hm.measure (Metric.isBounded_Ioc _ _)
      (by rw [frontier_Ioc hab]; exact ((finite_singleton b).insert a).measure_zero _))
    (ht hab)
  exact heq ▸ hm

end VagueTendsto
end OAI.NumberTheory.BSD.RADCOM
