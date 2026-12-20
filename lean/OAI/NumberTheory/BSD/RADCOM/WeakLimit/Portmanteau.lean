module
public import OAI.NumberTheory.BSD.RADCOM.WeakLimit.Defs
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.MeasureTheory.Measure.Prokhorov

/-!
# Weak finite-measure limits

On metrizable spaces, `WeakLimit` is equivalent to weak convergence of bundled
finite measures. Also compactness, a.e. continuous mapping, and some measure API.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM

open Filter MeasureTheory Set
open scoped Topology ENNReal NNReal

variable {α : Type*} [TopologicalSpace α] [MeasurableSpace α]
variable {ι : Type*}

open TopologicalSpace BoundedContinuousFunction

variable {β : Type*} [TopologicalSpace β] [MeasurableSpace β]

namespace ContinuitySet
variable {μ : Measure α} {s : Set α}

lemma piSystem (μ : Measure α) : IsPiSystem {s | ContinuitySet μ s} :=
  fun _ hs _ ht _ ↦ inter hs ht

lemma of_ac (h : ContinuitySet μ s) {ν : Measure α} (hac : ν ≪ μ) :
    ContinuitySet ν s :=
  ⟨h.measurableSet, hac h.null⟩

lemma preimage_ae [OpensMeasurableSpace β] {f : α → β} {t : Set β}
    (h : ContinuitySet (μ.map f) t) (hm : Measurable f) (hc : ∀ᵐ x ∂μ, ContinuousAt f x) :
    ContinuitySet μ (f ⁻¹' t) := by
  refine ⟨hm h.measurableSet, ?_⟩
  have he := h.null
  rw [Measure.map_apply hm isClosed_frontier.measurableSet] at he
  refine measure_mono_null_ae ?_ he
  filter_upwards [hc] with x hx
  intro hx'
  change f x ∈ frontier t
  change x ∈ frontier (f ⁻¹' t) at hx'
  rw [frontier, Set.mem_sdiff, mem_closure_iff_frequently,
    mem_interior_iff_mem_nhds] at hx' ⊢
  exact ⟨fun hn ↦ hx'.1 (hx.eventually hn), fun hi ↦ hx'.2 (hx hi)⟩

lemma preimage [OpensMeasurableSpace α] [BorelSpace β] {f : α → β} {t : Set β}
    (h : ContinuitySet (μ.map f) t) (hf : Continuous f) :
    ContinuitySet μ (f ⁻¹' t) :=
  h.preimage_ae hf.measurable (Eventually.of_forall fun _ ↦ hf.continuousAt)

variable [PseudoMetrizableSpace α] [BorelSpace α]

lemma exists_iInter (μ : Measure α) [SFinite μ] (hs : IsClosed s) :
    ∃ t : ℕ → Set α, s = ⋂ n, t n ∧ ∀ n, ContinuitySet μ (t n) := by
  let := pseudoMetrizableSpacePseudoMetric α
  obtain ⟨r, hr, hp⟩ := exists_null_frontiers_thickening μ s
  refine ⟨_, ?_, fun n ↦ ⟨Metric.isOpen_thickening.measurableSet, (hp n).2⟩⟩
  refine hs.closure_eq.symm.trans <| (Metric.closure_eq_iInter_thickening' s (range r)
    (range_subset_iff.mpr fun n ↦ (hp n).1) ?_).trans ?_
  · intro ε he
    obtain ⟨n, hn⟩ := (hr.eventually_lt_const he).exists
    exact ⟨r n, mem_range_self n, (hp n).1, hn.le⟩
  · ext; simp

lemma exists_iUnion (μ : Measure α) [SFinite μ] (hs : IsOpen s) :
    ∃ t : ℕ → Set α, s = ⋃ n, t n ∧ ∀ n, ContinuitySet μ (t n) := by
  obtain ⟨t, ht, hc⟩ := exists_iInter μ hs.isClosed_compl
  exact ⟨fun n ↦ (t n)ᶜ, by rw [← compl_iInter, ← ht, compl_compl], fun n ↦ (hc n).compl⟩

lemma generate (μ : Measure α) [SFinite μ] :
    ‹MeasurableSpace α› = MeasurableSpace.generateFrom {s | ContinuitySet μ s} := by
  refine le_antisymm ?_ (MeasurableSpace.generateFrom_le fun _ h ↦ measurableSet h)
  refine BorelSpace.measurable_eq.le.trans ?_
  rw [borel_eq_generateFrom_isClosed]
  refine MeasurableSpace.generateFrom_le fun s hs ↦ ?_
  obtain ⟨t, rfl, h⟩ := exists_iInter μ hs
  exact MeasurableSet.iInter fun n ↦ MeasurableSpace.measurableSet_generateFrom (h n)

end ContinuitySet

namespace WeakLimit
variable {l : Filter ι} {μ : ι → Measure α} {ν : Measure α}

lemma unique [PseudoMetrizableSpace α] [BorelSpace α] [l.NeBot] {ρ : Measure α}
    (h : WeakLimit l μ ν) (h' : WeakLimit l μ ρ) : ν = ρ := by
  have := h.finite
  have := h'.finite
  refine Measure.ext_of_generateFrom_of_iUnion _ (fun _ ↦ univ)
    (ContinuitySet.generate (ν + ρ)) (ContinuitySet.piSystem _)
    (iUnion_const _) (fun _ ↦ ContinuitySet.univ) (fun _ ↦ measure_ne_top _ _) fun s hs ↦ ?_
  change ContinuitySet _ _ at hs
  exact tendsto_nhds_unique (h.apply hs.left) (h'.apply hs.right)

lemma map_ae [OpensMeasurableSpace β] (h : WeakLimit l μ ν)
    {f : α → β} (hm : Measurable f) (hc : ∀ᵐ x ∂ν, ContinuousAt f x) :
    WeakLimit l (fun i ↦ (μ i).map f) (ν.map f) := by
  have := h.finite
  refine ⟨inferInstance, fun hs ↦ ?_⟩
  simp only [Measure.map_apply hm hs.measurableSet]
  exact h.apply (hs.preimage_ae hm hc)

lemma map [OpensMeasurableSpace α] [BorelSpace β] (h : WeakLimit l μ ν)
    {f : α → β} (hf : Continuous f) :
    WeakLimit l (fun i ↦ (μ i).map f) (ν.map f) :=
  h.map_ae hf.measurable (Eventually.of_forall fun _ ↦ hf.continuousAt)

lemma of_finiteMeasure [PseudoMetrizableSpace α] [BorelSpace α]
    {m : ι → FiniteMeasure α} {n : FiniteMeasure α} (h : Tendsto m l (𝓝 n)) :
    WeakLimit l (fun i ↦ (m i : Measure α)) n := by
  refine ⟨inferInstance, fun {s} hs ↦ (tendsto_iff_ultrafilter ..).mpr fun u hu ↦ ?_⟩
  let p (s : Set α) := (u.map (fun i ↦ (m i : Measure α) s)).lim
  have hp (s) : Tendsto (fun i ↦ (m i : Measure α) s) u (𝓝 (p s)) :=
    Ultrafilter.le_nhds_lim _
  have hmn := h.mono_left hu
  have le (t) (ht : ContinuitySet n t) : p t ≤ (n : Measure α) t := by
    rw [← (hp t).limsup_eq, ← measure_closure_of_null_frontier ht.null]
    exact LE.le.trans
      (limsup_le_limsup (Eventually.of_forall fun _ ↦ measure_mono subset_closure))
      (FiniteMeasure.limsup_measure_closed_le_of_tendsto hmn isClosed_closure)
  have ge : (n : Measure α) s ≤ p s := by
    apply ENNReal.le_of_add_le_add_right (measure_ne_top (n : Measure α) sᶜ)
    rw [measure_add_measure_compl hs.measurableSet]
    refine le_trans ?_ (add_le_add le_rfl (le _ hs.compl))
    apply le_of_eq
    refine tendsto_nhds_unique ?_ ((hp s).add (hp sᶜ))
    simp only [measure_add_measure_compl hs.measurableSet, ← FiniteMeasure.ennreal_mass]
    exact (ENNReal.continuous_coe.comp FiniteMeasure.continuous_mass).continuousAt.tendsto.comp hmn
  rw [le_antisymm ge (le s hs)]
  exact hp s

omit [TopologicalSpace α] in
lemma exists_finiteMeasure (hfin : ∀ᶠ i in l, IsFiniteMeasure (μ i)) :
    ∃ m : ι → FiniteMeasure α, μ =ᶠ[l] fun i ↦ (m i : Measure α) := by
  classical
  exact ⟨fun i ↦ if h : IsFiniteMeasure (μ i) then ⟨μ i,h⟩ else 0,
    hfin.mono fun i hi ↦ by dsimp only; rw [dite_eq_left hi]; rfl⟩

private lemma exists_tendsto_compact [MetrizableSpace α] [BorelSpace α] [CompactSpace α]
    {u : Ultrafilter ι} {m : ι → FiniteMeasure α} {c : ℝ≥0}
    (h : ∀ᶠ i in u, (m i : Measure α) univ ≤ c) :
    ∃ n, Tendsto m u (𝓝 n) := by
  obtain ⟨n, _, hn⟩ := (isCompact_setOfPred_finiteMeasure_le_of_compactSpace α c).ultrafilter_le_nhds
      (u.map m) (le_principal_iff.mpr (h.mono fun i hi ↦
        ENNReal.coe_le_coe.mp (FiniteMeasure.ennreal_mass.trans_le hi)))
  exact ⟨n,hn⟩

lemma exists_compact [MetrizableSpace α] [BorelSpace α] [CompactSpace α]
    {u : Ultrafilter ι} {c : ℝ≥0} (h : ∀ᶠ i in u, μ i univ ≤ c) :
    ∃ ν, WeakLimit u μ ν := by
  obtain ⟨m, he⟩ := exists_finiteMeasure (μ := μ)
    (h.mono fun _ hi ↦ ⟨hi.trans_lt ENNReal.coe_lt_top⟩)
  obtain ⟨n, hn⟩ := exists_tendsto_compact (m := m)
    ((he.and h).mono fun _ hh ↦ hh.1 ▸ hh.2)
  exact ⟨_, (of_finiteMeasure hn).congr he.symm⟩

lemma eventually_le (h : WeakLimit l μ ν) : ∃ c : ℝ≥0, ∀ᶠ i in l, μ i univ ≤ c := by
  have := h.finite
  obtain ⟨c, hc⟩ := exists_between (measure_lt_top ν univ)
  exact ⟨c.toNNReal, by rw [ENNReal.coe_toNNReal hc.2.ne]; exact (h.apply .univ).eventually_le_const hc.1⟩

private lemma compact_tendsto [MetrizableSpace α] [BorelSpace α] [CompactSpace α]
    {m : ι → FiniteMeasure α} {n : FiniteMeasure α}
    (h : WeakLimit l (fun i ↦ (m i : Measure α)) n) : Tendsto m l (𝓝 n) := by
  obtain ⟨c,hc⟩ := h.eventually_le
  rw [tendsto_iff_ultrafilter]
  intro u hu
  obtain ⟨p,hp⟩ := exists_tendsto_compact (u := u) (m := m) (hc.filter_mono hu)
  have : p = n := Subtype.ext <| (of_finiteMeasure hp).unique (h.monotone hu)
  exact this ▸ hp

lemma tendsto [OpensMeasurableSpace α] {m : ι → FiniteMeasure α} {n : FiniteMeasure α}
    (h : WeakLimit l (fun i ↦ (m i : Measure α)) n) : Tendsto m l (𝓝 n) := by
  rw [FiniteMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  let g : α → Icc (-‖f‖) ‖f‖ := fun x ↦ ⟨f x, abs_le.mp (f.norm_coe_le_norm x)⟩
  have hg : Continuous g := f.continuous.subtype_mk _
  let z := mkOfCompact (α := Icc (-‖f‖) ‖f‖) ⟨Subtype.val, continuous_subtype_val⟩
  have eq (p : FiniteMeasure α) :
      ∫ x, f x ∂p = ∫ y, z y ∂(p.map g) := by
    rw [FiniteMeasure.toMeasure_map,
      integral_map hg.measurable.aemeasurable z.continuous.aestronglyMeasurable]
    rfl
  simp_rw [eq]
  have hlim : Tendsto (fun i ↦ (m i).map g) l (𝓝 (n.map g)) :=
    compact_tendsto (by simpa only [FiniteMeasure.toMeasure_map] using h.map hg)
  exact FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hlim z

lemma integral_bcf [OpensMeasurableSpace α] (h : WeakLimit l μ ν) (f : α →ᵇ ℝ) :
    Tendsto (fun i ↦ ∫ x, f x ∂(μ i)) l (𝓝 (∫ x, f x ∂ν)) := by
  obtain ⟨m, he⟩ := exists_finiteMeasure h.eventually_finite
  have hm := (h.congr he).tendsto (n := ⟨ν,h.finite⟩)
  refine (FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hm f).congr' ?_
  exact he.symm.mono fun _ eq ↦ by dsimp only at eq ⊢; rw [eq]

lemma of_integral_bcf [PseudoMetrizableSpace α] [BorelSpace α] [IsFiniteMeasure ν]
    (hfin : ∀ᶠ i in l, IsFiniteMeasure (μ i))
    (hint : ∀ f : α →ᵇ ℝ,
      Tendsto (fun i ↦ ∫ x, f x ∂(μ i)) l (𝓝 (∫ x, f x ∂ν))) :
    WeakLimit l μ ν := by
  obtain ⟨m,he⟩ := exists_finiteMeasure hfin
  refine (of_finiteMeasure (m := m) (n := ⟨ν,inferInstance⟩) ?_).congr he.symm
  refine FiniteMeasure.tendsto_iff_forall_integral_tendsto.mpr fun f ↦
    (hint f).congr' (he.mono fun _ eq ↦ ?_)
  rw [eq]

lemma integral_compact [OpensMeasurableSpace α] [CompactSpace α]
    (h : WeakLimit l μ ν) {f : α → ℝ} (hf : Continuous f) :
    Tendsto (fun i ↦ ∫ x, f x ∂(μ i)) l (𝓝 (∫ x, f x ∂ν)) :=
  h.integral_bcf (mkOfCompact ⟨f,hf⟩)

lemma integral [OpensMeasurableSpace α] (h : WeakLimit l μ ν)
    {f : α → ℝ} (hf : Continuous f) {C : ℝ} (hb : ∀ x, |f x| ≤ C) :
    Tendsto (fun i ↦ ∫ x, f x ∂(μ i)) l (𝓝 (∫ x, f x ∂ν)) :=
  h.integral_bcf ⟨⟨f,hf⟩, C + C, fun x y ↦ (dist_le_norm_add_norm ..).trans
    (add_le_add (hb x) (hb y))⟩

variable [PseudoMetrizableSpace α] [BorelSpace α]

lemma closed (h : WeakLimit l μ ν) {s} (hs : IsClosed s) :
    limsup (fun i ↦ μ i s) l ≤ ν s := by
  obtain ⟨m, he⟩ := exists_finiteMeasure h.eventually_finite
  have hm := (h.congr he).tendsto (n := ⟨ν,h.finite⟩)
  exact le_trans (limsup_le_limsup (he.mono fun i eq ↦
    le_of_eq <| congrArg (fun v : Measure α ↦ v s) eq))
    (FiniteMeasure.limsup_measure_closed_le_of_tendsto hm hs)

lemma isOpen (h : WeakLimit l μ ν) {s} (hs : IsOpen s) :
    ν s ≤ liminf (fun i ↦ μ i s) l := by
  rcases l.eq_or_neBot with rfl|hl
  · simp
  have := h.finite
  obtain ⟨t,rfl,ht⟩ := ContinuitySet.exists_iUnion ν hs
  rw [measure_iUnion_eq_iSup_accumulate]
  refine iSup_le fun n ↦ ?_
  have hc : ContinuitySet ν (accumulate t n) := by
    induction n with
    | zero => simpa using ht 0
    | succ n ih => rw [accumulate_succ]; exact ih.union (ht _)
  rw [← (h.apply hc).liminf_eq]
  exact liminf_le_liminf (Eventually.of_forall fun _ ↦ measure_mono (accumulate_subset_iUnion n))

lemma ae_closed [l.NeBot] (h : WeakLimit l μ ν) {s} (hs : IsClosed s)
    (hae : ∀ᶠ i in l, ∀ᵐ x ∂μ i, x ∈ s) : ∀ᵐ x ∂ν, x ∈ s := by
  rw [ae_iff]
  exact nonpos_iff_eq_zero.mp ((h.isOpen hs.isOpen_compl).trans
    (liminf_le_of_frequently_le <| hae.frequently.mono fun _ he ↦ (ae_iff.mp he).le))

omit [PseudoMetrizableSpace α] [BorelSpace α] in
lemma of_open_closed [IsFiniteMeasure ν]
    (ho : ∀ s, IsOpen s → ν s ≤ liminf (fun i ↦ μ i s) l)
    (hc : ∀ s, IsClosed s → limsup (fun i ↦ μ i s) l ≤ ν s) :
    WeakLimit l μ ν :=
  ⟨inferInstance, fun hs ↦ tendsto_measure_of_le_liminf_measure_of_limsup_measure_le
    interior_subset subset_closure hs.null (ho _ isOpen_interior) (hc _ isClosed_closure)⟩

lemma exists_isCompact [T2Space α] {u : Ultrafilter ι} {c : ℝ≥0}
    (h : ∀ᶠ i in u, μ i univ ≤ c) {K : Set α} (hK : IsCompact K)
    (hs : ∀ᶠ i in u, ∀ᵐ x ∂μ i, x ∈ K) :
    ∃ ν, WeakLimit u μ ν := by
  obtain ⟨m,he⟩ := exists_finiteMeasure (μ := μ)
    (h.mono fun _ hi ↦ ⟨hi.trans_lt ENNReal.coe_lt_top⟩)
  obtain ⟨n, _, hn⟩ := (isCompact_setOfPred_finiteMeasure_le_of_isCompact c hK).ultrafilter_le_nhds
      (u.map m) (le_principal_iff.mpr (show
        ∀ᶠ i in u, (m i).mass ≤ c ∧ m i Kᶜ = 0 from by
          filter_upwards [he,h,hs] with i he hi hs
          rw [he] at hi hs
          exact ⟨ENNReal.coe_le_coe.mp (FiniteMeasure.ennreal_mass.trans_le hi),
            by simpa using (show (m i : Measure α) Kᶜ = 0 from ae_iff.mp hs)⟩))
  exact ⟨_, (of_finiteMeasure (m := m) (n := n) hn).congr he.symm⟩


omit [PseudoMetrizableSpace α] in
lemma of_map [PseudoMetrizableSpace β] [BorelSpace β]
    {f : α → β} (hf : Topology.IsInducing f)
    (h : WeakLimit l (fun i ↦ (μ i).map f) (ν.map f)) :
    WeakLimit l μ ν := by
  have hm := hf.continuous.measurable
  have : IsFiniteMeasure ν := ⟨by simpa [Measure.map_apply hm] using h.finite.measure_univ_lt_top⟩
  apply of_open_closed
  · intro s hs
    obtain ⟨t,ht,rfl⟩ := hf.isOpen_iff.mp hs
    simpa only [Measure.map_apply hm ht.measurableSet] using h.isOpen ht
  · intro s hs
    obtain ⟨t,ht,rfl⟩ := hf.isClosed_iff.mp hs
    simpa only [Measure.map_apply hm ht.measurableSet] using h.closed ht

omit [PseudoMetrizableSpace α] in
lemma exists_of_tight [PolishSpace α] {u : Ultrafilter ι} {c : ℝ≥0}
    (h : ∀ᶠ i in u, μ i univ ≤ c)
    (ht : ∀ ε : ℝ≥0∞, 0 < ε → ∃ K : Set α, IsCompact K ∧ ∀ᶠ i in u, μ i Kᶜ ≤ ε) :
    ∃ ν, WeakLimit u μ ν := by
  let := metrizableSpaceMetric α
  obtain ⟨f,hf⟩ := Metric.PiNatEmbed.exists_embedding_to_hilbert_cube (X := α)
  have hm := hf.continuous.measurableEmbedding hf.injective
  obtain ⟨ρ,hr⟩ := exists_compact (μ := fun i ↦ (μ i).map f)
    (u := u) (c := c) (by simpa [Measure.map_apply hm.measurable] using h)
  refine ⟨ρ.comap f, of_map hf.toIsInducing ?_⟩
  rw [hm.map_comap, Measure.restrict_eq_self_of_ae_mem]
  · exact hr
  rw [ae_iff]
  change ρ (range f)ᶜ = 0
  refine nonpos_iff_eq_zero.mp (le_of_forall_gt_imp_ge_of_dense fun ε he ↦ ?_)
  obtain ⟨K,hK,hε⟩ := ht ε he
  refine (measure_mono (compl_subset_compl.mpr (image_subset_range f K))).trans ?_
  refine (hr.isOpen (hK.image hf.continuous).isClosed.isOpen_compl).trans ?_
  simp only [hm.map_apply, preimage_compl, preimage_image_eq _ hf.injective]
  exact liminf_le_of_frequently_le hε.frequently

end WeakLimit
end OAI.NumberTheory.BSD.RADCOM
