module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaws

/-! Passing the real bound up and down compact levels. -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Contact

open _root_.MeasureTheory Set _root_.Topology LocalLaw
open scoped ENNReal Pointwise

private noncomputable def density (t : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (((1 - Real.exp (-t / 2)) ^ 2)⁻¹)

private lemma measurable_density : Measurable density := by unfold density; fun_prop

section

variable (D : Type) [Group D] [TopologicalSpace D] [MeasurableSpace D] [Setup D]

private noncomputable def nu : Measure D := vol.withDensity (density ∘ time)

private lemma realBound_iff : RealBound D ↔
    ∀ s, MeasurableSet s → (∀ x ∈ s, 0 < time x) → lam s ≤ nu D s := by
  let P := {x : D | 0 < time x}
  have hP : MeasurableSet P := measurableSet_lt measurable_const continuous_time.measurable
  change lam.restrict P ≤ (vol.restrict P).withDensity (density ∘ time) ↔ _
  rw [← restrict_withDensity hP, Measure.le_iff]
  constructor
  · intro h s hs hpos
    have := h s hs
    rwa [Measure.restrict_apply hs, Measure.restrict_apply hs,
      inter_eq_left.mpr (show s ⊆ P from hpos)] at this
  · intro h s hs
    rw [Measure.restrict_apply hs, Measure.restrict_apply hs]
    exact h _ (hs.inter hP) (fun _ h => h.2)

private lemma nu_lt_top {s : Set D} (hs : IsCompact s)
    (hpos : ∀ x ∈ s, 0 < time x) : nu D s < ⊤ := by
  let f (x : D) := ((1 - Real.exp (-time x / 2)) ^ 2)⁻¹
  have hf : ContinuousOn f s := by
    apply ContinuousOn.inv₀
    · exact (continuous_const.sub (Real.continuous_exp.comp
        (continuous_time.neg.div_const _))).pow _ |>.continuousOn
    · intro x hx
      have hx := hpos x hx
      exact pow_ne_zero _ (sub_ne_zero.mpr (Real.exp_lt_one_iff.mpr (by linarith)).ne')
  obtain ⟨C,hC⟩ := (hs.image_of_continuousOn hf).bddAbove
  rw [nu, withDensity_apply _ hs.measurableSet]
  calc
    _ ≤ ∫⁻ _ in s, ENNReal.ofReal C ∂vol :=
      lintegral_mono_ae ((ae_restrict_mem hs.measurableSet).mono fun x hx =>
        ENNReal.ofReal_le_ofReal (hC (mem_image_of_mem f hx)))
    _ < ⊤ := by rw [setLIntegral_const]; exact
        ENNReal.mul_lt_top ENNReal.ofReal_lt_top hs.measure_lt_top

private lemma realBound_from_compact [(lam (D := D)).InnerRegular]
    (h : ∀ s, IsCompact s → (∀ x ∈ s, 0 < time x) → lam s ≤ nu D s) :
    RealBound D := by
  rw [realBound_iff]
  intro s hs hpos
  rw [hs.measure_eq_iSup_isCompact lam]
  exact iSup_le (fun _ => iSup_le fun st => iSup_le fun ht =>
    (h _ ht (fun x hx => hpos _ (st hx))).trans (measure_mono st))

end

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K] (x : PlacePt K)

section

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [SecondCountableTopology G] (q : K →ₜ* G)

private lemma on_iff :
    letI := x.setup
    letI := x.setupOn q
    RealBound (x.DOn q) ↔ ∀ s : Set (x.DOn q), MeasurableSet s → (∀ d ∈ s, 0 < time d) →
      lam (x.toDOn q ⁻¹' s) ≤ nu _ (x.toDOn q ⁻¹' s) := by
  let := x.setup
  let := x.setupOn q
  have hm : Measurable (x.toDOn q) := (x.toDOn q).continuous.measurable
  have he : nu (x.DOn q) = (nu x.D).map (x.toDOn q) := by
    rw [nu, ← (x.setupOn_vol q).map_eq,
      GoodContact.withDensity_map _ hm (measurable_density.comp continuous_time.measurable)]
    rfl
  rw [realBound_iff]
  refine forall_congr' fun s => forall_congr' fun hs => forall_congr' fun hpos => ?_
  have h1 : 1 ∉ s := by intro h; simpa using hpos _ h
  rw [he, Measure.map_apply hm hs,
    show lam (D := (x.DOn q)) = mapOffOne (x.toDOn q) lam from x.setupOn_lam q,
    mapOffOne_apply hm hs h1]

public lemma realBoundOn :
    letI := x.setup
    letI := x.setupOn q
    RealBound x.D → RealBound (x.DOn q) := by
  let := x.setup
  let := x.setupOn q
  rw [on_iff, realBound_iff]
  exact fun h s hs hpos => h _ (hs.preimage (x.toDOn q).continuous.measurable)
    (fun _ hd => hpos _ hd)

end

public lemma realBound_of_small
    (h : ∀ U ∈ 𝓝 (1 : K), ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G)
      (_ : IsCompactLie G) (_ : MeasurableSpace G) (_ : BorelSpace G) (q : K →ₜ* G),
      (∀ k, q k = 1 → k ∈ U) ∧ (letI := x.setupOn q; RealBound (x.DOn q))) :
    letI := x.setup; RealBound x.D := by
  let := x.setup
  have : (lam (D := (x.D))).InnerRegular := x.finite_lam.innerRegular
  apply realBound_from_compact
  intro s hs hpos
  let t : Set x.D := time ⁻¹' (time '' s)
  have ht : IsCompact t := isProperMap_time.isCompact_preimage (hs.image continuous_time)
  have st : s ⊆ t := subset_preimage_image _ _
  have : IsFiniteMeasure ((nu x.D).restrict t) := by
    constructor
    rw [Measure.restrict_apply_univ]
    apply nu_lt_top _ ht
    rintro d ⟨d',hd,e⟩
    exact e ▸ hpos d' hd
  suffices lam s ≤ ((nu x.D).restrict t) s from
    this.trans (Measure.restrict_le_self s)
  rw [Set.measure_eq_iInf_isOpen s ((nu x.D).restrict t)]
  refine le_iInf fun V => le_iInf fun hV => le_iInf fun hopen => ?_
  let bad := (s⁻¹ * (t ∩ Vᶜ)) ∩ {d | time d = 0}
  let r (d : x.D) := d.val.2
  have hc : IsCompact (r '' bad) :=
    ((hs.inv.mul (ht.inter_right hopen.isClosed_compl)).inter_right
      (isClosed_eq continuous_time continuous_const)).image (by unfold r; fun_prop)
  have hn : 1 ∉ r '' bad := by
    rintro ⟨_,⟨⟨d,hd,e,he,rfl⟩,ht⟩,hr⟩
    have : d*e = 1 := Subtype.ext (Prod.ext ht hr)
    have : e = d⁻¹ := (inv_eq_of_mul_eq_one_right this).symm
    subst e
    exact he.2 (hV hd)
  obtain ⟨G,_,_,_,_,_,q,hq,hb⟩ := h _ (hc.isClosed.isOpen_compl.mem_nhds hn)
  let := x.setupOn q
  let f := x.toDOn q
  calc
    lam s ≤ lam (f ⁻¹' (f '' s)) := measure_mono (subset_preimage_image _ _)
    _ ≤ nu _ (f ⁻¹' (f '' s)) :=
      (on_iff x q).mp hb _ (hs.image f.continuous).measurableSet
        (by rintro _ ⟨_,hd,rfl⟩; exact hpos _ hd)
    _ ≤ _ := by
      rw [Measure.restrict_apply hopen.measurableSet]
      apply measure_mono
      rintro d ⟨e,he,eq⟩
      have hd : d ∈ t := ⟨e,he,congrArg (time (D := (x.DOn q))) eq⟩
      refine ⟨?_,hd⟩
      by_contra hv
      have hz : f (e⁻¹*d) = 1 := by rw [map_mul, map_inv, eq, inv_mul_cancel]
      exact hq (r (e⁻¹*d)) (congrArg (fun z => z.val.2) hz)
        ⟨_,⟨⟨_,inv_mem_inv.mpr he,_,⟨hd,hv⟩,rfl⟩,congrArg (time (D := (x.DOn q))) hz⟩,rfl⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Contact
