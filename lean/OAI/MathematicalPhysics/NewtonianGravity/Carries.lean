module

public import OAI.MathematicalPhysics.NewtonianGravity.VolumeDefs
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# Measure-preserving passages

`Carries` is a property of a partial Borel injection, asserting that it takes the
restriction of one measure to the restriction of another measure. `PiecewiseCarries`
is the area-formula version: meant also for passages with multiplicity or zero
Jacobian. Both compose and localize. Key results:

* `Carries.measure_image_of_subset` (even for arbitrary subsets, by bimeasurability),
  `Carries.lintegral_image`;
* `PiecewiseCarries.measure_image_le`, `PiecewiseCarries.area_formula` (the integral
  counting multiplicity equals the source measure; the allowed null pieces don't matter).

We work in general measurable spaces as far as possible; Standard Borel is useful in
`PiecewiseCarries.carries` to guarantee measurability of images for Borel injections.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity

open Set Filter MeasureTheory
open scoped Topology ENNReal

variable {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
  {μ : Measure α} {ν : Measure β} {ρ : Measure γ}
  {f : α → β} {g : β → γ} {s t : Set α} {u : Set β}

theorem measurable_restrict_iff (hs : MeasurableSet s) :
    Measurable (s.domRestrict f) ↔ ∀ ⦃u⦄, MeasurableSet u → MeasurableSet (s ∩ f ⁻¹' u) := by
  have he := MeasurableEmbedding.subtype_coe hs
  constructor
  · intro h u hu
    have h' : MeasurableSet ((↑) ⁻¹' f ⁻¹' u : Set s) := h hu
    simpa only [image_preimage_eq_range_inter, Subtype.range_coe] using he.measurableSet_image' h'
  · intro h u hu
    change MeasurableSet ((↑) ⁻¹' f ⁻¹' u : Set s)
    rw [← he.measurableSet_image, image_preimage_eq_range_inter, Subtype.range_coe]
    exact h hu

private theorem embedding_of_image (hs : MeasurableSet s) (hf : Measurable (s.domRestrict f))
    (hi : InjOn f s) (h : ∀ ⦃t⦄, t ⊆ s → MeasurableSet t → MeasurableSet (f '' t)) :
    MeasurableEmbedding (s.domRestrict f) := by
  refine ⟨injOn_iff_injective.mp hi, hf, fun t ht => ?_⟩
  change MeasurableSet ((f ∘ (↑)) '' t)
  rw [image_comp]
  exact h (image_subset_iff.mpr fun x _ => x.property) (hs.subtype_image ht)

private theorem embedding_image (hf : MeasurableEmbedding (s.domRestrict f)) :
    MeasurableSet (f '' s) :=
  range_domRestrict f s ▸ hf.measurableSet_range

private theorem embedding_of_comp (hg : MeasurableEmbedding g)
    (h : MeasurableEmbedding (g ∘ f)) : MeasurableEmbedding f :=
  ⟨Function.Injective.of_comp h.injective, hg.measurable_comp_iff.mp h.measurable,
    fun t ht => by rw [← hg.measurableSet_image, ← image_comp]; exact h.measurableSet_image' ht⟩

theorem map_prod_of_aemeasurable {δ : Type*} [MeasurableSpace δ] {g : γ → δ}
    [SFinite μ] [SFinite ρ]
    (hf : AEMeasurable f μ) (hg : AEMeasurable g ρ) :
    (μ.prod ρ).map (Prod.map f g) = (μ.map f).prod (ρ.map g) := by
  rw [Measure.map_congr hf.ae_eq_mk, Measure.map_congr hg.ae_eq_mk,
    Measure.map_prod_map _ _ hf.measurable_mk hg.measurable_mk]
  exact Measure.map_congr (Eventually.mp
    (Measure.quasiMeasurePreserving_fst.ae hf.ae_eq_mk)
    ((Measure.quasiMeasurePreserving_snd.ae hg.ae_eq_mk).mono
      fun _ h₂ h₁ => Prod.ext h₁ h₂))

theorem cover_of_local {δ : Type*} [TopologicalSpace δ] [SecondCountableTopology δ]
    {P : Set δ → Prop} {s : Set δ}
    (h : ∀ x ∈ s, ∃ t ∈ 𝓝 x, P (s ∩ t)) :
    ∃ (C : Set δ) (_ : C.Countable) (p : C → Set δ),
      (⋃ i, p i) = s ∧ ∀ i, P (p i) := by
  choose! t ht hP using h
  obtain ⟨C, hs, hc, he⟩ := TopologicalSpace.countable_cover_nhdsWithin
    (fun x hx => mem_nhdsWithin_of_mem_nhds (ht x hx))
  refine ⟨C, hc, fun i => s ∩ t i, ?_, fun i => hP i (hs i.property)⟩
  rw [← inter_iUnion, iUnion_subtype]
  exact inter_eq_self_of_subset_left he

theorem restrict_withDensity_congr {p q : α → ℝ≥0∞}
    (μ : Measure α) (hs : MeasurableSet s) (h : EqOn p q s) :
    (μ.withDensity p).restrict s = (μ.withDensity q).restrict s := by
  rw [restrict_withDensity hs, restrict_withDensity hs]
  exact withDensity_congr_ae ((ae_restrict_mem hs).mono fun _ hx => h hx)

theorem restrict_withDensity_mul {p q r : α → ℝ≥0∞}
    (μ : Measure α) (hs : MeasurableSet s) (hp : Measurable (s.domRestrict p))
    (hfin : ∀ x ∈ s, p x < ∞) (h : ∀ x ∈ s, p x * q x = r x) :
    ((μ.withDensity p).withDensity q).restrict s = (μ.withDensity r).restrict s := by
  ext t ht
  have ha : AEMeasurable p (μ.restrict (t ∩ s)) :=
    aemeasurable_restrict_of_measurable_subtype (ht.inter hs)
      (measurable_restrict₂_apply inter_subset_right hp)
  rw [Measure.restrict_apply ht, Measure.restrict_apply ht, withDensity_apply _ (ht.inter hs),
    withDensity_apply _ (ht.inter hs),
    setLIntegral_withDensity_eq_setLIntegral_mul_non_measurable₀ _ ha _ (ht.inter hs)
      ((ae_restrict_mem (ht.inter hs)).mono fun x hx => hfin x hx.2)]
  exact setLIntegral_congr_fun (ht.inter hs) fun x hx => h x hx.2

namespace Carries

theorem injOn (h : Carries μ ν f s) : InjOn f s :=
  injOn_iff_injective.mpr h.embedding.injective

theorem measurable_restrict (h : Carries μ ν f s) : Measurable (s.domRestrict f) :=
  h.embedding.measurable

theorem measurableSet_preimage (h : Carries μ ν f s) (hu : MeasurableSet u) :
    MeasurableSet (s ∩ f ⁻¹' u) :=
  (measurable_restrict_iff h.measurableSet).mp h.measurable_restrict hu

theorem measurableSet_image (h : Carries μ ν f s) : MeasurableSet (f '' s) :=
  embedding_image h.embedding

theorem mono (h : Carries μ ν f s) (ht : MeasurableSet t) (hts : t ⊆ s) :
    Carries μ ν f t := by
  have he : MeasurableEmbedding (inclusion hts) :=
    embedding_of_comp (MeasurableEmbedding.subtype_coe h.measurableSet)
      (MeasurableEmbedding.subtype_coe ht)
  exact ⟨ht, h.embedding.comp he, fun _ ha => h.measure_image' (ha.trans hts)⟩

theorem congr (h : Carries μ ν f s) {f' : α → β} (h' : EqOn f f' s) :
    Carries μ ν f' s := by
  have he : s.domRestrict f = s.domRestrict f' := funext fun x => h' x.property
  refine ⟨h.measurableSet, he ▸ h.embedding, fun t ht ht' => ?_⟩
  rw [← (h'.mono ht).image_eq]
  exact h.measure_image' ht ht'

theorem measure_image (h : Carries μ ν f s) : ν (f '' s) = μ s :=
  h.measure_image' Subset.rfl h.measurableSet

theorem aemeasurable (h : Carries μ ν f s) : AEMeasurable f (μ.restrict s) :=
  aemeasurable_restrict_of_measurable_subtype h.measurableSet h.measurable_restrict

private theorem map_eq_subtype (hs : MeasurableSet s) (hf : Measurable (s.domRestrict f))
    (μ : Measure α) :
    (μ.restrict s).map f = (μ.comap (↑)).map (s.domRestrict f) := by
  rw [← map_comap_subtype_coe hs μ]
  refine AEMeasurable.map_map_of_aemeasurable ?_ measurable_subtype_coe.aemeasurable
  rw [map_comap_subtype_coe hs μ]
  exact aemeasurable_restrict_of_measurable_subtype hs hf

private theorem map_apply (hs : MeasurableSet s) (hf : MeasurableEmbedding (s.domRestrict f))
    (μ : Measure α) (u : Set β) :
    (μ.restrict s).map f u = μ (s ∩ f ⁻¹' u) := by
  rw [map_eq_subtype hs hf.measurable, hf.map_apply, (MeasurableEmbedding.subtype_coe hs).comap_apply]
  change μ ((↑) '' (((↑) ⁻¹' f ⁻¹' u) : Set s)) = _
  rw [image_preimage_eq_range_inter, Subtype.range_coe]

theorem map_restrict (h : Carries μ ν f s) :
    (μ.restrict s).map f = ν.restrict (f '' s) := by
  ext u hu
  rw [map_apply h.measurableSet h.embedding, Measure.restrict_apply hu, inter_comm u,
    ← image_inter_preimage]
  exact (h.measure_image' inter_subset_left (h.measurableSet_preimage hu)).symm

theorem measure_preimage (h : Carries μ ν f s) (u : Set β) :
    μ (s ∩ f ⁻¹' u) = ν ((f '' s) ∩ u) := by
  rw [← map_apply h.measurableSet h.embedding, h.map_restrict,
    Measure.restrict_apply' h.measurableSet_image, inter_comm]

private theorem image_eq_of_map (hs : MeasurableSet s)
    (hf : MeasurableEmbedding (s.domRestrict f))
    (h : (μ.restrict s).map f = ν.restrict (f '' s)) (ht : t ⊆ s) :
    ν (f '' t) = μ t := by
  have e := map_apply hs hf μ (f '' t)
  rwa [h, Measure.restrict_apply' (embedding_image hf),
    inter_eq_self_of_subset_left (image_mono ht), inter_comm,
    (injOn_iff_injective.mpr hf.injective).preimage_image_inter ht] at e

theorem measure_image_of_subset (h : Carries μ ν f s) (hts : t ⊆ s) :
    ν (f '' t) = μ t :=
  image_eq_of_map h.measurableSet h.embedding h.map_restrict hts

theorem lintegral_image (h : Carries μ ν f s) (g : β → ℝ≥0∞) :
    ∫⁻ y in f '' s, g y ∂ν = ∫⁻ x in s, g (f x) ∂μ := by
  rw [← h.map_restrict, map_eq_subtype h.measurableSet h.measurable_restrict,
    h.embedding.lintegral_map, ← map_comap_subtype_coe h.measurableSet μ,
    (MeasurableEmbedding.subtype_coe h.measurableSet).lintegral_map]
  rfl

theorem of_map_restrict (hs : MeasurableSet s)
    (hf : MeasurableEmbedding (s.domRestrict f))
    (h : (μ.restrict s).map f = ν.restrict (f '' s)) :
    Carries μ ν f s :=
  ⟨hs, hf, fun _ ht _ => image_eq_of_map hs hf h ht⟩

theorem congr_measure (h : Carries μ ν f s) {μ' : Measure α} {ν' : Measure β}
    (hμ : μ.restrict s = μ'.restrict s)
    (hν : ν.restrict (f '' s) = ν'.restrict (f '' s)) :
    Carries μ' ν' f s :=
  of_map_restrict h.measurableSet h.embedding (by rw [← hμ, ← hν, h.map_restrict])

/-- Restrict both measures (on corresponding sets). -/
theorem restrict_measures (h : Carries μ ν f s) (he : ∀ x ∈ s, f x ∈ u ↔ x ∈ t) :
    Carries (μ.restrict t) (ν.restrict u) f s := by
  refine ⟨h.measurableSet, h.embedding, fun a ha hm => ?_⟩
  rw [Measure.restrict_apply hm, Measure.restrict_apply (h.mono hm ha).measurableSet_image,
    ← image_inter_preimage, h.measure_image_of_subset (inter_subset_left.trans ha)]
  exact congrArg μ (Set.ext fun x => and_congr_right fun hx => he x (ha hx))

theorem smul (h : Carries μ ν f s) (c : ℝ≥0∞) :
    Carries (c • μ) (c • ν) f s :=
  ⟨h.measurableSet, h.embedding, fun t ht _ => by
    rw [Measure.smul_apply, Measure.smul_apply, h.measure_image_of_subset ht]⟩

theorem withDensity (h : Carries μ ν f s) {p : α → ℝ≥0∞} {q : β → ℝ≥0∞}
    (heq : ∀ x ∈ s, p x = q (f x)) :
    Carries (μ.withDensity p) (ν.withDensity q) f s := by
  refine ⟨h.measurableSet, h.embedding, fun t ht ht' => ?_⟩
  have k := h.mono ht' ht
  rw [withDensity_apply _ k.measurableSet_image, withDensity_apply _ ht', k.lintegral_image]
  exact setLIntegral_congr_fun ht' fun x hx => (heq x (ht hx)).symm

theorem withDensity_mul {p r : α → ℝ≥0∞} {q : β → ℝ≥0∞}
    (h : Carries (μ.withDensity p) ν f s)
    (hp : Measurable (s.domRestrict p)) (hfin : ∀ x ∈ s, p x < ∞)
    (heq : ∀ x ∈ s, p x * q (f x) = r x) :
    Carries (μ.withDensity r) (ν.withDensity q) f s :=
  (h.withDensity (p := q ∘ f) (fun _ _ => rfl)).congr_measure
    (restrict_withDensity_mul μ h.measurableSet hp hfin heq) rfl

theorem comp (hg : Carries ν ρ g u) (hf : Carries μ ν f s)
    (hm : MapsTo f s u) :
    Carries μ ρ (g ∘ f) s := by
  have he : MeasurableEmbedding (hm.restrict _ _ _) :=
    embedding_of_comp (MeasurableEmbedding.subtype_coe hg.measurableSet) hf.embedding
  refine ⟨hf.measurableSet, hg.embedding.comp he, fun t ht _ => ?_⟩
  rw [image_comp, hg.measure_image_of_subset ((image_mono ht).trans hm.image_subset),
    hf.measure_image_of_subset ht]

theorem comp_inter (hg : Carries ν ρ g u) (hf : Carries μ ν f s) :
    Carries μ ρ (g ∘ f) (s ∩ f ⁻¹' u) :=
  hg.comp (hf.mono (hf.measurableSet_preimage hg.measurableSet) inter_subset_left)
    (fun _ hx => hx.2)

theorem symm (h : Carries μ ν f s) {g : β → α} (hg : LeftInvOn g f s) :
    Carries ν μ g (f '' s) := by
  have hm : MapsTo g (f '' s) s := mapsTo_iff_image_subset.mpr hg.image_image.le
  have he : MeasurableEmbedding (hm.restrict _ _ _) := by
    apply embedding_of_comp h.embedding
    have eq : s.domRestrict f ∘ (hm.restrict _ _ _) = (↑) :=
      funext fun x => hg.rightInvOn_image x.property
    rw [eq]
    exact MeasurableEmbedding.subtype_coe h.measurableSet_image
  refine ⟨h.measurableSet_image, (MeasurableEmbedding.subtype_coe h.measurableSet).comp he,
    fun v hv _ => ?_⟩
  have k : LeftInvOn f g v := fun _ hx => hg.rightInvOn_image (hv hx)
  rw [← h.measure_image_of_subset ((image_mono hv).trans hm.image_subset), k.image_image]

theorem prod {δ : Type*} [MeasurableSpace δ] {g : γ → δ} {v : Set γ} {σ : Measure δ}
    [SFinite μ] [SFinite ν] [SFinite ρ] [SFinite σ]
    (hf : Carries μ ν f s) (hg : Carries ρ σ g v) :
    Carries (μ.prod ρ) (ν.prod σ) (Prod.map f g) (s ×ˢ v) := by
  refine of_map_restrict (hf.measurableSet.prod hg.measurableSet)
    ((hf.embedding.prodMap hg.embedding).comp (MeasurableEquiv.Set.prod s v).measurableEmbedding) ?_
  rw [← Measure.prod_restrict, map_prod_of_aemeasurable hf.aemeasurable hg.aemeasurable,
    hf.map_restrict, hg.map_restrict, prodMap_image_prod, Measure.prod_restrict]

theorem piecewiseCarries (h : Carries μ ν f s) : PiecewiseCarries μ ν f s :=
  ⟨h.measurableSet, h.measurable_restrict, {s}, countable_singleton _, sUnion_singleton _,
    by rintro _ rfl; exact .inl h⟩

theorem id (μ : Measure α) (hs : MeasurableSet s) : Carries μ μ id s :=
  ⟨hs, MeasurableEmbedding.subtype_coe hs, fun _ _ _ => by rw [image_id]⟩

end Carries

namespace PiecewiseCarries

theorem of_null (hs : MeasurableSet s) (hf : Measurable (s.domRestrict f))
    (hμ : μ s = 0) (hν : ν (f '' s) = 0) :
    PiecewiseCarries μ ν f s :=
  ⟨hs, hf, {s}, countable_singleton _, sUnion_singleton _,
    by rintro _ rfl; exact .inr ⟨hs, hμ, hν⟩⟩

theorem iUnion {ι : Type*} [Countable ι] {s : ι → Set α}
    (h : ∀ i, PiecewiseCarries μ ν f (s i)) :
    PiecewiseCarries μ ν f (⋃ i, s i) := by
  have hm := MeasurableSet.iUnion fun i => (h i).measurableSet
  choose C hc he hp using fun i => (h i).cover
  refine ⟨hm, (measurable_restrict_iff hm).mpr (fun u hu => ?_), ⋃ i, C i,
    countable_iUnion hc, ?_, ?_⟩
  · rw [iUnion_inter]
    exact .iUnion fun i => (measurable_restrict_iff (h i).measurableSet).mp
      (h i).measurable_restrict hu
  · rw [sUnion_iUnion]
    simp only [he]
  · intro t ht
    obtain ⟨i, hi⟩ := mem_iUnion.mp ht
    exact hp i t hi

theorem union (hs : PiecewiseCarries μ ν f s) (ht : PiecewiseCarries μ ν f t) :
    PiecewiseCarries μ ν f (s ∪ t) := by
  rw [union_eq_iUnion]
  exact iUnion (by rintro (_|_); exact ht; exact hs)

theorem split (t : Set α) (hl : PiecewiseCarries μ ν f (s ∩ t))
    (hr : PiecewiseCarries μ ν f (s \ t)) :
    PiecewiseCarries μ ν f s := by
  simpa only [inter_union_sdiff] using hl.union hr

theorem exists_partition (h : PiecewiseCarries μ ν f s)
    (ht : MeasurableSet t) (hts : t ⊆ s) :
    ∃ p : ℕ → Set α, (⋃ i, p i) = t ∧
      Pairwise (fun i j => Disjoint (p i) (p j)) ∧
      (∀ i, MeasurableSet (p i)) ∧
      ∀ i, Carries μ ν f (p i) ∨ (μ (p i) = 0 ∧ ν (f '' p i) = 0) := by
  obtain ⟨C, hc, he, hp⟩ := h.cover
  obtain ⟨a, ha⟩ := (hc.insert ∅).exists_eq_range (insert_nonempty ..)
  have hcoe (i) : Carries μ ν f (a i) ∨
      (MeasurableSet (a i) ∧ μ (a i) = 0 ∧ ν (f '' a i) = 0) := by
    have : a i ∈ insert ∅ C := ha.symm ▸ mem_range_self i
    rcases this with e | hi
    · right; rw [e]; simp
    · exact hp _ hi
  let p := disjointed (fun i => t ∩ a i)
  have pm : ∀ i, MeasurableSet (p i) :=
    MeasurableSet.disjointed fun i => ht.inter ((hcoe i).elim Carries.measurableSet And.left)
  refine ⟨p, ?_, disjoint_disjointed _, pm, fun i => ?_⟩
  · rw [iUnion_disjointed, ← inter_iUnion, ← sUnion_range, ← ha,
      sUnion_insert, empty_union, he, inter_eq_self_of_subset_left hts]
  · have hs : p i ⊆ a i := (disjointed_subset ..).trans inter_subset_right
    rcases hcoe i with k | ⟨_, hμ, hν⟩
    · exact .inl (k.mono (pm i) hs)
    · exact .inr ⟨measure_mono_null hs hμ, measure_mono_null (image_mono hs) hν⟩

theorem mono (h : PiecewiseCarries μ ν f s) (ht : MeasurableSet t) (hts : t ⊆ s) :
    PiecewiseCarries μ ν f t := by
  obtain ⟨p, rfl, _, pm, hp⟩ := h.exists_partition ht hts
  refine iUnion fun i => ?_
  rcases hp i with k | ⟨hμ, hν⟩
  · exact k.piecewiseCarries
  · exact of_null (pm i)
      (measurable_restrict₂_apply ((subset_iUnion p i).trans hts) h.measurable_restrict)
      hμ hν

theorem measure_image_le (h : PiecewiseCarries μ ν f s) (hts : t ⊆ s) :
    ν (f '' t) ≤ μ t := by
  obtain ⟨p, he, hd, pm, hp⟩ := h.exists_partition
    ((measurableSet_toMeasurable μ t).inter h.measurableSet) inter_subset_right
  have ht : t ⊆ ⋃ i, p i := he.symm ▸ subset_inter (subset_toMeasurable _ _) hts
  calc
    ν (f '' t) ≤ ν (f '' (⋃ i, p i)) := measure_mono (image_mono ht)
    _ ≤ ∑' i, ν (f '' p i) := by rw [image_iUnion]; exact measure_iUnion_le _
    _ = μ (⋃ i, p i) := by
      rw [measure_iUnion hd pm]
      exact tsum_congr fun i => (hp i).elim Carries.measure_image fun e => e.2.trans e.1.symm
    _ ≤ μ (toMeasurable μ t) := by rw [he]; exact measure_mono inter_subset_left
    _ = _ := measure_toMeasurable _

private theorem encard_iUnion {δ : Type*} {p : ℕ → Set δ}
    (hd : Pairwise (fun i j => Disjoint (p i) (p j))) :
    ((⋃ i, p i).encard : ℝ≥0∞) = ∑' i, ((p i).encard : ℝ≥0∞) := by
  let : MeasurableSpace δ := ⊤
  rw [← Measure.count_apply (s := ⋃ i, p i) trivial, measure_iUnion hd (fun _ => trivial)]
  exact tsum_congr fun _ => Measure.count_apply trivial

omit [MeasurableSpace α] [MeasurableSpace β] in
private theorem fiber_empty {y : β} (h : y ∉ f '' s) :
    {x ∈ s | f x = y} = ∅ :=
  eq_empty_iff_forall_notMem.mpr fun x hx => h ⟨x, hx⟩

private theorem piece_formula
    (h : Carries μ ν f s ∨ (μ s = 0 ∧ ν (f '' s) = 0)) :
    AEMeasurable (fun y => ({x ∈ s | f x = y}.encard : ℝ≥0∞)) ν ∧
      ∫⁻ y, ({x ∈ s | f x = y}.encard : ℝ≥0∞) ∂ν = μ s := by
  rcases h with h | ⟨hμ, hν⟩
  · have e : (fun y => ({x ∈ s | f x = y}.encard : ℝ≥0∞)) =
        (f '' s).indicator (fun _ => 1) := by
      funext y
      by_cases hy : y ∈ f '' s
      · rw [indicator_of_mem hy]
        obtain ⟨x, hx, he⟩ := hy
        have k : {z ∈ s | f z = y} = {x} :=
          Subset.antisymm (fun _ hz => h.injOn hz.1 hx (hz.2.trans he.symm))
            (singleton_subset_iff.mpr ⟨hx, he⟩)
        rw [k, encard_singleton, ENat.toENNReal_one]
      · rw [fiber_empty hy, encard_empty, ENat.toENNReal_zero, indicator_of_notMem hy]
    rw [e, lintegral_indicator h.measurableSet_image, setLIntegral_one, h.measure_image]
    exact ⟨(measurable_const.indicator h.measurableSet_image).aemeasurable, rfl⟩
  · have e : (fun y => ({x ∈ s | f x = y}.encard : ℝ≥0∞)) =ᵐ[ν] fun _ => 0 := by
      filter_upwards [compl_mem_ae_iff.mpr hν] with y hy
      rw [fiber_empty hy, encard_empty, ENat.toENNReal_zero]
    rw [lintegral_congr_ae e, lintegral_zero, hμ]
    exact ⟨aemeasurable_const.congr e.symm, rfl⟩

/-- Area formula, counting multiplicity. -/
theorem area_formula (h : PiecewiseCarries μ ν f s) :
    AEMeasurable (fun y => ({x ∈ s | f x = y}.encard : ℝ≥0∞)) ν ∧
      ∫⁻ y, ({x ∈ s | f x = y}.encard : ℝ≥0∞) ∂ν = μ s := by
  obtain ⟨p, rfl, hd, pm, hp⟩ := h.exists_partition h.measurableSet Subset.rfl
  have e : (fun y => ({x ∈ ⋃ i, p i | f x = y}.encard : ℝ≥0∞)) =
      fun y => ∑' i, ({x ∈ p i | f x = y}.encard : ℝ≥0∞) := by
    funext y
    change (((⋃ i, p i) ∩ {x | f x = y}).encard : ℝ≥0∞) = _
    rw [iUnion_inter]
    exact encard_iUnion fun _ _ hij => (hd hij).mono inter_subset_left inter_subset_left
  have hm := fun i => (piece_formula (hp i)).1
  rw [e, lintegral_tsum hm, measure_iUnion hd pm]
  exact ⟨AEMeasurable.tsum hm, tsum_congr fun i => (piece_formula (hp i)).2⟩

/-- Outer-measure version provided the multiplicity bound holds on the full measurable
domain `s`. -/
theorem le_mul_measure_image_of_subset (h : PiecewiseCarries μ ν f s) (n : ℕ)
    (hm : ∀ y, {x ∈ s | f x = y}.encard ≤ n) (ht : t ⊆ s) :
    μ t ≤ (n : ℝ≥0∞) * ν (f '' t) := by
  let u := toMeasurable ν (f '' t)
  have hu : MeasurableSet u := measurableSet_toMeasurable _ _
  have hp := (measurable_restrict_iff h.measurableSet).mp h.measurable_restrict hu
  have hsub : t ⊆ s ∩ f ⁻¹' u :=
    subset_inter ht (image_subset_iff.mp (subset_toMeasurable _ _))
  calc
    μ t ≤ μ (s ∩ f ⁻¹' u) := measure_mono hsub
    _ ≤ ∫⁻ y, u.indicator (fun _ => n) y ∂ν := by
      rw [← (h.mono hp inter_subset_left).area_formula.2]
      apply lintegral_mono
      intro y
      by_cases hy : y ∈ u
      · rw [indicator_of_mem hy]
        simpa only [ENat.toENNReal_coe] using ENat.toENNReal_mono
          ((encard_le_encard (by exact fun x hx => ⟨hx.1.1, hx.2⟩)).trans (hm y))
      · have he : y ∉ f '' (s ∩ f ⁻¹' u) := by rintro ⟨x, hx, rfl⟩; exact hy hx.2
        dsimp only
        rw [fiber_empty he, encard_empty, ENat.toENNReal_zero]
        exact zero_le
    _ = _ := by rw [lintegral_indicator hu, setLIntegral_const, measure_toMeasurable]

/-- If multiplicity on `s` is bounded by `n`, get the reverse inequality with this factor. -/
theorem le_mul_measure_image (h : PiecewiseCarries μ ν f s) (n : ℕ)
    (hm : ∀ y, {x ∈ s | f x = y}.encard ≤ n) :
    μ s ≤ (n : ℝ≥0∞) * ν (f '' s) :=
  h.le_mul_measure_image_of_subset n hm Subset.rfl

theorem measure_image_of_injOn (h : PiecewiseCarries μ ν f s) (hi : InjOn f s) (ht : t ⊆ s) :
    ν (f '' t) = μ t := by
  refine (h.measure_image_le ht).antisymm ?_
  have hn (y) : {x ∈ s | f x = y}.encard ≤ ((1 : ℕ) : ℕ∞) := by
    rw [Nat.cast_one, encard_le_one_iff]
    exact fun _ _ hx hz => hi hx.1 hz.1 (hx.2.trans hz.2.symm)
  simpa only [Nat.cast_one, one_mul] using h.le_mul_measure_image_of_subset 1 hn ht

theorem carries_of_embedding (h : PiecewiseCarries μ ν f s)
    (he : MeasurableEmbedding (s.domRestrict f)) : Carries μ ν f s :=
  ⟨h.measurableSet, he, fun _ ht _ =>
    h.measure_image_of_injOn (injOn_iff_injective.mpr he.injective) ht⟩

theorem carries [StandardBorelSpace α] [StandardBorelSpace β]
    (h : PiecewiseCarries μ ν f s) (hi : InjOn f s) :
    Carries μ ν f s := by
  have := h.measurableSet.standardBorel
  exact h.carries_of_embedding
    (h.measurable_restrict.measurableEmbedding (injOn_iff_injective.mp hi))

theorem of_locally [TopologicalSpace α] [SecondCountableTopology α]
    [OpensMeasurableSpace α]
    (h : ∀ x ∈ s, ∃ t ∈ 𝓝 x, PiecewiseCarries μ ν f (s ∩ t)) :
    PiecewiseCarries μ ν f s := by
  obtain ⟨C, hc, p, rfl, hp⟩ := cover_of_local (P := PiecewiseCarries μ ν f) h
  have := hc.to_subtype
  exact iUnion hp

theorem transfer (h : PiecewiseCarries μ ν f s) {μ' : Measure α} {f' : α → γ}
    (hc : ∀ ⦃t⦄, t ⊆ s → Carries μ ν f t → PiecewiseCarries μ' ρ f' t)
    (hn : ∀ ⦃t⦄, t ⊆ s → MeasurableSet t → μ t = 0 → ν (f '' t) = 0 →
      PiecewiseCarries μ' ρ f' t) :
    PiecewiseCarries μ' ρ f' s := by
  obtain ⟨p, rfl, _, pm, hp⟩ := h.exists_partition h.measurableSet Subset.rfl
  exact iUnion fun i =>
    (hp i).elim (hc (subset_iUnion p i)) fun e => hn (subset_iUnion p i) (pm i) e.1 e.2

theorem congr (h : PiecewiseCarries μ ν f s) {f' : α → β} (h' : EqOn f f' s) :
    PiecewiseCarries μ ν f' s := by
  have he : s.domRestrict f = s.domRestrict f' := funext fun x => h' x.property
  have hh := h.measurable_restrict
  rw [he] at hh
  refine h.transfer (fun _ ht k => (k.congr (h'.mono ht)).piecewiseCarries)
    (fun t ht hm hμ hν => of_null hm (measurable_restrict₂_apply ht hh) hμ ?_)
  rwa [← (h'.mono ht).image_eq]

theorem comp (hg : PiecewiseCarries ν ρ g u) (hf : PiecewiseCarries μ ν f s)
    (hm : MapsTo f s u) :
    PiecewiseCarries μ ρ (g ∘ f) s := by
  have he : Measurable (s.domRestrict (g ∘ f)) :=
    hg.measurable_restrict.comp (show Measurable (hm.restrict _ _ _) from
      hf.measurable_restrict.subtype_mk)
  apply hf.transfer
  · intro t ht k
    obtain ⟨p, rfl, _, pm, hp⟩ := hg.exists_partition hg.measurableSet Subset.rfl
    have htu : t ⊆ f ⁻¹' (⋃ i, p i) := fun _ hx => hm (ht hx)
    rw [← inter_eq_self_of_subset_left htu, preimage_iUnion, inter_iUnion]
    refine iUnion fun i => ?_
    rcases hp i with l | ⟨hν, hρ⟩
    · exact (l.comp_inter k).piecewiseCarries
    · refine of_null (k.measurableSet_preimage (pm i))
        (measurable_restrict₂_apply (inter_subset_left.trans ht) he) ?_ ?_
      · rw [k.measure_preimage]
        exact measure_mono_null inter_subset_right hν
      · rw [image_comp, image_inter_preimage]
        exact measure_mono_null (image_mono inter_subset_right) hρ
  · intro t ht htt hμ hν
    refine of_null htt (measurable_restrict₂_apply ht he) hμ ?_
    rw [image_comp]
    exact nonpos_iff_eq_zero.mp
      ((hg.measure_image_le ((image_mono ht).trans hm.image_subset)).trans_eq hν)

theorem congr_source (h : PiecewiseCarries μ ν f s) {μ' : Measure α}
    (hμ : μ.restrict s = μ'.restrict s) :
    PiecewiseCarries μ' ν f s :=
  h.comp (((Carries.id μ h.measurableSet).congr_measure hμ rfl).piecewiseCarries) (mapsTo_id _)

theorem congr_target (h : PiecewiseCarries μ ν f s) {ν' : Measure β}
    (hu : MeasurableSet u) (hm : MapsTo f s u)
    (hν : ν.restrict u = ν'.restrict u) :
    PiecewiseCarries μ ν' f s :=
  ((Carries.id ν hu).congr_measure rfl (by rw [image_id]; exact hν)).piecewiseCarries.comp h hm

theorem preimage_null (h : PiecewiseCarries μ ν f s) (hu : ν u = 0) :
    μ (s ∩ f ⁻¹' u) = 0 := by
  obtain ⟨p, rfl, _, _, hp⟩ := h.exists_partition h.measurableSet Subset.rfl
  rw [iUnion_inter, measure_iUnion_null_iff]
  intro i
  rcases hp i with k | k
  · rw [k.measure_preimage]
    exact measure_mono_null inter_subset_right hu
  · exact measure_mono_null inter_subset_left k.1

theorem image_null_iff (h : PiecewiseCarries μ ν f s) (ht : t ⊆ s) :
    ν (f '' t) = 0 ↔ μ t = 0 :=
  ⟨fun hν => measure_mono_null (subset_inter ht (subset_preimage_image f t)) (h.preimage_null hν),
    fun hμ => nonpos_iff_eq_zero.mp ((h.measure_image_le ht).trans_eq hμ)⟩

theorem withDensity (h : PiecewiseCarries μ ν f s) {p : α → ℝ≥0∞} {q : β → ℝ≥0∞}
    (heq : ∀ x ∈ s, p x = q (f x)) :
    PiecewiseCarries (μ.withDensity p) (ν.withDensity q) f s :=
  h.transfer (fun _ ht k => (k.withDensity fun x hx => heq x (ht hx)).piecewiseCarries)
    fun _ ht hm hμ hν => of_null hm (measurable_restrict₂_apply ht h.measurable_restrict)
      (withDensity_absolutelyContinuous _ _ hμ) (withDensity_absolutelyContinuous _ _ hν)

theorem withDensity_mul {p r : α → ℝ≥0∞} {q : β → ℝ≥0∞}
    (h : PiecewiseCarries (μ.withDensity p) ν f s)
    (hp : Measurable (s.domRestrict p)) (hfin : ∀ x ∈ s, p x < ∞)
    (heq : ∀ x ∈ s, p x * q (f x) = r x) :
    PiecewiseCarries (μ.withDensity r) (ν.withDensity q) f s :=
  (h.withDensity (p := q ∘ f) (fun _ _ => rfl)).congr_source
    (restrict_withDensity_mul μ h.measurableSet hp hfin heq)

theorem smul (h : PiecewiseCarries μ ν f s) (c : ℝ≥0∞) :
    PiecewiseCarries (c • μ) (c • ν) f s := by
  simpa only [withDensity_const] using
    h.withDensity (p := fun _ => c) (q := fun _ => c) (fun _ _ => rfl)

end PiecewiseCarries

namespace Carries

theorem iUnion {ι : Type*} [Countable ι] {s : ι → Set α}
    (h : ∀ i, Carries μ ν f (s i)) (hi : InjOn f (⋃ i, s i)) :
    Carries μ ν f (⋃ i, s i) := by
  have k := PiecewiseCarries.iUnion fun i => (h i).piecewiseCarries
  refine k.carries_of_embedding (embedding_of_image k.measurableSet k.measurable_restrict hi ?_)
  intro t ht htm
  rw [← inter_eq_self_of_subset_left ht, inter_iUnion, image_iUnion]
  exact .iUnion fun i =>
    ((h i).mono (htm.inter (h i).measurableSet) inter_subset_right).measurableSet_image

theorem empty : Carries μ ν f ∅ := by
  simpa only [iUnion_of_empty] using
    (iUnion (s := fun _ : Empty => (∅ : Set α)) (μ := μ) (ν := ν) (f := f)
      (fun i => i.elim) (by rw [iUnion_of_empty]; exact injOn_empty _))

theorem of_locally [TopologicalSpace α] [SecondCountableTopology α]
    [OpensMeasurableSpace α]
    (h : ∀ x ∈ s, ∃ t ∈ 𝓝 x, Carries μ ν f (s ∩ t)) (hi : InjOn f s) :
    Carries μ ν f s := by
  obtain ⟨C, hc, p, rfl, hp⟩ := cover_of_local (P := Carries μ ν f) h
  have := hc.to_subtype
  exact iUnion hp hi

end Carries

end OAI.MathematicalPhysics.NewtonianGravity
