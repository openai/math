module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.ChargeCore
public import OAI.NumberTheory.BirchSwinnertonDyer.Lip
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.MeasureTheory.Integral.IntegrableOn

/-! # Locality for charges

Globalizing local inequalities and constructing a charge from a plane measure.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS
open Set Filter Topology Metric
open MeasureTheory
open scoped NNReal ENNReal Real



section
variable {A : Type*} [TopologicalSpace A] [MeasurableSpace A] [BorelSpace A]
  [SecondCountableTopology A] {μ ν : Measure A} {s : Set A}

/-- Globalize a property of measurable sets. -/
lemma measurable_local (hs : MeasurableSet s) (P : Set A → Prop) (h₀ : P ∅)
    (hsum : ∀ u : ℕ → Set A, (∀ n, MeasurableSet (u n)) →
      Pairwise (Function.onFun Disjoint u) → (⋃ n, u n) = s →
      (∀ n, P (u n)) → P s)
    (h : ∀ x ∈ s, ∃ t ∈ 𝓝 x, ∀ v, MeasurableSet v → v ⊆ s → v ⊆ t → P v) : P s := by
  rcases s.eq_empty_or_nonempty with rfl | hne
  · exact h₀
  have := hne.coe_sort
  choose t ht hp using fun x : s ↦ h x x.property
  obtain ⟨i,hi⟩ := (HereditarilyLindelofSpace.isLindelof s).indexed_countable_subcover
    (fun x ↦ interior (t x)) (fun _ ↦ isOpen_interior) (fun x hx ↦
      mem_iUnion.mpr ⟨⟨x,hx⟩,mem_interior_iff_mem_nhds.mpr (ht ⟨x,hx⟩)⟩)
  let u n := s ∩ interior (t (i n))
  have hm : ∀ n, MeasurableSet (disjointed u n) :=
    MeasurableSet.disjointed fun _ ↦ hs.inter isOpen_interior.measurableSet
  apply hsum _ hm (disjoint_disjointed _)
  · rw [iUnion_disjointed]
    exact (inter_iUnion ..).symm.trans (inter_eq_left.mpr hi)

  · exact fun n ↦ hp (i n) _ (hm n)
      (fun _ hx ↦ (disjointed_subset u n hx).1)
      (fun _ hx ↦ interior_subset (disjointed_subset u n hx).2)

lemma measure_le_local (hs : MeasurableSet s)
    (h : ∀ x ∈ s, ∃ t ∈ 𝓝 x, ∀ v, MeasurableSet v → v ⊆ s → v ⊆ t → μ v ≤ ν v) :
    μ s ≤ ν s := by
  refine measurable_local hs _ (by simp) ?_ h
  intro u hu hd he hle
  rw [← he, measure_iUnion hd hu, measure_iUnion hd hu]
  exact ENNReal.tsum_le_tsum hle

lemma measure_eq_local (hs : MeasurableSet s)
    (h : ∀ x ∈ s, ∃ t ∈ 𝓝 x, ∀ v, MeasurableSet v → v ⊆ s → v ⊆ t → μ v = ν v) :
    μ s = ν s := by
  refine measurable_local hs _ (by simp) ?_ h
  intro u hu hd he heq
  rw [← he, measure_iUnion hd hu, measure_iUnion hd hu]
  exact tsum_congr heq

omit [TopologicalSpace A] [BorelSpace A] [SecondCountableTopology A] in
/-- Supremum of local measures. Handy construction for gluing. -/
lemma measure_iSup_patch {ι : Sort*} (m : ι → Measure A) (u : ι → Set A)
    (hu : ∀ i, MeasurableSet (u i))
    (h : ∀ i j t, MeasurableSet t → t ⊆ u i → t ⊆ u j → m i t = m j t)
    (i : ι) (s : Set A) (hs : MeasurableSet s) (hsi : s ⊆ u i) :
    (⨆ j, (m j).restrict (u j)) s = m i s := by
  let μ := ⨆ j, (m j).restrict (u j)
  have hle j : (m j).restrict (u j) ≤ μ := le_iSup (fun j ↦ (m j).restrict (u j)) j
  refine le_antisymm ?_ ?_
  · have hd : μ ≤ m i + μ.restrict (u i)ᶜ := by
      refine iSup_le fun j ↦ ?_
      rw [← Measure.restrict_add_restrict_compl (μ:=(m j).restrict (u j)) (hu i)]
      apply add_le_add _ (Measure.restrict_mono .rfl (hle j))
      refine Measure.le_iff.mpr fun t ht ↦ ?_
      rw [Measure.restrict_apply ht, Measure.restrict_apply (ht.inter (hu _)),
        h j i _ ((ht.inter (hu _)).inter (hu _)) inter_subset_right
          (inter_subset_left.trans inter_subset_right)]
      exact measure_mono (inter_subset_left.trans inter_subset_left)
    refine (Measure.le_iff.mp hd s hs).trans ?_
    rw [Measure.add_apply, Measure.restrict_apply hs, show s ∩ (u i)ᶜ = ∅ from sdiff_eq_empty.mpr hsi, measure_empty, add_zero]

  · have := Measure.le_iff.mp (hle i) s hs
    rwa [Measure.restrict_apply hs, inter_eq_left.mpr hsi] at this

omit [SecondCountableTopology A] in
lemma measurable_inter_preimage {B : Type*} [TopologicalSpace B]
    [MeasurableSpace B] [BorelSpace B] {f : A → B} {t : Set B}
    (hf : ContinuousOn f s) (hs : MeasurableSet s) (ht : MeasurableSet t) :
    MeasurableSet (s ∩ f ⁻¹' t) := by
  have h : MeasurableSet ((Subtype.val : s → A) ⁻¹' (f ⁻¹' t)) :=
    hf.domRestrict.measurable ht
  have := (MeasurableEmbedding.subtype_coe hs).measurableSet_image' h
  rwa [image_preimage_eq_inter_range, Subtype.range_val, inter_comm] at this
end

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [Surface X] [Surface Y]
  [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y]
  [SecondCountableTopology X] [SecondCountableTopology Y]
variable {s : Set X}

omit [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y] [SecondCountableTopology X] [SecondCountableTopology Y] in
lemma Patch.image_eq (p : Patch X Y) (hs : s ⊆ p.source) :
    p '' s = p.target ∩ p.symm ⁻¹' s := by
  ext y
  refine ⟨?_,fun h ↦ ⟨_,h.2,p.right_inv h.1⟩⟩
  rintro ⟨x,hx,rfl⟩
  exact ⟨p.map_source (hs hx),show p.symm (p x) ∈ s from (p.left_inv (hs hx)).symm ▸ hx⟩

omit [SecondCountableTopology X] [SecondCountableTopology Y] in
lemma Patch.measurable_image (p : Patch X Y) (hs : MeasurableSet s) (hp : s ⊆ p.source) :
    MeasurableSet (p '' s) := by
  rw [p.image_eq hp]
  exact measurable_inter_preimage p.symm.continuousOn p.open_target.measurableSet hs

omit [SecondCountableTopology Y] in
lemma ÉtOn.measurable_image {f : X → Y} (hf : ÉtOn f s) (hs : MeasurableSet s) :
    MeasurableSet (f '' s) := by
  refine measurable_local hs (fun t ↦ MeasurableSet (f '' t)) (by simp) ?_ ?_
  · intro u _ _ he h
    rw [← he, image_iUnion]
    exact MeasurableSet.iUnion h
  · intro x hx
    obtain ⟨p,hx,rfl⟩ := hf x hx
    exact ⟨p.source,p.source_mem_nhds hx,fun v hv _ ↦ p.measurable_image hv⟩


omit [SecondCountableTopology Y] in
lemma measure_image_local {μ : Measure X} {ν : Measure Y} (hs : MeasurableSet s)
    {f : X → Y} (hf : ÉtOn f s) (hi : InjOn f s)
    (h : ∀ x ∈ s, ∃ t ∈ 𝓝 x, ∀ v, MeasurableSet v → v ⊆ s → v ⊆ t → ν (f '' v) = μ v) :
    ν (f '' s) = μ s := by
  refine measurable_local hs (fun t ↦ ν (f '' t) = μ t) (by simp) ?_ h
  intro u hu hd he h
  have hsub n : u n ⊆ s := (subset_iUnion u n).trans he.subset
  rw [← he,image_iUnion, measure_iUnion ?_ (fun n ↦ (hf.mono (hsub n)).measurable_image (hu n)),
    measure_iUnion hd hu]
  · exact tsum_congr h
  · intro i j hij
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,e⟩
    cases hi (hsub j hy) (hsub i hx) e
    exact Set.disjoint_left.mp (hd hij) hx hy


/-- Globalize from charts. -/
lemma measurable_chart (hs : MeasurableSet s) (P : Set X → Prop) (h₀ : P ∅)
    (hsum : ∀ u : ℕ → Set X, (∀ n, MeasurableSet (u n)) →
      Pairwise (Function.onFun Disjoint u) → (⋃ n, u n) = s →
      (∀ n, P (u n)) → P s)
    (h : ∀ c : Chart X, ∀ t, MeasurableSet t → t ⊆ c.source → MapsTo c t s → P (c '' t)) : P s := by
  refine measurable_local hs P h₀ hsum fun x _ ↦ ?_
  obtain ⟨c,hx⟩ := exists_chart x
  refine ⟨_,c.target_mem_nhds hx,fun v hv hvs hvc ↦ ?_⟩
  have he : c '' (c.symm '' v) = v := by
    rw [image_image]
    exact image_congr (g:=id) (fun _ hy ↦ c.right_inv (hvc hy)) |>.trans (image_id _)
  rw [← he]
  exact h c _ (c.symm.measurable_image hv hvc)
    (image_subset_iff.mpr fun _ hy ↦ c.map_target (hvc hy))
    (mapsTo_iff_image_subset.mpr (he.subset.trans hvs))

lemma measure_le_chart {μ ν : Measure X} (hs : MeasurableSet s)
    (h : ∀ c : Chart X, ∀ t, MeasurableSet t → t ⊆ c.source → MapsTo c t s →
      μ (c '' t) ≤ ν (c '' t)) : μ s ≤ ν s := by
  refine measurable_chart hs (fun t ↦ μ t ≤ ν t) (by simp) ?_ h
  intro u hu hd he hle
  rw [← he, measure_iUnion hd hu, measure_iUnion hd hu]
  exact ENNReal.tsum_le_tsum hle


lemma measure_eq_chart {μ ν : Measure X} (hs : MeasurableSet s)
    (h : ∀ c : Chart X, ∀ t, MeasurableSet t → t ⊆ c.source → MapsTo c t s →
      μ (c '' t) = ν (c '' t)) : μ s = ν s := by
  refine measurable_chart hs (fun t ↦ μ t = ν t) (by simp) ?_ h
  intro u hu hd he hle
  rw [← he, measure_iUnion hd hu, measure_iUnion hd hu]
  exact tsum_congr hle

namespace Charge

variable {M : Type*} [PseudoMetricSpace M] (c : Charge M)

lemma ae_nice (f : X → M) : ∀ᵐ x ∂ c.mass f, NiceAt f x := c.off _

lemma ét {p : X → Y} (hp : ÉtOn p s) (hi : InjOn p s) (f : Y → M) (hs : MeasurableSet s) :
    c.mass f (p '' s) = c.mass (f ∘ p) s := by
  refine measure_image_local hs hp hi fun x hx ↦ ?_
  obtain ⟨b,hb,rfl⟩ := hp x hx
  exact ⟨_,b.source_mem_nhds hb,fun _ ht _ ↦ c.patch b f ht⟩

lemma map_restrict {p : X → Y} (hp : ÉtOn p s) (hi : InjOn p s) (f : Y → M) (hs : MeasurableSet s) :
    Measure.map p ((c.mass (f ∘ p)).restrict s) = (c.mass f).restrict (p '' s) := by
  ext t ht
  have hc := hp.holOn.continuousOn

  rw [Measure.map_apply_of_aemeasurable (hc.aemeasurable hs) ht,
    Measure.restrict_apply' hs, Measure.restrict_apply ht, inter_comm,
    ← c.ét (hp.mono inter_subset_left) (hi.mono inter_subset_left) _ (measurable_inter_preimage hc hs ht),
    image_inter_preimage,inter_comm]

lemma restrict_congr {f g : X → M} (hs : MeasurableSet s) (he : ∀ x ∈ s, f =ᶠ[𝓝 x] g) :
    (c.mass f).restrict s = (c.mass g).restrict s := by
  ext t ht
  rw [Measure.restrict_apply ht, Measure.restrict_apply ht]
  exact c.congr (ht.inter hs) fun x hx ↦ he x hx.2

lemma ext_plane {c d : Charge M} (h : ∀ f : ℂ → M, c.mass f = d.mass f) : c = d := by
  have he : ∀ (Z : Type) [TopologicalSpace Z] [Surface Z] [MeasurableSpace Z] [BorelSpace Z]
      [SecondCountableTopology Z] (f : Z → M), c.mass f = d.mass f := by
    intros
    ext s hs
    apply measure_eq_chart hs
    intro p t ht hp _
    rw [c.patch p _ ht hp,d.patch p _ ht hp,h]
  cases c; cases d
  congr
  funext
  exact he _ _


/-! ### Building from a measure on the plane -/

structure Law (m : (ℂ → M) → Measure ℂ) : Prop where
  off (f) : m f {z | NiceAt f z}ᶜ = 0
  compat (p : Chart ℂ) {f g : ℂ → M} {s : Set ℂ} (hs : MeasurableSet s)
    (hp : s ⊆ p.source) (he : ∀ z ∈ s, f =ᶠ[𝓝 z] (g ∘ p)) :
    m g (p '' s) = m f s

namespace Law

private def piece (m : (ℂ → M) → Measure ℂ) (f : X → M) (p : Chart X) : Measure X :=
  open scoped Classical in
  if h : AEMeasurable p ((m (f ∘ p)).restrict p.source) then
    Measure.mapₗ (h.mk p) ((m (f ∘ p)).restrict p.source) else 0

omit [SecondCountableTopology X] [PseudoMetricSpace M] in
private lemma piece_apply (m : (ℂ → M) → Measure ℂ) (f : X → M) (p : Chart X)
    (hs : MeasurableSet s) (hp : s ⊆ p.target) :
    piece m f p s = m (f ∘ p) (p.symm '' s) := by
  have hm : AEMeasurable p ((m (f ∘ p)).restrict p.source) :=
    p.continuousOn.aemeasurable p.open_source.measurableSet
  rw [piece, dite_eq_left hm, Measure.mapₗ_mk_apply_of_aemeasurable hm,
    Measure.map_apply_of_aemeasurable hm hs,
    Measure.restrict_apply' p.open_source.measurableSet, inter_comm,p.symm.image_eq hp]
  rfl

private def global (m : (ℂ → M) → Measure ℂ) (f : X → M) : Measure X :=
  ⨆ p : Chart X, (piece m f p).restrict p.target

variable {m : (ℂ → M) → Measure ℂ} (hm : Law m)
include hm

omit [SecondCountableTopology X] in
private lemma global_apply (f : X → M) (p : Chart X)
    (hs : MeasurableSet s) (hp : s ⊆ p.target) :
    global m f s = m (f ∘ p) (p.symm '' s) := by

  rw [← piece_apply m f p hs hp]
  refine measure_iSup_patch _ Patch.target (fun p ↦ p.open_target.measurableSet) ?_ p _ hs hp
  intro c d t ht hc hd
  rw [piece_apply m f c ht hc,piece_apply m f d ht hd]
  let q := c.trans d.symm
  have hsub : c.symm '' t ⊆ q.source := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨c.map_target (hc hx),show c (c.symm x) ∈ d.target by rw [c.right_inv (hc hx)]; exact hd hx⟩
  have he : q '' (c.symm '' t) = d.symm '' t := by
    rw [image_image]
    exact image_congr fun _ hx ↦ congrArg d.symm (c.right_inv (hc hx))
  rw [← he]
  refine (hm.compat q (c.symm.measurable_image ht hc) hsub ?_).symm
  intro z hz
  filter_upwards [q.source_mem_nhds (hsub hz)] with w hw
  exact congrArg f (d.right_inv hw.2).symm

omit [SecondCountableTopology X] in
private lemma global_chart (f : X → M) (p : Chart X) {t : Set ℂ}
    (ht : MeasurableSet t) (hp : t ⊆ p.source) :
    global m f (p '' t) = m (f ∘ p) t := by
  rw [hm.global_apply f p (p.measurable_image ht hp)
    (image_subset_iff.mpr fun _ hz ↦ p.map_source (hp hz)),image_image,
    image_congr (f:=fun x ↦ p.symm (p x)) (g:=id) (fun _ hz ↦ p.left_inv (hp hz)),image_id]

lemma exists_charge : ∃ c : Charge M, ∀ f : ℂ → M, c.mass f = m f := by
  refine ⟨⟨global m,?_,?_⟩,fun f ↦ ?_⟩
  · intro Z _ _ _ _ _ f
    refine measure_eq_chart (ν:=0) isOpen_niceAt.measurableSet.compl ?_
    intro p t ht hp h
    rw [hm.global_chart _ _ ht hp]
    refine measure_mono_null ?_ (hm.off _)
    exact fun z hz hn ↦ h hz ((p.étAt (hp hz)).niceAt_comp_iff.mp hn)
  · intro Z W _ _ _ _ _ _ _ _ _ _ p f g s hs hp he
    refine measure_image_local hs (fun x hx ↦ p.étAt (hp hx)) (p.injOn.mono hp) ?_
    intro x hx
    obtain ⟨q,hx⟩ := exists_chart x
    refine ⟨_,q.target_mem_nhds hx, fun t ht hts htq ↦ ?_⟩
    let u := q.symm '' t
    have hut : q '' u = t := by
      rw [show u = q.symm '' t from rfl, image_image]
      exact (image_congr (g:=id) fun _ hy ↦ q.right_inv (htq hy)).trans (image_id _)
    have hu : MeasurableSet u := q.symm.measurable_image ht htq
    have hum : MapsTo q u s := mapsTo_iff_image_subset.mpr (hut.subset.trans hts)
    have huq : u ⊆ q.source := image_subset_iff.mpr fun _ hy ↦ q.map_target (htq hy)
    rw [← hut,image_image,hm.global_chart f q hu huq]
    change global m g (q.trans p '' u) = _
    rw [hm.global_chart g (q.trans p) hu (fun _ hz ↦ ⟨huq hz,hp (hum hz)⟩)]
    simpa using hm.compat (Patch.refl ℂ) (g:=g ∘ (q.trans p)) (f:=f ∘ q)
      hu (subset_univ _) (fun z hz ↦ (q.continuousAt (huq hz)).eventually (he _ (hum hz)))
  · ext s hs
    change global m f s = _
    simpa using hm.global_chart f (Patch.refl ℂ) hs (subset_univ _)

end Law
end Charge
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS
