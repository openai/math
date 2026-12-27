module
public import OAI.NumberTheory.BirchSwinnertonDyer.TransportCore
public import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.Metrizable.Urysohn

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Set _root_.Topology Topology Filter Function TopologicalSpace
namespace BSD.Plate

variable {X Y Z P A B : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Z] [TopologicalSpace P] [TopologicalSpace A] [TopologicalSpace B]

/-- Product projection up to homeomorphism. -/
def IsProduct (p : X → Y) : Prop :=
  ∃ F : Type, ∃ _ : TopologicalSpace F, ∃ e : X ≃ₜ Y × F, ∀ x, (e x).1 = p x

/-- Locally a product projection; fiber can vary and can be empty. -/
structure IsBundle (p : X → Y) : Prop where
  continuous : Continuous p
  locally (y : Y) : ∃ s ∈ 𝓝 y, IsProduct (s.restrictPreimage p)

/-- Covering with finite fibers; empty allowed. -/
structure IsFiniteCover (p : X → Y) : Prop where
  isCoveringMap : IsCoveringMap p
  finite (y : Y) : (p ⁻¹' {y}).Finite

variable {a : P → X} {b : P → Y} {p : X → Z} {f : Y → Z}

namespace IsProduct

theorem exists_topPB (hp : IsProduct p) :
    ∃ F : Type, ∃ _ : TopologicalSpace F, ∃ u : X → F,
      TopPB p u (fun _ ↦ ()) (fun _ ↦ ()) := by
  obtain ⟨F,_,e,w⟩ := hp
  exact ⟨F,_,fun x ↦ (e x).2, TopPB.prodMk
    ((show (fun x ↦ (p x, (e x).2)) = e from funext fun x ↦ Prod.ext (w x).symm rfl) ▸
      e.isHomeomorph)⟩

theorem of_topPB (h : TopPB a b (fun _ ↦ ()) (fun _ ↦ ())) : IsProduct a :=
  ⟨Y,_,h.isHomeomorph_prodMk.homeomorph _,fun _ ↦ rfl⟩

theorem continuous (hp : IsProduct p) : Continuous p :=
  let ⟨_,_,_,h⟩ := hp.exists_topPB
  h.continuous_fst

theorem isOpenMap (hp : IsProduct p) : IsOpenMap p :=
  let ⟨_,_,_,h⟩ := hp.exists_topPB
  h.isOpenMap_fst (fun _ _ ↦ isOpen_discrete _)

theorem pull (hp : IsProduct p) (h : TopPB a b p f) : IsProduct b :=
  let ⟨_,_,_,h₂⟩ := hp.exists_topPB
  of_topPB (h.paste_horiz h₂.flip).flip

theorem restrictPreimage (hp : IsProduct p) (s : Set Z) :
    IsProduct (s.restrictPreimage p) :=
  hp.pull (.restrictPreimage hp.continuous s)

theorem _root_.OAI.NumberTheory.BirchSwinnertonDyer.IsHomeomorph.isProduct (hp : IsHomeomorph p) : IsProduct p :=
  ⟨Unit, _, (hp.homeomorph _).trans (Homeomorph.prodPUnit Z).symm, fun _ ↦ rfl⟩

theorem id : IsProduct (id : X → X) := IsHomeomorph.id.isProduct

theorem fst : IsProduct (Prod.fst : X × Y → X) := of_topPB (.prod X Y)

theorem snd : IsProduct (Prod.snd : X × Y → Y) := of_topPB (TopPB.prod X Y).flip

theorem of_subsingleton [Subsingleton Z] (p : X → Z) : IsProduct p :=
  have hp : Continuous p := continuous_iff_continuousAt.mpr fun x ↦
    ((continuous_const (y := p x)).congr (fun _ ↦ Subsingleton.elim ..)).continuousAt
  ⟨X,_, { toFun x := (p x,x)
          invFun := Prod.snd
          left_inv _ := rfl
          right_inv _ := Prod.ext (Subsingleton.elim ..) rfl
          continuous_toFun := hp.prodMk continuous_id },
  fun _ ↦ rfl⟩

theorem comp (hp : IsProduct p) (ha : IsProduct a) : IsProduct (p ∘ a) := by
  obtain ⟨F,_,e,w⟩ := hp
  obtain ⟨G,_,e',w'⟩ := ha
  exact ⟨F × G,_, (e'.trans (e.prodCongr (.refl G))).trans (.prodAssoc ..),
    fun x ↦ (w _).trans (congrArg _ (w' x))⟩

theorem prodMap {q : A → B} (hp : IsProduct p) (hq : IsProduct q) :
    IsProduct (Prod.map p q) := by
  obtain ⟨F,_,e,w⟩ := hp
  obtain ⟨G,_,e',w'⟩ := hq
  exact ⟨F × G,_, (e.prodCongr e').trans (.prodProdProdComm ..),
    fun _ ↦ Prod.ext (w _) (w' _)⟩

theorem exists_trivialization (hp : IsProduct p) (z : Z) :
    ∃ e : X ≃ₜ Z × (p ⁻¹' {z}), (∀ x, (e x).1 = p x) ∧
      ∀ x : p ⁻¹' {z}, e x = (z,x) := by
  obtain ⟨F,_,u,h⟩ := hp.exists_topPB
  let i : (p ⁻¹' {z}) ≃ₜ F :=
    ((h.flip.fiber z).trans (.setCongr (by ext; simp))).trans (Homeomorph.Set.univ F)
  exact ⟨(h.isHomeomorph_prodMk.homeomorph _).trans (.prodCongr (.refl Z) i.symm),
    fun _ ↦ rfl, fun x ↦ Prod.ext x.prop (i.symm_apply_apply x)⟩

theorem isBundle (hp : IsProduct p) : IsBundle p where
  continuous := hp.continuous
  locally _ := ⟨_, univ_mem, hp.restrictPreimage _⟩

end IsProduct

/-- If the bundle candidate trivializes over some base change, likewise over
any base change factoring through it. -/
theorem IsProduct.factor {c : A → X} {d : A → B} {g : B → Z}
    (hd : IsProduct d) (hd' : TopPB c d p g) (h : TopPB a b p f)
    {i : Y → B} (hi : Continuous i) (w : ∀ y, f y = g (i y)) : IsProduct b :=
  let ⟨_, hj, _⟩ := h.factor hd' hi w
  hd.pull hj

theorem IsProduct.factor_subset (h : TopPB a b p f)
    {s : Set Z} (hs : IsProduct (s.restrictPreimage p)) (hf : ∀ y, f y ∈ s) :
    IsProduct b :=
  hs.factor (.restrictPreimage h.continuous_right s) h
    (h.continuous_bottom.subtype_mk hf) (fun _ ↦ rfl)

theorem IsProduct.mono (hp : Continuous p) {s t : Set Z}
    (hs : IsProduct (s.restrictPreimage p)) (ht : t ⊆ s) :
    IsProduct (t.restrictPreimage p) :=
  hs.factor_subset (.restrictPreimage hp t) (fun x ↦ ht x.prop)

namespace IsBundle

theorem pull (hp : IsBundle p) (h : TopPB a b p f) : IsBundle b where
  continuous := h.continuous_snd
  locally y :=
    let ⟨_,hs,e⟩ := hp.locally (f y)
    ⟨_, h.continuous_bottom.continuousAt.preimage_mem_nhds hs,
      e.factor_subset ((TopPB.restrictPreimage h.continuous_snd _).paste_horiz h)
        (fun x ↦ x.prop)⟩

theorem restrictPreimage (hp : IsBundle p) (s : Set Z) : IsBundle (s.restrictPreimage p) :=
  hp.pull (.restrictPreimage hp.continuous s)

theorem basis (hp : IsBundle p) (z : Z) :
    (𝓝 z).HasBasis (fun s : Set Z ↦ z ∈ s ∧ IsOpen s ∧ IsProduct (s.restrictPreimage p)) id :=
  ⟨fun _ ↦ ⟨fun ht ↦
    let ⟨_,hs,e⟩ := hp.locally z
    let ⟨r,h,hr,hz⟩ := mem_nhds_iff.mp (inter_mem hs ht)
    ⟨r, ⟨hz,hr,e.mono hp.continuous (h.trans inter_subset_left)⟩, h.trans inter_subset_right⟩,
    fun ⟨_,⟨hz,hs,_⟩,h⟩ ↦ mem_of_superset (hs.mem_nhds hz) h⟩⟩

theorem locally_open (hp : IsBundle p) (z : Z) :
    ∃ s : Set Z, z ∈ s ∧ IsOpen s ∧ IsProduct (s.restrictPreimage p) :=
  let ⟨s,h,_⟩ := (hp.basis z).mem_iff.mp univ_mem
  ⟨s,h⟩

theorem «local» (hp : Continuous p)
    (h : ∀ z, ∃ s ∈ 𝓝 z, IsBundle (s.restrictPreimage p)) : IsBundle p where
  continuous := hp
  locally z := by
    obtain ⟨s,hs,e⟩ := h z
    obtain ⟨t,ht,e'⟩ := e.locally ⟨z,mem_of_mem_nhds hs⟩
    rw [nhds_subtype_eq_comap, mem_comap] at ht
    obtain ⟨u,hu,hut⟩ := ht
    refine ⟨_,inter_mem hs hu,?_⟩
    let j (x : ↥(s ∩ u)) : s := ⟨x,x.prop.1⟩
    have hj : Continuous j := continuous_subtype_val.subtype_mk _
    exact e'.factor
      ((TopPB.restrictPreimage e.continuous t).paste_horiz (.restrictPreimage hp s))
      (.restrictPreimage hp _) (hj.subtype_mk (fun x ↦ hut x.prop.2)) (fun _ ↦ rfl)

theorem isOpenMap (hp : IsBundle p) : IsOpenMap p := by
  intro t ht
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨s,hxs,hs,e⟩ := hp.locally_open (p x)
  have hopen := hs.isOpenMap_subtype_val _ (e.isOpenMap _ (ht.preimage continuous_subtype_val))
  apply mem_of_superset (hopen.mem_nhds (by
    exact ⟨_, ⟨⟨x,hxs⟩,hx,rfl⟩,rfl⟩))
  rintro _ ⟨_, ⟨u,hu,rfl⟩, rfl⟩
  exact ⟨u,hu,rfl⟩

theorem prodMap {q : A → B} (hp : IsBundle p) (hq : IsBundle q) :
    IsBundle (Prod.map p q) where
  continuous := hp.continuous.prodMap hq.continuous
  locally z := by
    obtain ⟨s,hs,e⟩ := hp.locally z.1
    obtain ⟨t,ht,e'⟩ := hq.locally z.2
    exact ⟨_, prod_mem_nhds hs ht, (e.prodMap e').pull <|
      TopPB.of_isHomeomorph (e.continuous.prodMap e'.continuous)
        (Homeomorph.Set.prod (p ⁻¹' s) (q ⁻¹' t)).isHomeomorph
        (Homeomorph.Set.prod s t).isHomeomorph (fun _ ↦ rfl)⟩

/-- Trivialization near a point with fiber coordinate normalized. -/
theorem exists_trivialization (hp : IsBundle p) (z : Z) :
    ∃ s : Set Z, z ∈ s ∧ IsOpen s ∧
    ∃ e : (p ⁻¹' s) ≃ₜ s × (p ⁻¹' {z}), (∀ x : p ⁻¹' s, ↑(e x).1 = p x) ∧
      ∀ x : (p ⁻¹' s), p x = z → ↑(e x).2 = (x : X) := by
  obtain ⟨s,hz,hs,h⟩ := hp.locally_open z
  obtain ⟨e,w,v⟩ := h.exists_trivialization ⟨z,hz⟩
  let i := (TopPB.restrictPreimage hp.continuous s).fiber ⟨z,hz⟩
  refine ⟨s,hz,hs,e.trans (.prodCongr (.refl s) i), fun x ↦ congrArg Subtype.val (w x), ?_⟩
  intro x hx
  exact congrArg (fun a ↦ (i a.2 : X)) (v ⟨x,Subtype.ext hx⟩)

theorem isCoveringMap (hp : IsBundle p) (hd : ∀ z, DiscreteTopology (p ⁻¹' {z})) :
    IsCoveringMap p := fun z ↦
  let ⟨_,hz,hs,e,w,_⟩ := hp.exists_trivialization z
  ⟨hd z, _,hz,hs,hs.preimage hp.continuous,e,w⟩

end IsBundle

theorem _root_.OAI.NumberTheory.BirchSwinnertonDyer.IsCoveringMap.isBundle (hp : IsCoveringMap p) : IsBundle p where
  continuous := hp.continuous
  locally z :=
    let ⟨_,s,hz,hs,_,e,w⟩ := hp z
    ⟨s, hs.mem_nhds hz, _,_,e,fun x ↦ Subtype.ext (w x)⟩

theorem _root_.OAI.NumberTheory.BirchSwinnertonDyer.IsCoveringMap.pull (hp : IsCoveringMap p) (h : TopPB a b p f) :
    IsCoveringMap b :=
  (hp.isBundle.pull h).isCoveringMap fun y ↦
    have := (hp (f y)).1
    (h.fiber y).symm.discreteTopology

namespace IsFiniteCover

theorem continuous (hp : IsFiniteCover p) : Continuous p := hp.isCoveringMap.continuous

theorem isBundle (hp : IsFiniteCover p) : IsBundle p := hp.isCoveringMap.isBundle

theorem pull (hp : IsFiniteCover p) (h : TopPB a b p f) : IsFiniteCover b :=
  ⟨hp.isCoveringMap.pull h, fun y ↦
    have := (hp.finite (f y)).to_subtype
    finite_coe_iff.mp (Finite.of_equiv _ (h.fiber y).symm.toEquiv)⟩

theorem restrictPreimage (hp : IsFiniteCover p) (s : Set Z) : IsFiniteCover (s.restrictPreimage p) :=
  hp.pull (.restrictPreimage hp.continuous _)

end IsFiniteCover

theorem _root_.OAI.NumberTheory.BirchSwinnertonDyer.IsHomeomorph.isFiniteCover (hp : IsHomeomorph p) : IsFiniteCover p := by
  have h(z) : Subsingleton (p ⁻¹' {z}) :=
    ⟨fun a b ↦ Subtype.ext (hp.injective (a.prop.trans b.prop.symm))⟩
  exact ⟨hp.isProduct.isBundle.isCoveringMap (fun _ ↦ inferInstance),
    fun _ ↦ finite_coe_iff.mp inferInstance⟩

namespace IsBundle

theorem openLC [OpenLC Z] (hp : IsBundle p) (h : ∀ z, OpenLC (p ⁻¹' {z})) :
    OpenLC X :=
  OpenLC.local fun x ↦
    let ⟨_,hx,hs,e,_⟩ := hp.exists_trivialization (p x)
    have := hs.openLC
    ⟨_, hx, hs.preimage hp.continuous, e.openLC⟩

theorem secondCountableTopology [SecondCountableTopology Z] (hp : IsBundle p)
    (h : ∀ z, SecondCountableTopology (p ⁻¹' {z})) : SecondCountableTopology X := by
  choose s hx hs e _ using hp.exists_trivialization
  obtain ⟨T,hT,w⟩ := isOpen_iUnion_countable s hs
  have := hT.to_subtype
  have (z : T) : SecondCountableTopology (p ⁻¹' s z) := (e z).secondCountableTopology
  exact secondCountableTopology_of_countable_cover
    (fun z : T ↦ (hs z).preimage hp.continuous)
    (by rw [← preimage_iUnion, iUnion_subtype, w,
        iUnion_eq_univ_iff.mpr (fun z ↦ ⟨z,hx z⟩), preimage_univ])

theorem regularSpace [RegularSpace Z] (hp : IsBundle p)
    (h : ∀ z, RegularSpace (p ⁻¹' {z})) : RegularSpace X := by
  apply RegularSpace.of_exists_mem_nhds_isClosed_subset
  intro x U hU
  obtain ⟨s,hx,hs,e,_⟩ := hp.exists_trivialization (p x)
  have := e.isInducing.regularSpace
  let y : p ⁻¹' s := ⟨x,hx⟩
  obtain ⟨V,hV,hc,hsub⟩ := exists_mem_nhds_isClosed_subset
    (show Subtype.val ⁻¹' U ∈ 𝓝 y from continuous_subtype_val.continuousAt.preimage_mem_nhds hU)
  obtain ⟨W,hW,rfl⟩ := isClosed_induced_iff.mp hc
  obtain ⟨t,ht,hct,hts⟩ := exists_mem_nhds_isClosed_subset (hs.mem_nhds hx)
  have hm : W ∈ 𝓝 x :=
    mem_of_superset ((hs.preimage hp.continuous).isOpenMap_subtype_val.image_mem_nhds hV)
      (image_subset_iff.mpr Subset.rfl)
  exact ⟨_, inter_mem hm (hp.continuous.continuousAt.preimage_mem_nhds ht),
    hW.inter (hct.preimage hp.continuous),
    fun z hz ↦ @hsub ⟨z, hts hz.2⟩ hz.1⟩

theorem t1Space [T1Space Z] (hp : IsBundle p)
    (h : ∀ z, T1Space (p ⁻¹' {z})) : T1Space X := by
  constructor
  intro x
  let y : p ⁻¹' {p x} := ⟨x,rfl⟩
  simpa using
    (isClosed_singleton.preimage hp.continuous).isClosedEmbedding_subtypeVal.isClosedMap
      {y} isClosed_singleton

theorem t3Space [T3Space Z] (hp : IsBundle p)
    (h : ∀ z, T3Space (p ⁻¹' {z})) : T3Space X :=
  have := hp.t1Space (fun _ ↦ inferInstance)
  have := hp.regularSpace (fun _ ↦ inferInstance)
  .mk

end IsBundle

theorem _root_.OAI.NumberTheory.BirchSwinnertonDyer.IsCoveringMap.openLC [OpenLC Z] (hp : IsCoveringMap p) : OpenLC X :=
  hp.isBundle.openLC fun z ↦
    have := (hp z).1
    inferInstance

theorem _root_.OAI.NumberTheory.BirchSwinnertonDyer.IsCoveringMap.t3Space [T3Space Z] (hp : IsCoveringMap p) : T3Space X :=
  hp.isBundle.t3Space fun z ↦
    have := (hp z).1
    inferInstance

theorem IsFiniteCover.openLC [OpenLC Z] (hp : IsFiniteCover p) : OpenLC X :=
  hp.isCoveringMap.openLC

theorem IsFiniteCover.secondCountableTopology [SecondCountableTopology Z]
    (hp : IsFiniteCover p) : SecondCountableTopology X :=
  hp.isBundle.secondCountableTopology fun z ↦
    have := (hp.isCoveringMap z).1
    have := (hp.finite z).to_subtype
    inferInstance

theorem IsFiniteCover.metrizableSpace [SecondCountableTopology Z] [T3Space Z]
    (hp : IsFiniteCover p) : MetrizableSpace X :=
  have := hp.secondCountableTopology
  have := hp.isCoveringMap.t3Space
  inferInstance

end BSD.Plate

end OAI.NumberTheory.BirchSwinnertonDyer
