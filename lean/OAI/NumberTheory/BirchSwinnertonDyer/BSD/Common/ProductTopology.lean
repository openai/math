module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ChartTopology
public import Mathlib.Topology.Separation.Profinite

/-!
# Immersions, products and local properties in point topology
-/

@[expose] public section

noncomputable section

/-! ## Topology on points of immersions -/

namespace OAI.NumberTheory.BirchSwinnertonDyer

section

open AlgebraicGeometry CategoryTheory Topology Filter

namespace BSD.Common

open scoped Analytic

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
  [TopologicalSpace T] [IsTopologicalRing T]
  {X Y : Sch R} {f : R →+* T}
  {Z : Type} [TopologicalSpace Z]

namespace Sch

variable (u : X ⟶ Y)

namespace NatHom

section Closed

variable [IsClosedImmersion u.scheme.left]

lemma isClosed_range_app [T2Space T] (f : R →+* T) :
    IsClosed (Set.range (u.app f)) := by
  rw [← isOpen_compl_iff]
  intro Z _ y
  obtain ⟨I,hI⟩ := u.exists_ideal y
  have h : Y.plotEval f y ⁻¹' Set.range (u.app f) =
      ⋂ s : I, {z | s.val z = 0} := by
    ext z
    rw [Set.mem_preimage, plotEval, hI, Set.mem_iInter]
    exact ⟨fun h s => h s.property, fun h s hs => h ⟨s,hs⟩⟩
  rw [Set.preimage_compl, h]
  exact (isClosed_iInter (fun s => isClosed_eq s.val.continuous continuous_const)).isOpen_compl

lemma exists_plot_closed (y : Y.pt (plotRing f Z))
    (h : ∀ z, Y.plotEval f y z ∈ Set.range (u.app f)) :
    y ∈ Set.range (u.app (plotRing f Z)) :=
  u.range_app_joint y (plotEv T) (fun _ => rfl) (fun _ e => ContinuousMap.ext e) h

lemma isClosedMap_app [T2Space T] (f : R →+* T) :
    IsClosedMap (u.app f) := by
  intro A hA
  rw [← isOpen_compl_iff]
  intro Z _ y
  rw [Set.preimage_compl, isOpen_compl_iff]
  let W := Y.plotEval f y ⁻¹' Set.range (u.app f)
  obtain ⟨x,hx⟩ := u.exists_plot_closed (plotRestrict y W) fun z => by
    rw [plotEval_restrict]
    exact z.property
  have he (z : W) : u.app f (X.plotEval f x z) = Y.plotEval f y z := by
    rw [← plotEval_app, hx, plotEval_restrict]
  have hW : IsClosed W := (u.isClosed_range_app f).preimage (continuous_plotEval y)
  have h : Y.plotEval f y ⁻¹' (u.app f '' A) =
      Subtype.val '' (X.plotEval f x ⁻¹' A) := by
    ext z
    constructor
    · rintro ⟨a,ha,e⟩
      let w : W := ⟨z, a, e⟩
      exact ⟨w, show X.plotEval f x w ∈ A from
        (u.app_injective_of_mono f (e.trans (he w).symm)) ▸ ha, rfl⟩
    · rintro ⟨w,hw,rfl⟩
      exact ⟨_, hw, he w⟩
  rw [h]
  exact hW.isClosedMap_subtype_val _ (hA.preimage (continuous_plotEval x))

theorem isClosedEmbedding_app [T2Space T] (f : R →+* T) :
    IsClosedEmbedding (u.app f) :=
  .of_continuous_injective_isClosedMap (u.continuous_app f) (u.app_injective_of_mono f)
    (u.isClosedMap_app f)

variable [IsLocalRing T] [IsOpenUnits T]

lemma continuous_of_closed {x : Z → X.pt f} (h : Continuous (u.app f ∘ x)) :
    Continuous x := by
  rw [continuous_iff_continuousAt]
  intro z
  obtain ⟨U,hU,h⟩ := exists_plot_nhds h z
  obtain ⟨p,hp⟩ := h U (by rfl)
  obtain ⟨q,rfl⟩ := u.exists_plot_closed p (by rw [hp]; exact fun _ => ⟨_,rfl⟩)
  refine continuousAt_of_plot_nhds hU q (funext fun w => u.app_injective_of_mono f ?_)
  rw [← plotEval_app, hp]
  rfl

lemma isEmbedding_app_closed (f : R →+* T) : IsEmbedding (u.app f) := by
  refine ⟨⟨le_antisymm (continuous_iff_le_induced.mp (u.continuous_app f)) ?_⟩,
    u.app_injective_of_mono f⟩
  rw [← continuous_id_iff_le]
  let := TopologicalSpace.induced (u.app f) inferInstance
  exact u.continuous_of_closed continuous_induced_dom

end Closed

theorem isEmbedding_app [IsImmersion u.scheme.left] [IsLocalRing T] [IsOpenUnits T]
    (f : R →+* T) : IsEmbedding (u.app f) := by
  obtain ⟨W,v,w,hv,hw,rfl⟩ := u.exists_factorization
  exact (w.isOpenEmbedding_app f).isEmbedding.comp (v.isEmbedding_app_closed f)

end NatHom
end Sch

namespace GS.NatHom

variable {G H : GS R} (u : G ⟶ H)

theorem isClosedEmbedding_app [h : IsClosedImmersion u.scheme.left] [T2Space T]
    (f : R →+* T) : IsClosedEmbedding (u.app f) := by
  have : IsClosedImmersion u.space.scheme.left := h
  exact u.space.isClosedEmbedding_app f

theorem isEmbedding_app [h : IsImmersion u.scheme.left] [IsLocalRing T] [IsOpenUnits T]
    (f : R →+* T) : IsEmbedding (u.app f) := by
  have : IsImmersion u.space.scheme.left := h
  exact u.space.isEmbedding_app f

end GS.NatHom
end BSD.Common

end

/-! ## Products and separation for point topologies -/

section

open AlgebraicGeometry CategoryTheory Topology Filter

namespace BSD.Common

open scoped Analytic

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
  [TopologicalSpace T] [IsTopologicalRing T]
  {X Y : Sch R} {f : R →+* T}
  {Z : Type} [TopologicalSpace Z]

variable [IsLocalRing T] [IsOpenUnits T]

namespace Sch

lemma continuous_prodMk {x : Z → X.pt f} {y : Z → Y.pt f}
    (hx : Continuous x) (hy : Continuous y) :
    Continuous (Y := (X.prod Y).pt f) (fun z => (x z,y z)) := by
  rw [continuous_iff_continuousAt]
  intro z
  obtain ⟨U,hU,h⟩ := exists_plot_nhds hx z
  obtain ⟨V,hV,k⟩ := exists_plot_nhds hy z
  obtain ⟨p,hp⟩ := h (U ∩ V) Set.inter_subset_left
  obtain ⟨q,hq⟩ := k (U ∩ V) Set.inter_subset_right
  exact continuousAt_of_plot_nhds (inter_mem hU hV) (p,q)
    (funext fun w => Prod.ext (congrFun hp w) (congrFun hq w))


@[instance_reducible]
def prodHomeo (X Y : Sch R) (f : R →+* T) :
    (X.prod Y).pt f ≃ₜ (X.pt f × Y.pt f) where
  toEquiv := Equiv.refl _
  continuous_toFun := ((prodFst X Y).continuous_app f).prodMk ((prodSnd X Y).continuous_app f)
  continuous_invFun := continuous_prodMk continuous_fst continuous_snd

lemma prodHomeo_apply (z : (X.prod Y).pt f) :
    prodHomeo X Y f z = (z.1, z.2) := rfl

variable {ι : Type} [Finite ι]

lemma continuous_piMk {X : ι → Sch R} {x : ∀ i, Z → (X i).pt f} (hx : ∀ i, Continuous (x i)) :
    Continuous (Y := (pi X).pt f) (fun z i => x i z) := by
  rw [continuous_iff_continuousAt]
  intro z
  choose U hU h using fun i => exists_plot_nhds (hx i) z
  choose p hp using fun i => h i (⋂ i, U i) (Set.iInter_subset U i)
  exact continuousAt_of_plot_nhds (iInter_mem.mpr hU) p (funext fun w =>
    funext fun i => congrFun (hp i) w)

@[instance_reducible]
def piHomeo (X : ι → Sch R) (f : R →+* T) :
    (pi X).pt f ≃ₜ (∀ i, (X i).pt f) where
  toEquiv := Equiv.refl _
  continuous_toFun := continuous_pi fun i => (piπ X i).continuous_app f
  continuous_invFun := continuous_piMk continuous_apply

lemma piHomeo_apply {X : ι → Sch R} (z : (pi X).pt f) (i : ι) :
    piHomeo X f z i = z i := rfl

namespace PtPullback

variable {P W : Sch R} {p : P ⟶ X} {q : P ⟶ Y} {u : X ⟶ W} {v : Y ⟶ W}

lemma isEmbedding (h : PtPullback p q u v) (f : R →+* T) :
    IsEmbedding (fun z => (p.app f z, q.app f z)) := by
  have := h.isImmersion_prodLift
  exact (prodHomeo X Y f).isEmbedding.comp ((prodLift p q).isEmbedding_app f)

lemma tendsto_iff (h : PtPullback p q u v) {Z : Type*} {g : Z → P.pt f} {l : Filter Z} {z : P.pt f} :
    Tendsto g l (𝓝 z) ↔ Tendsto (p.app f ∘ g) l (𝓝 (p.app f z)) ∧
      Tendsto (q.app f ∘ g) l (𝓝 (q.app f z)) := by
  rw [(h.isEmbedding f).tendsto_nhds_iff]
  exact ⟨fun k => ⟨k.fst_nhds,k.snd_nhds⟩, fun k => k.1.prodMk_nhds k.2⟩

lemma continuous_iff (h : PtPullback p q u v)
    {Z : Type*} [TopologicalSpace Z] {g : Z → P.pt f} :
    Continuous g ↔ Continuous (p.app f ∘ g) ∧ Continuous (q.app f ∘ g) := by
  rw [(h.isEmbedding f).continuous_iff]
  exact ⟨fun k => ⟨k.fst,k.snd⟩, fun k => k.1.prodMk k.2⟩

@[instance_reducible]
def homeo (h : PtPullback p q u v) (f : R →+* T) : P.pt f ≃ₜ FiberPair u v f :=
  (h.equiv f).toHomeomorphOfIsInducing
    (IsEmbedding.subtypeVal.of_comp_iff.mp (h.isEmbedding f)).isInducing

lemma homeo_apply (h : PtPullback p q u v) (z : P.pt f) :
    (h.homeo f z).val = (p.app f z, q.app f z) := rfl

end PtPullback

theorem t2Space_pt (X : Sch R) [IsSeparated X.scheme.hom] [T2Space T] (f : R →+* T) :
    T2Space (X.pt f) := by
  rw [t2_iff_isClosed_diagonal, ← Set.range_diag]
  have := X.diagonal_isClosedImmersion
  exact ((prodHomeo X X f).isClosedEmbedding.comp
    (X.diagonal.isClosedEmbedding_app f)).isClosed_range

end Sch

namespace GS

@[instance_reducible]
def prodHomeo (G H : GS R) (f : R →+* T) :
    (G.prod H).pt f ≃ₜ (G.pt f × H.pt f) :=
  Sch.prodHomeo G.space H.space f

@[instance_reducible]
def piHomeo {ι : Type} [Finite ι] (G : ι → GS R) (f : R →+* T) :
    (pi G).pt f ≃ₜ (∀ i, (G i).pt f) :=
  Sch.piHomeo (fun i => (G i).space) f

end GS
end BSD.Common

end

/-! ## Local properties of point spaces -/

section

open AlgebraicGeometry Topology Filter TopologicalSpace

namespace BSD.Common.Sch

open scoped Analytic

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
  [TopologicalSpace T] [IsTopologicalRing T] [T2Space T]
  (X : Sch R) (a : R →+* S) (f : R →+* T)


theorem t2_spec : T2Space ((spec a).pt f) :=
  isEmbedding_spec.t2Space

theorem compact_spec [CompactSpace T] : CompactSpace ((spec a).pt f) :=
  isClosedEmbedding_spec.compactSpace

variable {a}

theorem locallyCompact_spec [LocallyCompactSpace T] (ha : a.FiniteType) :
    LocallyCompactSpace ((spec a).pt f) := by
  obtain ⟨_,_,h⟩ := exists_isClosedEmbedding_spec ha f
  exact h.locallyCompactSpace

theorem sigmaCompact_spec [SigmaCompactSpace T] (ha : a.FiniteType) :
    SigmaCompactSpace ((spec a).pt f) := by
  obtain ⟨_,_,h⟩ := exists_isClosedEmbedding_spec ha f
  exact h.sigmaCompactSpace

theorem secondCountable_spec [SecondCountableTopology T] (ha : a.FiniteType) :
    SecondCountableTopology ((spec a).pt f) := by
  obtain ⟨_,_,h⟩ := exists_isClosedEmbedding_spec ha f
  exact h.isEmbedding.secondCountableTopology

variable (a)

omit [T2Space T] in
theorem totallyDisconnected_spec [TotallyDisconnectedSpace T] :
    TotallyDisconnectedSpace ((spec a).pt f) :=
  isEmbedding_spec.isTotallyDisconnected_range.mp
    (isTotallyDisconnected_of_totallyDisconnectedSpace _)

variable [IsLocalRing T] [IsOpenUnits T]

omit [T2Space T] in
theorem IsAtlas.isOpenQuotientMap {ι : Type*} {X : Sch R} {c : ι → X.AffChart} (h : IsAtlas c) :
    IsOpenQuotientMap (fun z : Σ i, (spec (c i).a).pt f => (c z.1).hom.app f z.2) where
  surjective x := by
    obtain ⟨i,hi⟩ := h.exists_contains x
    obtain ⟨y,rfl⟩ := ((c i).contains_iff_range _).mp hi
    exact ⟨⟨i,y⟩,rfl⟩
  continuous := continuous_sigma_iff.mpr (fun i => ((c i).isOpenEmbedding f).continuous)
  isOpenMap := isOpenMap_sigma.mpr (fun i => ((c i).isOpenEmbedding f).isOpenMap)

theorem locallyCompact_pt [LocallyCompactSpace T] [LocallyOfFiniteType X.scheme.hom] :
    LocallyCompactSpace (X.pt f) := by
  refine ⟨fun x U hU => ?_⟩
  obtain ⟨c,hc⟩ := X.exists_affChart_contains x
  obtain ⟨y,rfl⟩ := (c.contains_iff_range _).mp hc
  have := locallyCompact_spec f c.finiteType
  have h := c.isOpenEmbedding f
  obtain ⟨K,hK,hKU,hc⟩ := local_compact_nhds (h.continuous.continuousAt hU)
  exact ⟨_, h.isOpenMap.image_mem_nhds hK, Set.image_subset_iff.mpr hKU, hc.image h.continuous⟩

theorem compactSpace_pt [CompactSpace T] [QuasiCompact X.scheme.hom] :
    CompactSpace (X.pt f) := by
  obtain ⟨ι,_,c,h⟩ := X.exists_finite_atlas
  have (i : ι) := compact_spec (c i).a f
  exact (h.isOpenQuotientMap f).surjective.compactSpace (h.isOpenQuotientMap f).continuous

theorem sigmaCompact_pt [SigmaCompactSpace T] [QuasiCompact X.scheme.hom]
    [LocallyOfFiniteType X.scheme.hom] : SigmaCompactSpace (X.pt f) := by
  obtain ⟨ι,_,c,h⟩ := X.exists_finite_atlas
  have (i : ι) := sigmaCompact_spec f (c i).finiteType
  rw [← isSigmaCompact_univ_iff, ← (h.isOpenQuotientMap f).surjective.range_eq]
  exact isSigmaCompact_range (h.isOpenQuotientMap f).continuous

theorem secondCountable_pt [SecondCountableTopology T] [QuasiCompact X.scheme.hom]
    [LocallyOfFiniteType X.scheme.hom] : SecondCountableTopology (X.pt f) := by
  obtain ⟨ι,_,c,h⟩ := X.exists_finite_atlas
  have (i : ι) := secondCountable_spec f (c i).finiteType
  exact (h.isOpenQuotientMap f).secondCountableTopology

theorem t1Space_pt : T1Space (X.pt f) := by
  rw [t1Space_iff_exists_open]
  intro x y h
  obtain ⟨c,hc⟩ := X.exists_affChart_contains x
  obtain ⟨a,rfl⟩ := (c.contains_iff_range _).mp hc
  have := t2_spec c.a f
  by_cases hy : y ∈ Set.range (c.hom.app f)
  · obtain ⟨b,rfl⟩ := hy
    exact ⟨_, (c.isOpenEmbedding f).isOpenMap _ isOpen_compl_singleton,
      ⟨a, fun hab => h (congrArg (c.hom.app f) hab), rfl⟩,
      by rintro ⟨z,hz,e⟩; exact hz ((c.isOpenEmbedding f).injective e)⟩
  · exact ⟨_, (c.isOpenEmbedding f).isOpen_range, ⟨a,rfl⟩, hy⟩

theorem totallyDisconnected_pt [T2Space (X.pt f)] [LocallyCompactSpace T]
    [TotallyDisconnectedSpace T] [LocallyOfFiniteType X.scheme.hom] :
    TotallyDisconnectedSpace (X.pt f) := by
  suffices TotallySeparatedSpace (X.pt f) by infer_instance
  refine totallySeparatedSpace_of_t0_of_basis_clopen
    (isTopologicalBasis_of_isOpen_of_nhds (fun _ hu => hu.2) ?_)
  intro x U hx ho
  obtain ⟨c,hc⟩ := X.exists_affChart_contains x
  obtain ⟨y,rfl⟩ := (c.contains_iff_range _).mp hc
  have := locallyCompact_spec f c.finiteType
  have := t2_spec c.a f
  have := totallyDisconnected_spec c.a f
  have h := c.isOpenEmbedding f
  obtain ⟨K,hK,hKU,hc⟩ := local_compact_nhds (h.continuous.continuousAt (ho.mem_nhds hx))
  obtain ⟨V,hV,hy,hVK⟩ := loc_compact_Haus_tot_disc_of_zero_dim.mem_nhds_iff.mp hK
  exact ⟨_, ⟨((hc.of_isClosed_subset hV.1 hVK).image h.continuous).isClosed, h.isOpenMap _ hV.2⟩,
    ⟨y,hy,rfl⟩, Set.image_subset_iff.mpr (hVK.trans hKU)⟩

end BSD.Common.Sch

end

end OAI.NumberTheory.BirchSwinnertonDyer
