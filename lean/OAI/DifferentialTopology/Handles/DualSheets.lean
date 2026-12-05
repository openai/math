module

public import OAI.DifferentialTopology.Handles.SphereChartSigns
public import OAI.DifferentialTopology.Handles.MiddleReduction
public import OAI.DifferentialTopology.Handles.OrientSheets
public import OAI.DifferentialTopology.Handles.TransportTests

namespace OAI

@[expose] public section

/-! The two systems of sheets in the middle. -/

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
open GeometricTopology.SmoothEmbedding
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

variable {M : Type}
 [TopologicalSpace M] [SmoothRetract M] [CompactSpace M]

variable {I : Type} [Finite I] {l p : FramedTwoSpheres I M}
   {d : M → twoSphere} {i : I} {x : M} {P : Set M}

structure DualExteriors (l p : FramedTwoSpheres I M) : Prop where
  dimension : HasDimension M 4
  leftAdmissible : AdmissibleAttachingMaps l
  rightAdmissible : AdmissibleAttachingMaps p
  finiteIntersection : (coreImages l ∩ coreImages p).Finite

omit [CompactSpace M] in
lemma AlgebraicallyDual.dualExteriors_of_algebraicallyDual [DecidableEq I]
    {D : I → M → twoSphere} (a : AlgebraicallyDual l p D) : DualExteriors l p := by
 obtain ⟨N, _, _, _, _, _, t⟩ := a.exists_intersectionPairing
 exact ⟨a.dimension, a.leftAdmissible, a.rightAdmissible, (finite_range _).subset t.exhaustive⟩

def puncturedCore (l p : FramedTwoSpheres I M) (i : I) : Set M :=
    range (coreSphere l i) ∩ openExterior p

omit [CompactSpace M] [Finite I] in
lemma DualExteriors.swap (w : DualExteriors l p) : DualExteriors p l :=
 ⟨w.dimension, w.rightAdmissible, w.leftAdmissible, inter_comm _ _ ▸ w.finiteIntersection⟩

omit [CompactSpace M] [Finite I] in
lemma DualExteriors.isConnected_puncturedCore (w : DualExteriors l p) (i : I) : IsConnected
    (puncturedCore l p i) := by
 let f := coreSphere l i
 let A := f ⁻¹' (coreImages l ∩ coreImages p)
 have e : puncturedCore l p i = f '' (univ\A) := by
   ext x
   refine ⟨fun h =>?_,?_⟩
   · obtain ⟨⟨y, rfl⟩, v⟩ := h
     exact ⟨y, ⟨trivial, fun m => v m.2⟩, rfl⟩
   rintro ⟨y, u, rfl⟩
   exact ⟨mem_range_self _, fun h => u.2 ⟨mem_coreImages l i y, h⟩⟩

 rw[e]
 have a : CountablyParametrized 0 A := (w.finiteIntersection.preimage ((w.leftAdmissible.core_embeddingOn i).injOn.mono (subset_univ _))).countable.countablyParametrized
 have := unitEuclideanSphere_ne (n := 3) (by decide)
 exact ((a.isPathConnected_complement (height_euclideanSphere 3) (by decide) isOpen_univ
    (fill_euclideanSphere (n := 1) (m := 3) (by decide)).isPathConnected.isConnected).image'
    ((w.leftAdmissible.core_embeddingOn i).cont.mono (subset_univ _))).isConnected

omit [CompactSpace M] in
lemma DualExteriors.isPathConnected_commonExterior [Nonempty M] (w : DualExteriors l p)
    (a : SphereExtensionProperty M 1) : IsPathConnected (CommonExterior l p) := by
 simpa [CommonExterior, openExterior, sdiff_eq] using
  (w.leftAdmissible.parametrizedDimension.union w.rightAdmissible.parametrizedDimension).isPathConnected_complement w.dimension (by decide) isOpen_univ a.isPathConnected.isConnected

omit [CompactSpace M] in
lemma DualExteriors.isOpen_commonExterior (w : DualExteriors l p) : IsOpen (CommonExterior l p) :=
 w.leftAdmissible.isOpen_openExterior.inter w.rightAdmissible.isOpen_openExterior

omit [TopologicalSpace M] [SmoothRetract M] [CompactSpace M] [Finite I] in
lemma puncturedCore_union (l p : FramedTwoSpheres I M) :
    openExterior p \ CommonExterior l p = ⋃i, puncturedCore l p i := by
 simp only[CommonExterior, openExterior, puncturedCore,←iUnion_inter, coreImages]
 grind

omit [TopologicalSpace M] [SmoothRetract M] [CompactSpace M] [Finite I] in
lemma mem_exterior_diff (s : x ∈ puncturedCore l p i) : x ∈ openExterior p \ CommonExterior l p :=
 by rw[puncturedCore_union]; exact mem_iUnion.mpr ⟨i, s⟩

omit [CompactSpace M] in
lemma DualExteriors.normalCollapse_definingSubmersion (w : DualExteriors l p)
    (h : NormalCollapse l i d) (v : x ∈ puncturedCore l p i) :
 DefiningSubmersion (CommonExterior l p) (stereographicCoords ∘ d) x := by
 obtain ⟨⟨y, rfl⟩, j⟩ := v
 obtain ⟨m, n⟩ := h.submersion_at_core w.leftAdmissible y
 have b : d (l i (y, 0)) = north := h.core_maps_to_north y
 have a : LocalDiffeoAt stereographicCoords (d (l i (y, 0))) := by rw[b]; exact localDiffeoAt_stereographicCoords north_ne_south
 refine ⟨m.thenComp a.smoothAt, SurjectiveDifferential.join m a.smoothAt n a.surjectiveDifferential,
    Eq.trans (congr_arg stereographicCoords b) stereographicCoords_north,?_⟩
 filter_upwards[w.rightAdmissible.isOpen_openExterior.mem_nhds j,
   (show ContinuousAt d (coreSphere l i y) from m.continuousAt).eventually
      (eventually_ne_nhds (show d (coreSphere l i y) ≠ south from
       ne_of_eq_of_ne b north_ne_south)),
    w.leftAdmissible.relativeChartCondition i y univ univ_mem] with z in_p ne h'
 rw [image_univ] at h'
 rw [CommonExterior, mem_inter_iff, and_iff_left in_p, openExterior, notMem_compl_iff, comp_apply]
 have e : stereographicCoords (d z) = 0 ↔ d z = north :=
  ⟨fun h => by rw [←sphereParam_stereographicCoords ne, h, sphereParam_zero], fun h => by rw[h, stereographicCoords_north]⟩
 rw[e, h.polePreimage]
 exact ⟨h', fun t => mem_iUnion.mpr ⟨i, t⟩⟩

omit [CompactSpace M] in
lemma DualExteriors.exists_definingSubmersion (w : DualExteriors l p)
  (v : x ∈ openExterior p \ CommonExterior l p) :∃ μ, DefiningSubmersion (CommonExterior l p) μ x := by
 rw [puncturedCore_union] at v
 obtain ⟨i, h⟩ := mem_iUnion.mp v
 obtain ⟨_, a⟩ := w.leftAdmissible.exists_normalCollapse i
 exact ⟨_, w.normalCollapse_definingSubmersion a h⟩

omit [CompactSpace M] in
lemma DualExteriors.hasProductPatch (w : DualExteriors l p)
  (v : x ∈ openExterior p \ CommonExterior l p) : HasProductPatch (CommonExterior l p) x :=
 let ⟨_, m⟩ := w.exists_definingSubmersion v
 let ⟨_, _, _, _, u, r⟩ := m.exists_patchInverse (w.dimension _)
 ⟨_, u, r.productPatch⟩

omit [CompactSpace M] in
lemma DualExteriors.thinDifference (w : DualExteriors l p) (q : (coreImages l ∩ P).Finite) :
 ThinDifference (CommonExterior l p) (openExterior p) (openExterior p \ P) :=
 ⟨w.isOpen_commonExterior, w.rightAdmissible.isOpen_openExterior, inter_subset_right, fun _ i _ => w.exists_definingSubmersion i, 0,
   show CountablyParametrized 0 _ from q.countable.countablyParametrized.subset (by simp only [CommonExterior, openExterior]; grind),
   fun x _ => by rw[w.dimension]; decide⟩

omit [CompactSpace M] in
lemma DualExteriors.coveredByPatches (w : DualExteriors l p) (q : (coreImages l ∩ P).Finite)
    (p_ : IsClosed P) :
 CoveredByPatches (CommonExterior l p) (openExterior p) (openExterior p \ P) :=
 .of_complement_chart (w.thinDifference q) (w.rightAdmissible.isOpen_openExterior.sdiff p_) fun _ i _ => w.hasProductPatch i

variable {X : Type}[TopologicalSpace X] {V : Set X}
lemma inessential_iff_fill : InessentialIn V V ↔ SphereExtensionProperty ↥V 2 := by
 constructor
 · classical
   intro h; apply InessentialIn.fill
   intro G _ J j f m l
   let k : X → V := Function.extend Subtype.val id (fun _ => f 0)
   have q (x :↥V) : k x.val = x := Subtype.val_injective.extend_apply ..
   have u : ContinuousOn k V := (IsEmbedding.subtypeVal.continuousOn_iff).mpr
     (continuousOn_id.congr fun x s => congr_arg Subtype.val (q ⟨x, s⟩))
   have t := h _ (j.pullback u (mapsTo_univ _ _))
      (m.comp continuous_subtype_val.continuousOn (fun a _ => a.prop)) (congr_arg Subtype.val l)
   exact Eq.trans (congr_arg J (funext fun x => (q (f x)).symm)) t
 intro h G _ J j f m l
 exact h.trivialForAllTransports (m.continuous.subtype_mk m.mapsInto) (Subtype.ext l) _
   (j.pullback continuous_subtype_val.continuousOn (fun z _ => z.prop))

variable {G : Type}[Group G] {H : (timeParameter → M) → G}
omit [CompactSpace M] in
lemma DualExteriors.inessential (w : DualExteriors l p)
    (g : SphereExtensionProperty ↥(openExterior p) 2)
   (h : IsPathTransport (CommonExterior l p) H)
   (z :∀ i,∃ x ∈ puncturedCore l p i, LocallyTrivialHolonomy (CommonExterior l p) H x) : TrivialHolonomyOn H (CommonExterior l p) := by
 refine trivialHolonomyOn_of_local_meridians h (w.thinDifference (P :=∅) (by simp)) (inessential_iff_fill.mpr g) fun x t _ =>?_
 rw[puncturedCore_union] at t
 obtain ⟨i, r⟩ := mem_iUnion.mp t
 obtain ⟨y, a, d⟩ := z i

 exact locallyTrivialHolonomy_along (w.isConnected_puncturedCore i).isPreconnected
    (fun _ m => ⟨w.hasProductPatch (mem_exterior_diff m), (mem_exterior_diff m).2⟩) h a d _ r

end DifferentialTopology.Handles

end

end

end OAI
