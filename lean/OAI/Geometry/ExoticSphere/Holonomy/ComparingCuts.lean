import OAI.CategoryTheory.DG.FullyFaithfulCocones
import OAI.Geometry.ExoticSphere.Holonomy.HeightSlices
import OAI.Geometry.ExoticSphere.Holonomy.ReflectedContexts
import OAI.Geometry.Skein.CollaredCut.SpatialExcision

/-!
Identify the cut diagram with the diagram of height levels by comparing the images of their
placements.
-/

/-! Compare two diagrams with closure at the same `Skein.SpatialAlgebra` point, one factoring
through the other with the same leg images. -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Holonomy
open OAI.CategoryTheory.DG _root_.CategoryTheory Category Functor OAI.CategoryTheory.DG.DGCat

open Skein.SpatialAlgebra Set Skein.EnhancedSewing

variable {h : PhaseMode}

private lemma subimage
    {P : Topology.Prism} {ι κ : Type}
    {a : κ → Color (allSignatures h) P} {b : ι → Color (allSignatures h) P}
    {c : Color (allSignatures h) P}
    [Finite ι] (z : Operation b c)
    (w : ∀ i, Operation a (b i)) (d : DisjointUses w)
    {i} (hi : i ∈ z.used) (p : P) (x) :
    (z.placement p hi).f x ∈ (z.sub w d).supportRegion p ↔ x ∈ (w i).supportRegion p := by
  constructor
  · intro hx
    obtain ⟨⟨j, ⟨i', hi'⟩, hj⟩, y, e⟩ := mem_iUnion.mp hx
    erw [z.e_sub w d hi' hj] at e
    have : i = i' := z.same_slot hi hi' (mem_range_self x) ⟨_, e⟩
    subst i'
    exact (w i).supportRegion_range hj p ⟨y, (z.placement p hi).inj e⟩
  · intro hx
    obtain ⟨⟨j, hj⟩, y, rfl⟩ := mem_iUnion.mp hx
    apply (z.sub w d).supportRegion_range (i := j) ⟨⟨i, hi⟩, hj⟩
    rw [z.e_sub w d hi hj]
    exact ⟨y, rfl⟩

variable {x y z : ActiveCat (Index (allSignatures h))}

open Skein.SpatialAlgebra.Index

lemma field_comp_at_slot (f : x ⟶ y) (g : y ⟶ z)
    {i j} (hi : i ∈ (operations g.underlying j).used)
    (p : z.underlying.cell) (u) :
    ((operations g.underlying j).placement p hi).f u ∈
      (operations (f ≫ g).underlying j).supportRegion p ↔
      u ∈ (operations f.underlying i).supportRegion (g.underlying.base.unop p) :=
  subimage (operations g.underlying j) (fun k => (operations f.underlying k).pull
      g.underlying.base.unop)
    (disjointUses f.underlying) hi p u

lemma covers_of_field_eq (n : ObjectTuple x.underlying) (f : x ⟶ y) (g : y ⟶ z)
    (p : z.underlying.cell)
    (e : ∀ j, (operations (f ≫ g).underlying j).supportRegion p =
        (operations g.underlying j).supportRegion p) :
    Covers f.underlying (g.underlying.base.unop p) where
  occupied i := ⟨(n i).get _⟩
  total i u := by
    obtain ⟨j, hi⟩ := (active_iff g.underlying).mp g.active i
    have b : u ∈ (operations f.underlying i).supportRegion (g.underlying.base.unop p) := by
      rw [← field_comp_at_slot f g hi, e]
      exact (operations g.underlying j).supportRegion_range hi p (mem_range_self _)
    exact mem_iUnion.mp b

variable {I : Type} [SmallCategory I]
    {X Y : I ⥤ ActiveCat (Index (allSignatures h))}
    {F : GlobalDiagram h}
    [CofCategory DGCat]

theorem fullyFaithfulHocolim_of_cover
    (c : CoverGeneratedLocal F)
    (s : X ⟶ (const _).obj x)
    (t : Y ⟶ (const _).obj z)
    (k : x ⟶ z) (good : QuasiFullyFaithful (F.activeCat.map k))
    (n : ∀ i, ObjectTuple (X.obj i).underlying)
    (conn : ∀ i j, ConnectedSpace ((X.obj i).underlying.colors j).chamber.inside.X)
    (iso : ∀ i, IsIso (t.app i).underlying.base)
    (fields : ∀ i j (p : z.underlying.cell), (operations (s.app i ≫ k).underlying j).supportRegion
        p =
      (operations (t.app i).underlying j).supportRegion p)
    (sample : ∀ i, actOnObjects (s.app i ≫ k).underlying (n i) ∈
        range (actOnObjects (t.app i).underlying))
    (hc : FullyFaithfulHocolim (whiskerPoint t F.activeCat)) :
    FullyFaithfulHocolim (whiskerPoint s F.activeCat) := by
  choose a e using fun i =>
    (ReflectedTrace.factors_iff (n i) (conn i) (t.app i) (s.app i ≫ k)).mpr
      ⟨fun j p => (fields i j p).le, sample i⟩
  let f : X ⟶ Y := {
    app := a
    naturality i j g := by
      apply ReflectedTrace.cancel (n i) (fun _ => (conn i _).toNonempty) (t.app j)
      erw [assoc, assoc, e, t.naturality g, const_obj_map, comp_id, e,
        ← assoc, s.naturality g, const_obj_map, comp_id]
  }
  refine (FullyFaithfulHocolim.transfer (whiskerRight f F.activeCat) (F.activeCat.map k) ?_ ?_
      good).mpr hc

  · intro i
    change F.activeCat.map _ ≫ _ = F.activeCat.map (a i) ≫ F.activeCat.map _
    rw [← F.activeCat.map_comp, ← F.activeCat.map_comp, e]
  · intro i
    exact (c (a i).active
      (covers_of_field_eq (n i) (a i) (t.app i) z.underlying.cell.point (by rw [e]; exact fun _ => fields ..))).morita

end Holonomy

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Holonomy
open OAI.CategoryTheory.DG _root_.CategoryTheory Category Functor OAI.CategoryTheory.DG.DGCat

open Manifold.Gluing Manifold.Cutting
open Skein.SpatialAlgebra Skein.SpatialAlgebra.Index Skein.EnhancedSewing Skein.PhasedTangle
  Skein.FramedFamily
open Skein.CollaredCut HeightCuts
open Set Function

variable {h : PhaseMode} {A : Atlas} {l : A.withDisk.Label}

structure HeightCutModel (B : HeightCuts A l) (G : CutCollar h) where
  place : Manifold.Collars.OrientedEmbedding (total (A.withDisk.productChart l).surface) G.z.piece.inside
  onto : Surjective place.f
  cuts (r : CutScale) (x) :
    place.f x ∈ G.cutLocus r ↔
      ∃ i, B.decomposition.height x.2 = (B.mark (r.height i)).val
  clear : DecoratedTangle G.Signature
  zero_input : clear.field = 0

abbrev activeCylinderFunctor (A : Atlas) (h : PhaseMode) :
    ActiveContexts A.withDisk ⥤ ActiveCat (Index (allSignatures h)) :=
  AtlasContexts.cylinder_strictOnSlots.preservesSlots.toPreservesCuts.activeCat

private lemma channel_field (h : PhaseMode) (B : HeightCuts A l)
    (r : CutScale) (p : Topology.Prism.unit) (x : (total (A.withDisk.productChart l).surface).X) :
    (A.withDisk.productChart l).chart.f x ∈
      (operations ((activeCylinderFunctor A h).map (B.patchInclusion.app r)).underlying
          (0 : Fin 1)).supportRegion p ↔
    ∀ i, B.decomposition.height x.2 ≠ (B.mark (r.height i)).val := by
  rw [← B.patchInclusion_base r p]
  constructor
  · intro h'
    obtain ⟨i, hi⟩ := mem_iUnion.mp h'
    exact ⟨i.val,
      (im_into _ _ ((atlasContextsEmbeddingFamily (B.patchInclusion.app r) i.val).embedding p) x.1 x.2).mp hi⟩
  · rintro ⟨i, hi⟩
    exact mem_iUnion.mpr ⟨⟨i, hits_surfaceContext (B.patchInclusion.app r) i⟩,
      (im_into _ _ ((atlasContextsEmbeddingFamily (B.patchInclusion.app r) i).embedding p) x.1 x.2).mpr hi⟩

lemma connected_cylinderInterior {F : ProductChart} (p : PathConnectedSpace F.surface.X) :
    ConnectedSpace F.cylinder.inside.X :=
  let _ : ConnectedSpace (total F.surface).X :=
    inferInstanceAs (ConnectedSpace (Circle × F.surface.X))
  F.surjective.connectedSpace F.chart.embedding.continuous

namespace HeightCutModel

variable {B : HeightCuts A l} {G : CutCollar h}
    (s : HeightCutModel B G)

private def through := (A.withDisk.productChart l).rev.comp s.place

private lemma through_frame (x) :
    s.through.f ((A.withDisk.productChart l).chart.f x) = s.place.f x :=
  congrArg _ ((A.withDisk.productChart l).rev_frame x)

private def constantField :
    InsertionSample (fun _ : (univ : Set (Fin 1)) => site
        (nil h (A.withDisk.productChart l).cylinder))
      G.Signature where
  placements _ := s.through
  disjoint_ranges _ _ ne := (ne (Subsingleton.elim ..)).elim
  inputs _ := decoratedTangle emptyTangle
  output := s.clear
  frame _ := by
    have e : s.clear.tangle.w = 0 := congrArg Field.frame s.zero_input
    rw [e]
    rfl

private def surfaceOperation :
    Operation (((activeCylinderFunctor A h).obj (singleSurface A l)).underlying.pull
        (𝟙 Topology.Prism.unit)).colors
      (G.target Topology.Prism.unit) :=
  { used := univ
    operationFamily := constantFamilyOperationFamily _ s.constantField.insertion }

private def cross :
    (activeCylinderFunctor A h).obj (singleSurface A l) ⟶ CutDiagram.uncut G Topology.Prism.unit :=
  ⟨_, active_intoSingleton _ (𝟙 Topology.Prism.unit) s.surfaceOperation rfl⟩

private lemma cross_play (i) (p) :
    (actOnObjects s.cross.underlying (AtlasContexts.emptySection _ _) i).get p = s.clear :=
  s.constantField.insert_inputs

private lemma cross_cover :
    Covers s.cross.underlying Topology.Prism.unit.point where
  occupied _ := ⟨decoratedTangle emptyTangle⟩
  total i u := by
    obtain ⟨x, rfl⟩ := s.onto u
    exact ⟨⟨(0 : Fin 1), trivial⟩, _, s.through_frame x⟩

private lemma cross_field (r : CutScale) (j) (p : Topology.Prism.unit) :
    (operations ((activeCylinderFunctor A h).map (B.patchInclusion.app r) ≫ s.cross).underlying
        j).supportRegion p = (G.cutLocus r)ᶜ := by
  ext z
  obtain ⟨x, rfl⟩ := s.onto z
  rw [mem_compl_iff, s.cuts, not_exists]
  rw [← channel_field h B r p x, ← s.through_frame]
  exact field_comp_at_slot ((activeCylinderFunctor A h).map (B.patchInclusion.app r)) s.cross (j := j)
    (i := (0 : Fin 1)) trivial p _

private abbrev level (G : CutCollar h) (r : CutScale) :=
  (CutDiagram.constant G).obj ((CutScale.constant 0).obj r)

private lemma strict_empty (r : CutScale) :
    G.Strict (fun _ => s.clear.field) (level G r) := by
  rw [s.zero_input]
  exact fun _ => Filter.Eventually.of_forall fun _ _ _ => rfl

private lemma cross_wireTransport (D : CutDiagram G) (r : CutScale) :
    actOnObjects ((activeCylinderFunctor A h).map (B.patchInclusion.app r) ≫ s.cross).underlying
      (AtlasContexts.emptySection _ _) ∈
      range (actOnObjects (D.cutMap Topology.Prism.unit (level G r)).underlying) := by
  rw [D.mem_cutRange_iff]
  change G.Strict
    (fun p => ((actOnObjects s.cross.underlying (AtlasContexts.pushLabels (B.patchInclusion.app r).underlying (AtlasContexts.emptySection _ _))
      (0 : Fin 1)).get p).field) _
  rw [AtlasContexts.pushLabels_emptySection]
  erw [funext (s.cross_play (0 : Fin 1))]
  exact s.strict_empty r

private def lip (D : CutDiagram G) :=
  whiskerLeft (CutScale.constant 0) (D.vertexClose (𝟭 _))

include s
theorem fullyFaithfulHocolim {F : GlobalDiagram h}
    (c : CoverGeneratedLocal F) (D : CutDiagram G)
    (q : FullyFaithfulHocolim (whiskerLeft (CutScale.constant 0) (D.vertexClose F.activeCat))) :
    FullyFaithfulHocolim (whiskerPoint B.patchInclusion (activeCylinderFunctor A h ⋙ F.activeCat)) :=
  fullyFaithfulHocolim_of_cover c
    (whiskerPoint B.patchInclusion (activeCylinderFunctor A h))
    (lip D)
    s.cross (c s.cross.active s.cross_cover).1
    (fun r => AtlasContexts.emptySection _ _)
    (fun r i =>
      connected_cylinderInterior (F := atlasContextsProductChart (B.patchDiagram.obj r) i) pathConnected_disk)
    (fun _ => IsIso.id _)
    (fun r j p =>
      (s.cross_field r j p).trans (by
        have : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) ..
        subst j; exact (D.cutMap_field (level G r) p).symm))
    (s.cross_wireTransport D) q

end HeightCutModel
end Holonomy

end

end OAI.Geometry.ExoticSphere
