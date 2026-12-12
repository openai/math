import OAI.Geometry.ExoticSphere.Annulus.LocalPairings
import OAI.Geometry.ExoticSphere.Holonomy.RoundDisk
import OAI.Geometry.Skein.SpatialAlgebra.TangleAction

/-!
Prove full faithfulness for placement of local tangle categories by comparing their assembly on a
plate.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
namespace Annulus.ParallelCores.PlanarLines
open Manifold.Gluing Manifold.Cutting Set Function
open Decomposition Skein.EnhancedSewing Skein.PhasedTangle Skein.Cylinder Skein.SpatialAlgebra
  PageCuts OAI.CategoryTheory.DG OAI.CategoryTheory.DG.MarkedDG _root_.CategoryTheory

variable {h : PhaseMode} {F : GlobalDiagram h}

structure PlacementLaws (s : IsLocal F) : Prop where
  fullyFaithfulPlacements : s.FullyFaithfulPlacements
  lift {I : Type} [Finite I] {Y} (m : DisjointPlacements (fun _ : I => Manifold.Collars.planeDisk) Y) (full : ∀ y, y ∈ m.images)
    (b : Skein.Cylinder.Boundary h Y) : ∃ a, m.boundary a = b
  total {I : Type} [Finite I] {Y} (m : DisjointPlacements (fun _ : I => Manifold.Collars.planeDisk) Y) (full : ∀ y, y ∈ m.images)
    (a : I → Skein.Cylinder.Boundary h Manifold.Collars.planeDisk) : DKEquivalence (s.insertionMultimap (m.op a)).hom
  plate_dkEquivalence (j : Manifold.Collars.OrientedEmbedding Manifold.Collars.planeDisk Manifold.Collars.planeDisk) (a : Skein.Cylinder.Boundary h Manifold.Collars.planeDisk) :
    DKEquivalence (s.insertionMultimap ((DisjointPlacements.single j).op (fun _ => a))).hom

variable {M N : PortSurface} {s : IsLocal F}
variable {I : Type} [Finite I] {A : I → Manifold.Collars.OrientedManifold 2}
  {X Y Z : Manifold.Collars.OrientedManifold 2}

namespace PlacementLaws
variable (w : PlacementLaws s)

private def swapOut :
    Manifold.Collars.OrientedEmbedding Manifold.Collars.openSquare Holonomy.Disk where
  f := Prod.swap
  preservesOrientation := Manifold.Orientation.positive_swap_head_tail Manifold.Orientation.bandOrientation Manifold.Orientation.bandOrientation
  inj := Prod.swap_injective

private def swapIn :
    Manifold.Collars.OrientedEmbedding Holonomy.Disk Manifold.Collars.openSquare where
  f := Prod.swap
  preservesOrientation := Manifold.Orientation.positive_swap_tail_head Manifold.Orientation.bandOrientation Manifold.Orientation.bandOrientation
  inj := Prod.swap_injective

def square : Manifold.Collars.OrientedEmbedding Manifold.Collars.planeDisk Manifold.Collars.openSquare :=
  Holonomy.ofRoundDisk.comp swapIn

def round : Manifold.Collars.OrientedEmbedding Manifold.Collars.openSquare Manifold.Collars.planeDisk :=
  swapOut.comp Holonomy.toRoundDisk

lemma square_round : LeftInverse square.f round.f :=
  Holonomy.ofRoundDisk_toRoundDisk.comp (show LeftInverse swapIn.f swapOut.f from fun _ => rfl)

def platePlacements (M : PortSurface) :
    DisjointPlacements (fun _ : M.Port => Manifold.Collars.planeDisk) M.Y where
  e i := square.comp (M.slot i)
  disjointImages := by
    intro i j h
    apply disjoint_left.mpr
    rintro _ ⟨x, rfl⟩ ⟨y, e⟩
    exact disjoint_left.mp (M.sep h) ⟨_, rfl⟩ ⟨_, e⟩

lemma full_platePlacements (M : PortSurface) : ∀ y, y ∈ (platePlacements M).images := by
  intro y; obtain ⟨i, x, rfl⟩ := M.cover y
  exact mem_iUnion.mpr ⟨i, round.f x, congrArg _ (square_round x)⟩

def extend (m : DisjointPlacements A Y) (j : Manifold.Collars.OrientedEmbedding Y Z) :
    DisjointPlacements A Z where
  e i := (m.e i).comp j
  disjointImages := by
    intro i k h
    apply disjoint_left.mpr
    rintro _ ⟨x, rfl⟩ ⟨y, e⟩
    exact disjoint_left.mp (m.disjointImages h) ⟨_, rfl⟩ ⟨_, j.inj e⟩

omit [Finite I] in
private theorem uniform : InputPartition (fun (_ : Unit) (i : I) => i) :=
  ⟨by rintro ⟨⟨⟩, _⟩ ⟨⟨⟩, _⟩ rfl; rfl, fun i => ⟨⟨(), i⟩, rfl⟩⟩

omit [Finite I] in
private theorem separate : InputPartition (fun (i : I) (_ : Unit) => i) :=
  ⟨by rintro ⟨_, ⟨⟩⟩ ⟨_, ⟨⟩⟩ rfl; rfl, fun i => ⟨⟨i, ()⟩, rfl⟩⟩

lemma edge_extend (m : DisjointPlacements A Y) (j : Manifold.Collars.OrientedEmbedding Y Z)
    (a : ∀ i, Skein.Cylinder.Boundary h (A i)) :
    (extend m j).boundary a = (DisjointPlacements.single j).boundary (fun _ => m.boundary a) :=
  DisjointPlacements.boundary_subst _ _ (fun _ => m) uniform (fun _ _ => rfl) _

include w

lemma fullyFaithful (M : PortSurface) (j : Manifold.Collars.OrientedEmbedding M.Y
      Manifold.Collars.planeDisk) (a : Skein.Cylinder.Boundary h M.Y)
    (b : Skein.Cylinder.Boundary h Manifold.Collars.planeDisk)
    (e : (DisjointPlacements.single j).boundary (fun _ => a) = b) :
    QuasiFullyFaithful (strict (push F ((DisjointPlacements.single j).pushforward _ _ e))) := by
  obtain ⟨u, rfl⟩ := w.lift _ (full_platePlacements M) a
  apply (w.total _ (full_platePlacements M) u).qff_pre.mp
  have e' := (edge_extend (platePlacements M) j u).trans e
  have h :=
    IsLocal.FullyFaithfulPlacements.fullyFaithful_placement w.fullyFaithfulPlacements _ _ _ e'
  rw [s.action_postcomp (platePlacements M) u j _ (fun _ => rfl) _ _ rfl e e',
      Multimap.post_hom] at h
  exact h

omit w in
lemma placement_comp (i : Manifold.Collars.OrientedEmbedding X Y)
    (j : Manifold.Collars.OrientedEmbedding Y Z)
    (a : Skein.Cylinder.Boundary h X) (b : Skein.Cylinder.Boundary h Y)
      (c : Skein.Cylinder.Boundary h Z)
    (e : (DisjointPlacements.single i).boundary (fun _ => a) = b)
    (f : (DisjointPlacements.single j).boundary (fun _ => b) = c)
    (g : (DisjointPlacements.single (i.comp j)).boundary (fun _ => a) = c)
    (s : IsLocal F) :
    strict (push F ((DisjointPlacements.single i).pushforward _ _ e)) ≫
      strict (push F ((DisjointPlacements.single j).pushforward _ _ f)) =
      strict (push F ((DisjointPlacements.single (i.comp j)).pushforward _ _ g)) := by
  rw [← s.insertionMultimap_push, ← s.insertionMultimap_push (f := (DisjointPlacements.single (i.comp j)).pushforward _
        _ g),
    s.action_postcomp (.single i) _ j _ (fun _ => rfl) _ _ e f g]
  rw [Multimap.unary, Multimap.unary, Multimap.post_hom, Category.assoc]

lemma fullyFaithful_to (M N : PortSurface) (i : Manifold.Collars.OrientedEmbedding M.Y N.Y)
    (j : Manifold.Collars.OrientedEmbedding N.Y Manifold.Collars.planeDisk)
    (a : Skein.Cylinder.Boundary h M.Y) (b : Skein.Cylinder.Boundary h N.Y)
    (e : (DisjointPlacements.single i).boundary (fun _ => a) = b) :
    QuasiFullyFaithful (strict (push F ((DisjointPlacements.single i).pushforward _ _ e))) := by
  subst b
  apply (w.fullyFaithful N j _ _ rfl).of_comp
  have g := edge_extend (.single i) j (fun _ => a)
  rw [placement_comp _ _ _ _ _ _ _ g s]
  exact w.fullyFaithful M (i.comp j) a _ g

lemma chartCover (d : ChartCover M) (a : M.Port → Skein.Cylinder.Boundary h
      Manifold.Collars.planeDisk) (b : Skein.Cylinder.Boundary h M.Y)
    (e : d.disjointPlacements.boundary a = b) : DKEquivalence
      (s.insertionMultimap (d.disjointPlacements.pushforward a b e)).hom := by
  let p i := (Manifold.Collars.SquareCoordinates.scales (d.crop i)).comp round
  let u i := (DisjointPlacements.single (p i)).boundary (fun _ => a i)
  have split i : d.disjointPlacements.e i = (p i).comp ((platePlacements M).e i) := by
    have h : (d.disjointPlacements.e i).f = ((p i).comp ((platePlacements M).e i)).f := by
      funext x
      exact (congrArg (M.slot i).f (square_round _)).symm
    generalize d.disjointPlacements.e i = f, Manifold.Collars.OrientedEmbedding.comp .. = g at h ⊢
    cases f; cases g; cases h; rfl
  obtain rfl : (platePlacements M).boundary u = b :=
    (d.disjointPlacements.boundary_subst (platePlacements M)
    (fun i => .single (p i)) separate (fun i _ => split i) a).symm.trans e
  rw [s.action_precomp _ _ (platePlacements M) p split u _ _ rfl (fun _ => rfl),
    dk_invariant.pre_hom]
  · exact w.total _ (full_platePlacements M) u
  · intro i
    rw [← s.insertionMultimap_push, dk_invariant.unary]
    exact w.plate_dkEquivalence ..

end PlacementLaws

end Annulus.ParallelCores.PlanarLines

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
namespace Annulus.ParallelCores.PlanarLines

open Decomposition Skein.EnhancedSewing Skein.SpatialAlgebra Skein.TangleCategory PageCuts
  Skein.PhasedTangle Skein.Cylinder
open OAI.CategoryTheory.DG OAI.CategoryTheory.DG.MarkedDG _root_.CategoryTheory

variable {I : Type} [Finite I] {X Y : Manifold.Collars.OrientedManifold 2} {M : PortSurface}
  {L : EndpointPairings}

/-- `BoundaryTangle` sector on actual tangles with two given ends. -/
abbrev EdgeCategory (F : GlobalDiagram .bare) (p q : Configuration X) :=
  (actual F (Boundary.bare p q).signature).indexed

abbrev BoundaryTangle (p q : Configuration X) := DecoratedTangle (Boundary.bare p q).signature

section
variable {A : I → Manifold.Collars.OrientedManifold 2} (m : DisjointPlacements A Y)
  {h : PhaseMode} (a : ∀ i, Skein.Cylinder.Boundary h (A i)) (x : ∀ i,
      DecoratedTangle (a i).signature)

lemma horizontal_draw (i) :
    pullFrame _ (m.e i).onCylinder.f ((m.op a).insert x).tangle.w = (x i).tangle.w := by
  have k := congrArg Field.frame ((m.op a).pull_insert x i)
  rw [m.op_placement] at k
  exact k

lemma horizontal_reach (y)
    (hy : y ∈ support ((m.op a).insert x).tangle.w) :
    ∃ i, y ∈ Set.range (m.e i).onCylinder.f := by
  obtain ⟨y, t⟩ := y
  have h : y ∈ m.images :=
    by_contra fun k => hy (congrArg Fiber.frame (m.act_off a x (y, t) k))
  obtain ⟨i, z, rfl⟩ := Set.mem_iUnion.mp h
  exact ⟨i, (z, t), rfl⟩

end

section place
variable {p q : Configuration X} {p' q' : Configuration Y}
  (j : Manifold.Collars.OrientedEmbedding X Y)
  (l : pushConfig j p = p') (r : pushConfig j q = q')

lemma placeWire_edge (l : pushConfig j p = p') (r : pushConfig j q = q') :
    (DisjointPlacements.single j).boundary (fun _ => Boundary.bare p q) = Boundary.bare p' q' :=
  Skein.Cylinder.Boundary.ext (Boundary.unphased_ext l) (Boundary.unphased_ext r)

def placeWire :
    Skein.PhasedTangle.Unary (Boundary.bare p q).signature (Boundary.bare p' q').signature :=
  (DisjointPlacements.single j).pushforward _ _ (placeWire_edge j l r)

lemma placeWire_place :
    ((placeWire j l r).placements ()).f = j.onCylinder.f :=
  (DisjointPlacements.single j).op_placement (fun _ => .bare p q) ()

lemma placeWire_transportsFrame (x : BoundaryTangle p q) :
    TransportsFrame x.tangle.w j ((placeWire j l r).insert (fun _ => x)).tangle.w :=
  ⟨horizontal_draw (.single j) (fun _ => .bare p q) (fun _ => x) (),
    fun y hy => (horizontal_reach (.single j) (fun _ => .bare p q) (fun _ => x) y hy).choose_spec⟩

def placementFunctor (F : GlobalDiagram .bare) : EdgeCategory F p q ⟶ EdgeCategory F p' q' :=
  strict (push F (placeWire j l r))

lemma placementFunctor_transportsFrame (F : GlobalDiagram .bare) (x : BoundaryTangle p q) :
    TransportsFrame x.tangle.w j ((placementFunctor j l r F).obj x).tangle.w :=
  placeWire_transportsFrame j l r x

lemma PlacementLaws.placementFunctor_fullyFaithful {F : GlobalDiagram .bare} {s : IsLocal F}
    (w : PlacementLaws s) (M : PortSurface)
    (j : Manifold.Collars.OrientedEmbedding M.Y Manifold.Collars.planeDisk)
      {p q : Configuration M.Y} {p' q' : Configuration Manifold.Collars.planeDisk}
    (l : pushConfig j p = p') (r : pushConfig j q = q') :
    QuasiFullyFaithful (placementFunctor j l r F) :=
  w.fullyFaithful M _ _ _ (placeWire_edge j l r)

lemma PlacementLaws.placementFunctor_to {F : GlobalDiagram .bare} {s : IsLocal F}
    (w : PlacementLaws s) (M N : PortSurface)
    (j : Manifold.Collars.OrientedEmbedding M.Y N.Y) (k : Manifold.Collars.OrientedEmbedding N.Y
        Manifold.Collars.planeDisk)
    {p q : Configuration M.Y} {p' q' : Configuration N.Y}
    (l : pushConfig j p = p') (r : pushConfig j q = q') :
    QuasiFullyFaithful (placementFunctor j l r F) :=
  w.fullyFaithful_to M N _ k _ _ (placeWire_edge j l r)

end place

abbrev TangleFor (p : EndpointRows L M) := BoundaryTangle (p.endpoints false) (p.endpoints true)

abbrev diagramCategory (F : GlobalDiagram .bare) (p : EndpointRows L M) :=
  EdgeCategory F (p.endpoints false) (p.endpoints true)

namespace ChartCover

variable (d : ChartCover M) (p : EndpointRows L M)

abbrev inputs (i) := Boundary.bare (d.pick (p.endpoints false) i) (d.pick (p.endpoints true) i)

lemma accepts (h : d.CoversFeet p) :
    d.disjointPlacements.boundary (d.inputs p) = Boundary.bare (p.endpoints false)
      (p.endpoints true) :=
  Skein.Cylinder.Boundary.ext (Boundary.unphased_ext (d.picks _ (h false)))
    (Boundary.unphased_ext (d.picks _ (h true)))

variable {F : GlobalDiagram .bare} (s : IsLocal F)

def load (h : d.CoversFeet p) :
    Multimap (fun i => EdgeCategory F (d.pick (p.endpoints false) i) (d.pick (p.endpoints true) i))
      (diagramCategory F p) :=
  s.insertionMultimap (d.disjointPlacements.pushforward _ _ (d.accepts p h))

lemma assemblesFrame (h : d.CoversFeet p) (x : ∀ i, DecoratedTangle (d.inputs p i).signature) :
    AssemblesFrame d (fun i => (x i).tangle.w) ((d.load p s h).obj x).tangle.w := by
  unfold load
  rw [s.insertionMultimap_obj]
  exact ⟨horizontal_draw _ (d.inputs p) x, horizontal_reach _ (d.inputs p) x⟩

lemma dkEquivalence_load (h : d.CoversFeet p) (k : PlacementLaws s) :
    DKEquivalence (d.load p s h).hom :=
  k.chartCover d _ _ (d.accepts p h)

end ChartCover
end Annulus.ParallelCores.PlanarLines

end

end OAI.Geometry.ExoticSphere
