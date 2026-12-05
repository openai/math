module

public import OAI.GeometricTopology.Shrinking.PluggedTorus
public import OAI.GeometricTopology.TorusSubdivision.Intervals

/-! The attaching region, perforated bands and plug templates used in one refinement. -/

namespace OAI

@[expose] public section

namespace GeometricTopology.TorusSubdivision

open Function Set Topology TopologicalSpace Metric Filter _root_.OAI.GeometricTopology.Shrinking InvarianceOfDomain
open scoped TorusSubdivision InvarianceOfDomain.Point OnePoint
set_option autoImplicit false
noncomputable section

/-- Resource in the actor sphere; the hitch is a framed *attaching* region with thickness.
As in build-rooms from a finite kinky-stage tower. No need for classification of its topology. -/
structure AttachingRegion where
  carrier : Set CompactifiedSpace
  attachingMap : SquareBoundary × Disk → CompactifiedSpace
  embedding : IsEmbedding attachingMap
  compact : IsCompact carrier
  maps_into (x) : attachingMap x ∈ carrier
  avoids_interior (x) : attachingMap x ∉ interior carrier

/-- A vertical reading on the attaching region. For production from radial collars. -/
structure RadiusProfile (I : HeightInterval) where
  r : ℝ → ℝ -- radii nonlog
  continuousOn : ContinuousOn r I.closedInterval
  strictMonoOn : StrictMonoOn r I.closedInterval
  pos : 0 < r I.a
  bound : r I.z < 1 -- allow a little margin above the band

/-- normalized radii around the attachment. -/
noncomputable def RadiusProfile.disk {I : HeightInterval} (p : RadiusProfile I)
    (x : SquareBoundary) {s : ℝ} (h : s ∈ I.closedInterval) : Disk :=
  let w := le_trans (le_of_lt p.pos) (p.strictMonoOn.monotoneOn I.low h h.1)
  ⟨p.r s • circlePoint x, mem_closedBall_zero_iff.mpr (by
    rw [norm_smul_of_nonneg w, norm_ring, mul_one]
    exact (p.strictMonoOn.monotoneOn h I.high h.2).trans p.bound.le)⟩

variable {ι : Type} [Finite ι] {H : AttachingRegion} {p : HeightInterval}

/-- One plug template for one component. May transport through any change of height (and an
open coordinate embedding). Assumes the orientation of the middle height, no need for a
continuous family. The closed plug already has profile in its case; we're asking for such a
template, e.g. from an ordinary capped disk in a thickened solid torus with this profile. Need not
have precisely the homotopy type of the entire complement or any condition on its paths, just this
one model shape. Heights through any of these tori: only finitely many in addition to the ones at
the hole volume itself. -/
structure PlugTemplate (p : DisjointTori ι) (i : ι) where
  interval : HeightInterval
  shape : Set (Ball PlaneProduct)
  radius : ℝ
  radius_pos : 0<radius
  radius_lt_one : radius<1
  profile : PluggedTorus.Profile shape radius
  chart : Ball PlaneProduct → BandSpace
  embedding : IsEmbedding chart
  open_all : IsOpen (chart '' rimᶜ)
  contains_torus : (p.charts i).solidImage ×ˢ interval.closedInterval ⊆ chart '' shape
  inside_solid : chart '' shape ⊆ interior solid ×ˢ univ
  boundary_control : (((p.charts i).boundaryImage ×ˢ interval.openInterval) ∩ frontier (chart '' shape)).Nonempty
  height_control (j : ι) : (Prod.snd '' (((p.charts j).solidImage ×ˢ (univ : Set ℝ)) ∩
    ((chart '' shape) \ ((p.charts i).solidImage ×ˢ interval.closedInterval)))).Finite

structure InteriorBall (p : AttachingRegion) where
  carrier : Set CompactifiedSpace
  coordinateBall : CoordinateBall 4 carrier
  subset_interior : carrier ⊆ interior p.carrier

/-- A single vertical wall: a copy of the chosen **dotted band** in this incumbent. Its
one-sided-collared skin sits in the available space. Carries incubators along its attaching zones
higher up. -/
structure PerforatedBand (H : AttachingRegion) {p : HeightInterval} (r : RadiusProfile p)
    (f : AttachingRegion → Prop) (T : HeightInterval) (u : T.closedInterval ⊆ p.closedInterval) where
  Index : Type
  [fin : Finite Index]
  tori : DisjointTori Index
  patch : Set CompactifiedSpace
  identification : CompactGraph (tori.drilledTorus ×ˢ T.closedInterval) patch
  patch_subset : patch ⊆ H.carrier
  outer_boundary (x : SquareBoundary) (y : SquareBoundary) (s) (h : s ∈ T.closedInterval) : identification.rel ((circlePoint x, y), s) (H.attachingMap (x, r.disk y (u h)))
  frontier_subset : patch \ interior H.carrier ⊆ {a | ∃ (x y : SquareBoundary) (s : ℝ) (h : s ∈ T.closedInterval), a = H.attachingMap (x, r.disk y (u h))}
  child (i : Index) : AttachingRegion
  refinable (i : Index) : f (child i)
  profile (i : Index) : RadiusProfile T
  child_boundary (i : Index) (x y : SquareBoundary) (s) (h : s ∈ T.closedInterval) : identification.rel ((tori.charts i).e (circlePoint x, y), s)
    ((child i).attachingMap (x, (profile i).disk y h))
  childBall (i : Index) : InteriorBall H
  child_subset (i) : (child i).carrier ⊆ interior ((childBall i).carrier)
  -- future assembly only needs avoid the interior of fresh units (kept only by traversing through
  -- their as yet unused mass) when meeting a *previously* constructed wall.
  interior_disjoint (i) : patch ∩ interior (child i).carrier = ∅
  plugs (i : Index) : Nonempty (PlugTemplate tori i)

attribute [instance] PerforatedBand.fin

-- compatibility of one or two plans required at once; only ask for *individual* plugins.
variable (f : AttachingRegion → Prop)
structure BandRefinement (f : AttachingRegion → Prop) (H : AttachingRegion) (p : HeightInterval)
    (r : RadiusProfile p) (k : IntervalSubdivision p) (δ : ℝ) where
  band (i : k.intervals) : PerforatedBand H r f i.val (Subset.trans (by
    exact subset_iUnion₂ (s := fun (p : HeightInterval) (_ : p ∈ k.intervals) => p.closedInterval) i.val i.prop) k.intervals_subset)
  patches_disjoint : Pairwise (fun (i j : k.intervals) => Disjoint (band i).patch (band j).patch)
  patches_avoid_children (i j : k.intervals) (h : i ≠ j) : ∀ n : (band i).Index, Disjoint (((band i).child n).carrier) (band j).patch
  balls_disjoint : Pairwise (fun i j : Σ y : k.intervals, (band y).Index => Disjoint ((band i.1).childBall i.2).carrier
    ((band j.1).childBall j.2).carrier)
  small_balls (i : k.intervals) (v : (band i).Index) : HasSmallImage δ id ((band i).childBall v).carrier
  small_tori (i : k.intervals) (v : (band i).Index) : HasSmallImage δ id ((band i).tori.charts v).solidImage

/-- The finite obligation: no shape recognition assumptions on skyscrapers. -/
def Refinable : Prop := ∀ H, f H → ∀ p r k, ∀ δ >0, Nonempty (BandRefinement f H p r k δ)

end
end GeometricTopology.TorusSubdivision

end

end OAI
