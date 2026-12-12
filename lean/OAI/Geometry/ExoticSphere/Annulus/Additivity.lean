import OAI.CategoryTheory.BigradedDG.Morita.PerfectExtensions
import OAI.Geometry.ExoticSphere.Annulus.BandComposition
import OAI.Geometry.ExoticSphere.Annulus.MixedEvaluation
import OAI.Geometry.ExoticSphere.Charge.VacuumPlacements
import OAI.Geometry.ExoticSphere.VertexCharge.BandSuspension
import OAI.Geometry.Skein.EnhancedSewing.ForgettingPhases

/-!
Stacking adds the transported weights of the two band labels.
-/

/-!
## Transporting generation in the bare degree lattice

If all bare wires of a weight build from a generating predicate, translate in a weight
direction using a pair of objects whose product has the unit as summand.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false
namespace Annulus.BandDuality
open Set Function Skein.EnhancedSewing AnnularWords Skein.FramedCurve
open Skein.PhasedTangle hiding Fiber LocalPhases
open MixedDiagrams

variable {h : PhaseMode} {Y : Manifold.Collars.OrientedManifold 2}
  {M : Manifold.Collars.CollaredPiece 2}

abbrev weight (x : PhasedTangle (nil h M)) := (decoratedTangle x).wt

lemma exists_lift_of_weight_zero (g : FramedDiagrams) (x : PhasedTangle (nil .bare M)) (e : weight x = 0) :
    ∃ z : PhasedTangle (nil .lifted M), z.forget = x := by
  have l : (site (nil .lifted M)).RealizedClosedWeight (weight (h := .bare) x) :=
    e.symm ▸ nil_realizedClosedWeight ..
  obtain ⟨t, r⟩ := g.exists_tangle_with_framing (g.regular (decoratedTangle x) rfl) l
  exact ⟨basedTangle _ t, PhasedTangle.ext r (x.compatiblePhase.bare_eq_one rfl).symm⟩

section

open Skein.CylinderReparam OAI.Topology.HermitianLine OAI.Topology.HermitianLine.Hc Manifold.Gluing

lemma stripEmbedding_push (g : Interval) (x : Skein.FramedCurve.Charge Y.cylinder.inside) :
    pushCharge (stripEmbedding Y g) x = x := by
  let : LocallyCompactSpace Y.X := Skein.FramedFamily.locallyCompact _
  have p : Continuous g.bandMap :=
    continuous_iff_continuousAt.mpr fun _ =>
      (Skein.Cylinder.Rect.positive_endpoint g).regular _ |>.contMDiffAt.continuousAt
  exact (VertexCharge.band_push (X := Y.X) (VertexCharge.orientedBandEmbedding_pos p
        (fun _ _ h => g.mono h)) x).trans
    (one_smul ℤ _)

end

lemma DisjointPlacements.binary_frame_eq_add {B : Bool → Manifold.Collars.CollaredPiece 2}
    (v : DisjointPlacements B M)
    (x : ∀ i, PhasedTangle (nil h (B i))) :
    (v.wire x).tangle.w =
      pushFrame (v.e false) (x false).tangle.w + pushFrame (v.e true) (x true).tangle.w := by
  let f i := pushFrame (v.e i) (x i).tangle.w
  have orb : Charge.PhasedTangles.placedFamily h B M v.e x (v.wire x) :=
    Charge.PhasedTangles.pushforward_placedFamily _ _ _ _ v.apart x
  funext z
  have off i (ne : z ∉ range (v.e i).f) : f i z = 0 :=
    (PushesFrame.canonical ..).off z ne
  have hit i (m : z ∈ range (v.e i).f) : (v.wire x).tangle.w z = f i z := by
    obtain ⟨a, rfl⟩ := m
    exact (placeHere _ _).cancel.mp (congrFun
      ((orb.frame i).trans (PushesFrame.canonical ..).back'.symm) a)
  change _ = f false z + f true z
  by_cases l : z ∈ range (v.e false).f
  · rw [off true (disjoint_left.mp (v.apart (by decide : false ≠ true)) l), add_zero, hit _ l]
  rw [off false l, zero_add]
  by_cases r : z ∈ range (v.e true).f
  · exact hit _ r
  rw [off true r]
  exact (orb.off z (by rintro (_|_) <;> assumption)).1

lemma DisjointPlacements.binary_weight_eq_add {B : Bool → Manifold.Collars.CollaredPiece 2}
    (g : FramedDiagrams) (v : DisjointPlacements B M)
    (x : ∀ i, PhasedTangle (nil h (B i))) :
    weight (v.wire x) =
      pushCharge (v.e false) (weight (x false)) + pushCharge (v.e true) (weight (x true)) := by
  have t (i) := g.regular (decoratedTangle (x i)) rfl
  have c (i) := PushesFrame.canonical (v.e i) (x i).tangle.w
  change cohomologyClass (Inner M) (v.wire x).tangle.w = _
  rw [binary_frame_eq_add, CompactFraming.cohomologyClass_add ((c false).compactFraming (t false))
      ((c true).compactFraming (t true)),
    (c false).cohomologyClass_eq (t false), (c true).cohomologyClass_eq (t true)]
  · rfl
  rw [(c false).supp_eq, (c true).supp_eq]
  exact (v.apart (by decide)).mono (image_subset_range ..) (image_subset_range ..)

lemma join_weight (g : FramedDiagrams) (d) (x y : BandLabel h Y) :
    weight ((join Y d).wire (both x y)) = weight x + weight y := by
  rw [DisjointPlacements.binary_weight_eq_add g]
  exact congrArg₂ (·+·) (stripEmbedding_push d.l _) (stripEmbedding_push d.r _)

lemma composeLabels_weight (R : PhasedCategories) (g : FramedDiagrams) (b : CylinderOps)
    (x y : BandLabel h Y) :
    weight (composeLabels b x y) = weight x + weight y := by
  rw [composeLabels_eq R, join_weight g]

abbrev labelProduct (R : PhasedCategories) (b : CylinderOps) (h : PhaseMode)
    (Y : Manifold.Collars.OrientedManifold 2) :
    CategoryTheory.BigradedDG.Morita.BundledCategory.Bifunctor (SurfaceCategory R h Y)
      (SurfaceCategory R h Y) (SurfaceCategory R h Y) :=
  ⟨_, R.binaryOp (stackingOperation b Y h)⟩

variable {H : CategoryTheory.BigradedDG.Morita.PerfectHulls} {R : PhasedCategories}
  {F : Skein.TangleOperad.PerfectAction H R}

lemma composeLabels_transfer (P : F.action.OperadLaws) (b : CylinderOps)
    {G : BandLabel h Y → Prop} {z x y : BandLabel h Y}
    (vac : Nonempty ((SurfaceCategory R h Y).Retract emptyTangle (composeLabels b z x)))
    (step : ∀ t, G t → (SurfaceCategory R h Y).BuiltFrom G (composeLabels b z t))
    (hx : (SurfaceCategory R h Y).BuiltFrom G (composeLabels b x y)) :
    (SurfaceCategory R h Y).BuiltFrom G y := by
  let s := labelProduct R b h Y
  exact (((hx.map (s.right z) step).isomorphic (composeLabels_assoc P b z x y).symm).retract
    (vac.some.map (s.left y))).isomorphic (composeLabels_unit_l P b y)

end Annulus.BandDuality

end

end OAI.Geometry.ExoticSphere
