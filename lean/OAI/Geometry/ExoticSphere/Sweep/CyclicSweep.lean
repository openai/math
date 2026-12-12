import OAI.Geometry.ExoticSphere.Crossing.Transport
import OAI.Geometry.ExoticSphere.Excision.BandAdjunctions
import OAI.Geometry.ExoticSphere.Sweep.IntegralDuals
import OAI.Geometry.ExoticSphere.Sweep.TorusActions
import OAI.Geometry.ExoticSphere.Sweep.TransportComparison
import OAI.Geometry.FramedLink.Classification
import OAI.Geometry.Skein.SignedDisk.ResolutionCube.Dots
import OAI.Geometry.Skein.SignedDisk.TangleCategory.BraidEndomorphisms
import OAI.Geometry.Skein.SignedDisk.TangleCategory.Circle
import OAI.Geometry.Skein.SignedDisk.TangleCategory.CrossingTriangle
import OAI.Geometry.Skein.WeightedTangle.CollisionExtension.Perturbation
import OAI.Geometry.Skein.WeightedTangle.CollisionExtension.SegmentTransport
import OAI.Geometry.Skein.WeightedTangle.FramingIndependence
import OAI.Geometry.Skein.WeightedTangle.PortAction.DotReflection
import OAI.Geometry.Skein.WeightedTangle.Realization.SymmetricTwist
import OAI.Geometry.Skein.WeightedTangle.SymmetricActions

/-!
Produce integral dual pairs for wires and use their traces to construct the cyclic sweep and its
action on the torus.
-/

/-! Transport the bend triangles to the ordinary algebra by its actual comparison. We use
literal thirds placements, so for the snake invertibility test no comparison of
differing-layout arrows is needed. -/

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace Sweep.Stack

open Manifold.Gluing Set Function Skein.FramedFamily Skein.PhasedTangle
open Skein.WeightedTangle hiding Interpretation TermPath
open Skein.CylinderReparam (Intervals Interval OrderedPair)
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

namespace BendDuality

open Skein.Cylinder Skein.CylinderReparam Skein.CylinderMovie

abbrev vacuumDot (U : Manifold.Collars.OrientedManifold 2) :
    Skein.PhasedTangle.Boundary .bare U.toOpenManifold :=
  unphasedBoundary (Skein.TangleCategory.FramedPoints.empty _)

abbrev unitEdge (U : Manifold.Collars.OrientedManifold 2) := Boundary.unit (vacuumDot U)

abbrev Wire (U : Manifold.Collars.OrientedManifold 2) := DecoratedTangle (unitEdge U).signature

abbrev throughWire (U : Manifold.Collars.OrientedManifold 2) : Wire U :=
  constantDecoration (vacuumDot U)

variable {U : Manifold.Collars.OrientedManifold 2}

lemma unitEdge_sig (U : Manifold.Collars.OrientedManifold 2) :
    (unitEdge U).signature = emptyBoundary U.cylinder := by
  apply Background.unphased_ext
  apply spot_ext
  change ((Skein.TangleCategory.FramedPoints.empty U.toOpenManifold).ends
      (Skein.TangleCategory.FramedPoints.empty U.toOpenManifold)).w =
    (Skein.TangleCategory.FramedPoints.empty _).w
  funext x
  simp [Skein.TangleCategory.FramedPoints.w, Skein.TangleCategory.FramedPoints.empty,
      Skein.TangleCategory.FramedPoints.ends]

lemma vacuumDot_pen (U : Manifold.Collars.OrientedManifold 2) : (vacuumDot U).field = 0 := by
  refine Field.ext ?_ rfl
  change (Skein.TangleCategory.FramedPoints.empty _).w = 0
  funext x; simp [Skein.TangleCategory.FramedPoints.w, Skein.TangleCategory.FramedPoints.empty]

lemma throughWire_pen (U : Manifold.Collars.OrientedManifold 2) : (throughWire U).field = 0 := by
  refine (ExtendedDecoration.act_through _).trans ?_
  rw [vacuumDot_pen, gaugePull_zero]

lemma retag_through_eq_empty (U : Manifold.Collars.OrientedManifold 2) :
    (throughWire U).retag (unitEdge_sig U) = emptyTangle U.cylinder :=
  DecoratedTangle.ext (throughWire_pen U)

variable (X : Labels)

abbrev blackTerm {s : Skein.WeightedTangle.Boundary U.cylinder} (h : s = emptyBoundary U.cylinder)
    (x : DecoratedTangle s) :
    Stack.Term X U :=
  ClosedTerm.weightZero X (x.retag h)

abbrev ofWire (x : Wire U) := blackTerm X (unitEdge_sig U) x

lemma ofWire_throughWire : ofWire X (throughWire U) = vacuumTerm := by
  unfold ofWire blackTerm; rw [retag_through_eq_empty]
  rfl

variable [Nonempty U.X]

lemma slotWindow_f (g : Skein.CylinderReparam.Interval) :
    (slotWindow U g).e.f = Prod.map id g.bandMap :=
  funext fun x => Prod.ext rfl (Subtype.ext (rescaleSlot_snd U (interval_le g) x))

lemma big (U : Manifold.Collars.OrientedManifold 2) [Nonempty U.X] :
    NondegenerateInput U.cylinder U.cylinder :=
  fun _ => .inl (cylinder_hasInterior U)

abbrev unaryDiagram {s : Skein.WeightedTangle.Boundary U.cylinder}
    (h : s = emptyBoundary U.cylinder) (f : Unary s s) :
    Context X True (vacuumStrip U) (vacuumStrip U) :=
  weightZeroContext X (f.retag (fun _ => h) h) (big U) ⟨emptyTangle _⟩ ⟨emptyTangle _⟩

lemma unaryDiagram_fill {s : Skein.WeightedTangle.Boundary U.cylinder}
    (h : s = emptyBoundary U.cylinder) (f : Unary s s)
    (x : DecoratedTangle s) :
    (unaryDiagram X h f).fill (blackTerm X h x) = blackTerm X h (applyUnary f x) := by
  subst s
  exact fill_weightZeroContext X f (big U) ⟨emptyTangle _⟩ ⟨emptyTangle _⟩ x

lemma unaryDiagram_e {s : Skein.WeightedTangle.Boundary U.cylinder}
    (h : s = emptyBoundary U.cylinder) (f : Unary s s) :
    (unaryDiagram X h f).placements () = f.placements () := rfl

section

variable [IntervalOperations] (g : OrderedPair)

abbrev joinDiagram (U : Manifold.Collars.OrientedManifold 2) (g : OrderedPair) :=
  joinOp (e := unitEdge U) (d := unitEdge U) rfl g

abbrev stackWire (x y : Wire U) : Wire U := concat x y rfl g

def AgreesOnStack (x y : Wire U) : Prop :=
  (Stack.windows U g).pair (ofWire X x) (ofWire X y) = ofWire X (stackWire g x y)

lemma throughAgreement : AgreesOnStack X g (throughWire U) (throughWire U) := by
  have e : stackWire g (throughWire U) (throughWire U) = throughWire U :=
    (constantDecoration_concat (throughWire U) g).trans (rescale_constantDecoration ..)
  unfold AgreesOnStack
  rw [e, ofWire_throughWire]
  exact WindowPair.pair_empty _

lemma west_fill (x y : Wire U) :
    (unaryDiagram X (unitEdge_sig U) (slotL (joinDiagram U g) y)).fill (ofWire X x) =
      ofWire X (stackWire g x y) :=
  unaryDiagram_fill X _ (slotL (joinDiagram U g) y) x

lemma east_fill (x y : Wire U) :
    (unaryDiagram X (unitEdge_sig U) (slotR (joinDiagram U g) x)).fill (ofWire X y) =
      ofWire X (stackWire g x y) :=
  unaryDiagram_fill X _ (slotR (joinDiagram U g) x) y

lemma west_of {x y : Wire U} (a : AgreesOnStack X g x y) :
    unaryDiagram X (unitEdge_sig U) (slotL (joinDiagram U g) y) = (Stack.windows U g).left
      (ofWire X y) := by
  apply Context.test (ofWire X x) (ofWire X x)
  · rw [unaryDiagram_e, WindowPair.left_e]
    exact Manifold.Collars.OrientedEmbedding.ext_fun
      ((joinSpec (e := unitEdge U) (d := unitEdge U) rfl g).placeL.trans (slotWindow_f _).symm)
  · rw [WindowPair.fill_left, west_fill]
    exact a.symm

lemma east_of {x y : Wire U} (a : AgreesOnStack X g x y) :
    unaryDiagram X (unitEdge_sig U) (slotR (joinDiagram U g) x) = (Stack.windows U g).right
      (ofWire X x) := by
  apply Context.test (ofWire X y) (ofWire X y)
  · rw [unaryDiagram_e, WindowPair.right_e]
    exact Manifold.Collars.OrientedEmbedding.ext_fun
      ((joinSpec (e := unitEdge U) (d := unitEdge U) rfl g).placeR.trans (slotWindow_f _).symm)
  · rw [WindowPair.fill_right, east_fill]
    exact a.symm

lemma agreesOnStack (x y : Wire U) : AgreesOnStack X g x y := by
  have a : AgreesOnStack X g x (throughWire U) := by
    unfold AgreesOnStack
    rw [← WindowPair.fill_left, ← west_of X g (throughAgreement X g), west_fill]
  unfold AgreesOnStack
  rw [← WindowPair.fill_right, ← east_of X g a, east_fill]

end

variable {A : OrdinaryTheory} {F : Skein.SpatialAlgebra.GlobalDiagram .bare}
  {w : Skein.SpatialAlgebra.IsLocal F}
variable (R : DenseEmbedding (bareTheory w) A)

section

variable {s : Skein.WeightedTangle.Boundary U.cylinder} (h : s = emptyBoundary U.cylinder)
  {x y : DecoratedTangle s}

def ofArrow (f : w.cylinderAlgebra.Hom x y) :
    StripStroke A.interpretation U := by
  subst s
  exact R.mapArrow f

section
omit [Nonempty U.X]

lemma ofArrow_route (f : w.cylinderAlgebra.Hom x y) :
    (ofArrow R h f).Route (blackTerm A.labels h x) (blackTerm A.labels h y) := by
  subst s
  exact R.route_mapArrow f

lemma ofArrow_grade (f : w.cylinderAlgebra.Hom x y) (p : Morita.Homogeneous 0 f) :
    (ofArrow R h f).grade 0 := by
  subst s
  exact R.grade_mapArrow p

lemma ofArrow_mul {z : DecoratedTangle s} (f : w.cylinderAlgebra.Hom y z)
    (g : w.cylinderAlgebra.Hom x y) :
    ofArrow R h (f ⋄ g) = ofArrow R h f * ofArrow R h g := by
  subst s
  exact R.mapArrow_mul f g

lemma ofArrow_cast {x' y' : DecoratedTangle s} (a : x = x') (b : y = y')
    (f : w.cylinderAlgebra.Hom x y) :
    ofArrow R h (castHom a b f) = ofArrow R h f := by
  cases a; cases b; rfl

lemma ofArrow_trace (j : ObjectPath x y) :
    InvertibleStroke (ofArrow R h (w.cylinderAlgebra.trace j)) := by
  subst s
  change Morita.IsInvertible (R.map (w.cylinderAlgebra.trace j))
  refine ⟨R.map (w.cylinderAlgebra.trace j.reverse), ?_, ?_⟩
  · erw [← R.map_mul, w.cylinderAlgebra.uncancels]; exact R.map_one y
  · erw [← R.map_mul, w.cylinderAlgebra.cancels]; exact R.map_one x

end

lemma ofArrow_send (p : Unary s s) (f : w.cylinderAlgebra.Hom x y) :
    ofArrow R h (w.cylinderAlgebra.send p f) = A.action.applyContext (unaryDiagram A.labels h p)
      (ofArrow R h f) := by
  subst s
  exact R.mapArrow_send p (big U) f

end

variable [IntervalOperations]

lemma ofArrow_west {x y : Wire U} (f : w.cylinderAlgebra.Hom x y) (z : Wire U) (g : OrderedPair) :
    ofArrow R (unitEdge_sig U) (w.cylinderAlgebra.span f (w.cylinderAlgebra.one z) rfl g) =
      A.action.applyContext ((Stack.windows U g).left (ofWire A.labels z))
        (ofArrow R (unitEdge_sig U) f) := by
  rw [← west_of A.labels g (agreesOnStack A.labels g x z), w.cylinderAlgebra.span_one]
  exact ofArrow_send R (unitEdge_sig U) (slotL (joinDiagram U g) z) f

lemma ofArrow_east {x y : Wire U} (z : Wire U) (f : w.cylinderAlgebra.Hom x y) (g : OrderedPair) :
    ofArrow R (unitEdge_sig U) (w.cylinderAlgebra.span (w.cylinderAlgebra.one z) f rfl g) =
      A.action.applyContext ((Stack.windows U g).right (ofWire A.labels z))
        (ofArrow R (unitEdge_sig U) f) := by
  rw [← east_of A.labels g (agreesOnStack A.labels g z x), w.cylinderAlgebra.one_span]
  exact ofArrow_send R (unitEdge_sig U) (slotR (joinDiagram U g) z) f

variable [HasMovieOperations] {K : Skein.BallOperations}
  (c : Skein.CupCap.MovieRepresentation K w.cylinderAlgebra)

def unit (x : Wire U) : StripStroke A.interpretation U :=
  ofArrow R (unitEdge_sig U) (c.cupMap x .half)

def counit (x : Wire U) : StripStroke A.interpretation U :=
  ofArrow R (unitEdge_sig U) (c.capMap x .half)

abbrev mirror (x : Wire U) : Wire U := x.mirror

def Reads {x y : Wire U} (m : Movie K x y) (u : StripStroke A.interpretation U) : Prop :=
  ofArrow R (unitEdge_sig U) (c.realize m) = u

namespace Reads

omit [Nonempty U.X] in
lemma up (x : Wire U) : Reads R c (Skein.CupCap.cupMovie K x .half) (unit R c x) :=
  rfl

omit [Nonempty U.X] in
lemma down (x : Wire U) : Reads R c (Skein.CupCap.capMovie K x .half) (counit R c x) :=
  rfl

variable {R c} {x y z x' y' : Wire U} {m : Movie K x y} {n : Movie K y z}
variable {u v : StripStroke A.interpretation U}

lemma west (h : Reads R c m u) (a : Wire U) (g : OrderedPair) :
    Reads R c (concatPathClass m (idle K a) rfl g)
      (A.action.applyContext ((Stack.windows U g).left (ofWire A.labels a)) u) := by
  unfold Reads at *
  rw [c.realize_concat, c.realize_idle, ← h]
  exact ofArrow_west R _ a g

lemma east (h : Reads R c m u) (a : Wire U) (g : OrderedPair) :
    Reads R c (concatPathClass (idle K a) m rfl g)
      (A.action.applyContext ((Stack.windows U g).right (ofWire A.labels a)) u) := by
  unfold Reads at *
  rw [c.realize_concat, c.realize_idle, ← h]
  exact ofArrow_east R a _ g

omit [Nonempty U.X] [IntervalOperations]

lemma reset (h : Reads R c m u) (a : x = x') (b : y = y') :
    Reads R c (Skein.CupCap.castEndpoints m a b) u := by
  unfold Reads
  rw [c.realize_castEndpoints, ofArrow_cast]
  exact h

lemma after (j : Reads R c n v) (h : Reads R c m u) :
    Reads R c (splice n m) (v * u) := by
  unfold Reads at *
  rw [c.realize_splice, ofArrow_mul, h, j]

lemma invertibleStroke (h : Reads R c m u) {j : ObjectPath x y}
    (r : Skein.CupCap.MovieIsotopy m (j.trace K)) :
    InvertibleStroke u := by
  unfold Reads at h
  rw [← h, c.motion r, c.realize_trace]
  exact ofArrow_trace R (unitEdge_sig U) j

end Reads

lemma depart (x : Wire U) :
    InvertibleStroke (A.action.applyContext ((Stack.windows U .early).right (ofWire A.labels x))
        (counit R c x) *
      A.action.applyContext ((Stack.windows U .late).left (ofWire A.labels x)) (unit R c x)) := by
  have a := ((Reads.up R c x).west x .late).reset (constantDecoration_concat x .late)
    (thirds x (BendDuality.mirror x) x rfl rfl)
  have b := ((Reads.down R c x).east x .early).reset rfl (concat_constantDecoration x .early)
  exact (b.after a).invertibleStroke (Skein.CupCap.snakeIsotopies.zig_rescale K x .thirds)

lemma counit_unit_invertibleStroke (x : Wire U) :
    InvertibleStroke (A.action.applyContext ((Stack.windows U .late).left
          (ofWire A.labels (BendDuality.mirror x))) (counit R c x) *
      A.action.applyContext ((Stack.windows U .early).right (ofWire A.labels (BendDuality.mirror x))) (unit R c x)) := by
  have a :=
    ((Reads.up R c x).east (BendDuality.mirror x) .early).reset (concat_constantDecoration
        (BendDuality.mirror x) .early) rfl
  have b := ((Reads.down R c x).west (BendDuality.mirror x) .late).reset
    (thirds (BendDuality.mirror x) x (BendDuality.mirror x) rfl rfl) (constantDecoration_concat (BendDuality.mirror x) .late)
  exact (b.after a).invertibleStroke (Skein.CupCap.snakeIsotopies.zag_rescale K x .thirds)

include R c in
theorem along (x : Wire U) :
    Nonempty (Duality A.transport (singleton (ofWire A.labels x))
        (singleton (ofWire A.labels (BendDuality.mirror x)))) := by
  have t : Skein.CupCap.degreeShift (unitEdge U) = 0 := sub_self _
  refine testCoevaluation A.transport _ _ (unit R c x) (counit R c x) ?_ ?_ ?_ ?_
    (depart R c x) (counit_unit_invertibleStroke R c x)
  · rw [← ofWire_throughWire, agreesOnStack A.labels .half x (BendDuality.mirror x)]
    exact ofArrow_route R (unitEdge_sig U) (c.cupMap x .half)
  · rw [← ofWire_throughWire, agreesOnStack A.labels .half (BendDuality.mirror x) x]
    exact ofArrow_route R (unitEdge_sig U) (c.capMap x .half)
  · apply ofArrow_grade R _ (c.cupMap x .half)
    have h := c.grade (Skein.CupCap.cupMovie K x .half)
    rw [Skein.CupCap.degreeLaw.cup, t] at h
    exact h
  · apply ofArrow_grade R _ (c.capMap x .half)
    have h := c.grade (Skein.CupCap.capMovie K x .half)
    rw [Skein.CupCap.degreeLaw.cap, t, neg_zero] at h
    exact h

include R c in
theorem visible (x : DecoratedTangle (emptyBoundary U.cylinder)) :
    ∃ y : DecoratedTangle (emptyBoundary U.cylinder),
      y.field = gaugePull U.cylinder.inside.toOpenManifold (flipBand U) 1 x.field ∧
      Nonempty (Duality A.transport (singleton (ClosedTerm.weightZero A.labels x))
          (singleton (ClosedTerm.weightZero A.labels y))) :=
  let z := x.retag (unitEdge_sig U).symm
  ⟨(BendDuality.mirror z).retag (unitEdge_sig U), mirror_field z, along R c z⟩

end BendDuality
end Sweep.Stack

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace Sweep.Stack

open Manifold.Gluing Set Function Skein.FramedFamily Skein.PhasedTangle
open Skein.WeightedTangle hiding Interpretation TermPath
open Skein.CylinderReparam (Intervals Interval OrderedPair)
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

variable [Skein.CylinderMovie.HasMovieOperations] [Skein.CylinderReparam.IntervalOperations] {K : Skein.BallOperations}

section

variable {A : OrdinaryTheory} {F : Skein.SpatialAlgebra.GlobalDiagram .bare}
  {w : Skein.SpatialAlgebra.IsLocal F}
variable (R : DenseEmbedding (bareTheory w) A) (c : Skein.CupCap.MovieRepresentation K
    w.cylinderAlgebra)
include R c

theorem ordinary (U : Manifold.Collars.OrientedManifold 2) [Nonempty U.X] :
    AllDualizable A.transport U := by
  apply dualizable_of_generators A (fun x : DecoratedTangle
      (emptyBoundary U.cylinder) => ClosedTerm.weightZero A.labels x)
    (R.gen _ ⟨emptyTangle _⟩)
  intro x
  obtain ⟨y, _, h⟩ := BendDuality.visible R c x
  exact ⟨_, h⟩

theorem primary (T : TwistedTheory A) (g : TensorLifting T.toTwistSystem) :
    HasDualsWithReflections T := by
  intro U _ t z
  obtain ⟨b, ⟨h⟩⟩ := IntegralDuality.allDualizable T g (ordinary R c U) z
  obtain ⟨a, s, e⟩ := h.exhibit t
  refine ⟨a, s, ?_⟩
  intro x p
  obtain ⟨y, r, k⟩ := BendDuality.visible R c x
  change IntegralDuality.reduceTerm T z = _ at p
  rw [← p] at k
  refine ⟨y, r, ?_⟩
  rw [e]
  exact IntegralDuality.reduced_like T h _ k.some

theorem tagged {B : OrdinaryTheory} {r : TheoryMap B A} (tags : WeightGrading r)
    (T : TwistedTheory B) (g : TensorLifting T.toTwistSystem)
    (U : Manifold.Collars.OrientedManifold 2) [Nonempty U.X] : HasDuals (T.transport false) U := by
  intro t z
  obtain ⟨_, ⟨h⟩⟩ :=
    IntegralDuality.allDualizable T g (WeightForgetting.allDualizable tags (ordinary R c U)) z
  obtain ⟨a, s, _⟩ := h.exhibit t
  exact ⟨a, s⟩

end

theorem dualPairs {S : Skein.SpatialAlgebra.PhasePair} {ρ : S.Reflection}
    (p : CrossingTheory ρ) (c : Skein.CupCap.MovieRepresentation K (S.cylinderAlgebra .bare)) :
    HasDualsWithReflections p.twists ∧ ∀ (U : Manifold.Collars.OrientedManifold 2) [Nonempty U.X],
      HasDuals (p.gradedTwists.transport false) U :=
  ⟨primary p.embedding c p.twists p.tensorLifting, tagged p.embedding c p.weightGrading
      p.gradedTwists p.tensorLiftingU⟩

end Sweep.Stack

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Sweep.Transport
open Skein.SpatialAlgebra Skein.CylinderMovie Skein.WeightedTangle
open Skein.SignedDisk.TangleCategory.DiskModel
attribute [local instance] Skein.BallGerm.isotopyAndCompression Skein.BallGerm.ballRealization
  hasMovieOperations Skein.CylinderReparam.intervalActions
attribute [local instance] model_respectsSide stackIso Skein.SignedDisk.Writhe.framingLaws
  Skein.SignedDisk.TangleCategory.braidsAreBricks

variable {S : PhasePair} {ρ : S.Reflection}
variable (n : Calibration Skein.SignedDisk.Cylinder.movieRealization ρ)
variable (g : Disk.Matching.DiskComparison Skein.SignedDisk.tangleCategories.tangleAction S.places)
variable (M : Skein.SignedDisk.TangleComparison Skein.SignedDisk.cylinderCategory
    Skein.SignedDisk.tanglePlacements Skein.SignedDisk.tangleCategories.tangleAction)

open Skein.WeightedTangle.Crossing

include n M in
private lemma bare_isLocal :
    DiskComposition.CompatibleWithStack (S.cylinderAlgebra .bare) (west standardFraming)
      (east standardFraming) := by
  have h :
      DiskComposition.CompatibleWithStack (Skein.SignedDisk.Cylinder.movieRealization.obj .bare)
        (west standardFraming) (east standardFraming) :=
    model.home M (Skein.SignedDisk.TangleCategory.keys (endpoints_ready false)) (Skein.SignedDisk.TangleCategory.keys (endpoints_ready true))
  intro x y l l' r r' f sl sr
  exact h.map (n.forward .bare) (fun x y => (n.fullyFaithfulOnDisks .bare _ x y).surjective) f sl sr

include n g M in
lemma twistingLaws_of_bending : SymmetricActionExists ρ where
  exists_symmetric_dot := by
    obtain ⟨a, c⟩ :=
      PortAction.DotEvaluation.exists_strandDot (s := S.isLocal .bare) g
        Skein.SignedDisk.ResolutionCube.dot_and_juxtaposition
    exact ⟨a, a.symmetric (S.isLocal .bare) (n.cupPairing .bare), c⟩
  crossingTriangles R := Skein.SignedDisk.TangleCategory.has_ordered_connectors (diskEquivalence R g) model.framing
  crossingArrow R := crossingArrow R (bare_isLocal n M)
    (Skein.SignedDisk.TangleCategory.has_ordered_connectors (diskEquivalence R g) model.framing)
  crossingRelations R := Skein.SignedDisk.TangleCategory.crossingRelations (diskEquivalence R g) model.framing
  twistRelation R := Skein.SignedDisk.TangleCategory.twistRelation model.framing (diskEquivalence R g)
  circleSplitting R := Skein.SignedDisk.TangleCategory.pairedRealization model.framing (diskEquivalence R g)

variable {M}
variable {o : PrismExtension (Skein.SignedDisk.Cylinder.movieRealization.obj .bare)}
  {atom : Skein.CouponArray.Atom} {v : Skein.CouponArray.ArrayAction}
variable {a : Skein.DiskEnhancement.RigidEnhancement Skein.SignedDisk.Placement.cylinderComparison
    M} {m : Skein.DiskEnhancement.Model v o a.lift atom}

theorem twistingLaws (s : CalibratedModel a m) : SymmetricActionExists s.reflectionData :=
  twistingLaws_of_bending s.calibration s.diskModel M

end Sweep.Transport

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace Sweep.Transport
open Skein.EnhancedSewing Skein.WeightedTangle Skein.WeightedTangle.Realization
  Skein.WeightedTangle.Realization.Twisting

attribute [local instance] Skein.CylinderMovie.hasMovieOperations
  Skein.BallGerm.isotopyAndCompression Skein.BallGerm.ballRealization
  Skein.CylinderReparam.intervalActions
attribute [local irreducible] Excision.Chamber.chamberExtension

def twistingData : EnhancedCrossingTheory Excision.Chamber.reflection :=
  enhancedCrossingTheory Excision.Chamber.reflection
    (twistingLaws Excision.Chamber.chamberExtension).exists_symmetric_dot.choose
    (twistingLaws Excision.Chamber.chamberExtension).exists_symmetric_dot.choose_spec.1
    (twistingLaws Excision.Chamber.chamberExtension).exists_symmetric_dot.choose_spec.2

def regularSystem : RegularCrossingTheory Excision.Chamber.reflection :=
  twistingData.regularTheory

end Sweep.Transport

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.lazyProjDelta false

namespace Sweep.Passage
open Skein.SpatialAlgebra Skein.WeightedTangle

attribute [local instance] Skein.CylinderMovie.hasMovieOperations
  Skein.BallGerm.isotopyAndCompression Skein.BallGerm.ballRealization
  Skein.CylinderReparam.intervalActions
attribute [local irreducible] Excision.Chamber.chamberExtension

def extendRegular (o : RegularCrossingTheory Excision.Chamber.chamberExtension.reflectionData) :
    CrossingTheory Excision.Chamber.chamberExtension.reflectionData :=
  Crossing.crossingTransport o (CollisionExtension.extensionPrinciple
      CollisionExtension.generalPositionPrinciple) Crossing.exists_framing_path
    ((Transport.twistingLaws Excision.Chamber.chamberExtension).crossingArrow o.embedding).some
    ((Transport.twistingLaws Excision.Chamber.chamberExtension).crossingTriangles o.embedding)

end Sweep.Passage

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.lazyProjDelta false

namespace Sweep.Passage

attribute [local instance] Skein.CylinderMovie.hasMovieOperations
  Skein.BallGerm.isotopyAndCompression Skein.BallGerm.ballRealization
  Skein.CylinderReparam.intervalActions
attribute [local irreducible] Excision.Chamber.chamberExtension

def system : Skein.WeightedTangle.CrossingTheory Excision.Chamber.chamberExtension.reflectionData :=
  extendRegular Transport.regularSystem

end Sweep.Passage

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Sweep

attribute [local instance] Skein.BallGerm.isotopyAndCompression Skein.BallGerm.ballRealization
  Skein.CylinderMovie.hasMovieOperations Skein.CylinderReparam.intervalActions

def bendComparison :
    Skein.CupCap.MovieRepresentation Skein.Khovanov.SignedOperations.ballOperations
      (Excision.Chamber.chamberPair.cylinderAlgebra .bare) :=
  ⟨_, Skein.SignedDisk.Cylinder.movieRealization.skeinPresentation .bare,
      Excision.Chamber.cylinderEvaluation.forward .bare⟩

theorem sweepDataOf (p : Skein.WeightedTangle.CrossingTheory Excision.Chamber.reflection) :
    SweepData p where
  linkTools := FramedLink.linkClassification
  liftOrthogonality := Excision.Phase.liftDecomposition
  reflectedDuals := (Stack.dualPairs p bendComparison).1
  liftedDuals := (Stack.dualPairs p bendComparison).2
  crossingRule := (Transport.twistingLaws Excision.Chamber.chamberExtension).crossingTriangles p.embedding
  framingShift := (Transport.twistingLaws Excision.Chamber.chamberExtension).twistRelation p.embedding
  tripleResolution := (Transport.twistingLaws Excision.Chamber.chamberExtension).crossingRelations p.embedding
  unknotSplitting := (Transport.twistingLaws Excision.Chamber.chamberExtension).circleSplitting p.embedding

end Sweep

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Sweep

section

theorem sweepData : SweepData Passage.system :=
  sweepDataOf Passage.system

/-- Bare sweeps. -/
def bareSweep : Skein.SweepTrace.Sweep Excision.chamberTheory.categories :=
  sweepData.bareSweep

end

/-- Cyclic sweeps. -/
def cyclicSweep :
    ∀ M, SweepSystem Excision.phaseLift.phased Excision.bandAdjunctions.cylinderOps M :=
  sweepData.torusSweep Excision.Phase.orbitAndCompression

theorem agreesOnTorus (M : AnnularWords.Models) :
    Skein.SweepTrace.LiftsTorusTrace Excision.phaseLift bareSweep (cyclicSweep M) :=
  sweepData.agreesOnTorus Excision.Phase.orbitAndCompression M

end Sweep

end

end OAI.Geometry.ExoticSphere
