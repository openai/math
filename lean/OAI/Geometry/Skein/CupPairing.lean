import OAI.CategoryTheory.BigradedDG.OppositeActions
import OAI.Geometry.Skein.CupCap.Adjunction
import OAI.Geometry.Skein.CylinderMovie.FrameEnds
import OAI.Geometry.Skein.CylinderMovie.GradedEvaluation
import OAI.Geometry.Skein.SpatialAlgebra.PrismExtension

/-!
Calibrated cylinder operations realize the cup pairing on boundary labels, including its degree, its
two universal properties and its behavior on mates.
-/

namespace OAI.Geometry.Skein

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory OAI.CategoryTheory.DG
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG Function
open TangleCategory EnhancedSewing FramedFamily PhasedTangle Cylinder BallGerm CylinderMovie
  CylinderReparam
open SpatialAlgebra

variable [HasMovieOperations] {K : BallOperations} {h : PhaseMode}
variable {Y : Manifold.Collars.OrientedManifold 2} {e : Cylinder.Boundary h Y}

namespace CupCap
open LittleDisks

section Parade

open Set Filter SpatialAlgebra.Transport OAI.CategoryTheory.DG.ArrowUnit
  OAI.CategoryTheory.DG.ArrowMonoid OAI.Topology.AffinePlot

variable {P : Topology.Prism} {A : CylinderAlgebra h} (c : MovieRepresentation K A)
variable {a d : Color (allSignatures h) P}

def MovieAlong {x y : ∀ p, DecoratedTangle (a.signature p)}
    (u : ∀ p, A.Hom (x p) (y p)) (r : ℝ → P) :=
  ∃ m : ∀ t, Movie K (x (r t)) (y (r t)),
    PictureFamily R unitIntervalSet m ∧ ∀ t, c.realize (m t) = u (r t)

/-- Weak family lift test. Existence of rolling lifts for pairs of points on a piece. -/
def LocallyRepresented {x y : ∀ p, DecoratedTangle (a.signature p)}
    (u : ∀ p, A.Hom (x p) (y p)) : Prop :=
  ∀ᶠ k in cover P.s, ∀ p q : k.v, MovieAlong c (a := a) u (segment k p q)

variable {c}

lemma LocallyRepresented.join {x y x' y' : ∀ p, DecoratedTangle (a.signature p)}
    {u : ∀ p, A.Hom (x p) (y p)} (hu : LocallyRepresented c (a := a) u)
    (ex : ∀ p, x p = x' p) (ey : ∀ p, y p = y' p) :
    LocallyRepresented c (a := a) (fun p => castHom (ex p) (ey p) (u p)) := by
  obtain rfl := funext ex
  obtain rfl := funext ey
  exact hu

lemma LocallyRepresented.send {x y : ∀ p, DecoratedTangle (a.signature p)}
    {u : ∀ p, A.Hom (x p) (y p)} (hu : LocallyRepresented c (a := a) u)
    (f : SpatialAlgebra.Unary a d) :
    LocallyRepresented c (a := d) (fun p => A.send (f.op p) (u p)) := by
  unfold LocallyRepresented at *
  filter_upwards [hu, f.pp] with k g wide p q
  obtain ⟨m, hm, eq⟩ := g p q
  have : T2Space R.X := inferInstanceAs (T2Space ℝ)
  refine ⟨_, hm.placeUnary (projectedSegment_unary k p q wide)
      (show IsCompact unitIntervalSet from isCompact_Icc), ?_⟩
  intro t
  rw [c.realize_pushforward, eq]

variable {M : Manifold.Collars.CollaredPiece 2} {b : Background h M}

omit [HasMovieOperations] in
private lemma transport_along_segment (A : CylinderAlgebra h)
    (k : Piece P.s) (p q : k.v)
    (x : ObjectFamily (constantColor b P)) (g : Transport.SmoothFamily k x) :
    γ A x (Transport.segment k p q 0) (Transport.segment k p q 1) =
      ofIso (A.iso (objectPathOfFamily (projectedSegment_act k p q g))) := by
  rw [segment_zero, segment_one, γ_smoothFamily A k p q g]
  exact ofIso_eq_of_eqOn A (fun _ _ => rfl)

lemma LocallyRepresented.horiz {x y : ObjectFamily (constantColor b P)}
    {u : ∀ p, A.Hom (x.get p) (y.get p)} (hu : LocallyRepresented c (a := constantColor b P) u) :
    Horizontal A x y (fun p => tag (u p)) := by
  apply horizontal_of_cover
  filter_upwards [smoothFamily_often x, smoothFamily_often y, hu] with k gx gy g p q
  obtain ⟨m, hm, eq⟩ := g p q
  rw [← segment_zero k p q, ← segment_one k p q, transport_along_segment A k p q x gx,
      transport_along_segment A k p q y gy]
  rw [← eq, ← eq, val_ofIso, val_ofIso, ← tag_mul, ← tag_mul]
  exact congrArg tag (c.along homotopyInvariance m hm).eqn.symm

lemma LocallyRepresented.compatible_with_paths {x y : ObjectFamily a}
    {u : ∀ p, A.Hom (x.get p) (y.get p)} (hu : LocallyRepresented c (a := a) u) :
    HorizontalSection A x y (fun p => tag (u p)) where
  read p := represents_tag (u p)
  test f := by
    have h := (hu.send f).horiz (x := f.apply x) (y := f.apply y)
    refine h.congr (fun p => ?_)
    exact ((unaryAt A f p).monoidMap_tag (u p)).symm

variable (c)

omit [HasMovieOperations] in
private lemma orderedPair_runs {g : P → OrderedPair} (pp : CupSystem.OrderedPairPiecewiseSmooth g) :
    ∀ᶠ k in cover P.s, ∀ p q : k.v, OrderedPair.Family R unitIntervalSet
      (g ∘ Transport.segment k p q) := by
  have run {w : P → Interval} (pw : (LittleDisk.plot ℝ).IsPlot w) :
      ∀ᶠ k in cover P.s, ∀ p q : k.v, HeightFamily R unitIntervalSet (w ∘ Transport.segment k p q) := by
    filter_upwards [pw.cover] with k h p q
    have high : HeightFamily (vec P.E) k.v (w ∘ k.i ∘ Transport.retraction k) :=
      h.admissible (fun x => congrArg (w ∘ k.i) (retracts k x))
    exact high.reparam (line_change k p q)

  filter_upwards [run pp.1, run pp.2] with k l r p q
  exact ⟨l p q, r p q⟩

lemma MovieRepresentation.locallyRepresented_cupMap [IntervalOperations] {e : BoundaryPrism h Y P}
    (x : ObjectFamily (CupSystem.boundaryColor e)) {g : P → OrderedPair}
      (pp : CupSystem.OrderedPairPiecewiseSmooth g) :
    LocallyRepresented c (a := CupSystem.boundaryColor (.unit e.src))
      (fun p => c.cupMap (x.get p) (g p)) := by
  unfold LocallyRepresented
  filter_upwards [x.pp, orderedPair_runs pp] with k gx gg p q
  have : T2Space R.X := inferInstanceAs (T2Space ℝ)
  exact c.homotopy_cupMap (projectedSegment_act k p q gx) (gg p q)
    (show IsCompact unitIntervalSet from isCompact_Icc)

end Parade

variable [IntervalOperations]

omit [HasMovieOperations] [IntervalOperations] in
lemma transfer_pair {A B : CylinderAlgebra h} (i : AlgebraMap anywhere A B)
    {M N : Manifold.Collars.CollaredPiece 2} {b : Background h M} {c : Background h N}
      (f : PhasedTangle.Unary b c)
    {x y : DecoratedTangle b} (u : A.Hom x y) {z : DecoratedTangle c}
      (w : A.Hom z (applyUnary f x)) :
    i.map trivial (A.send f u ⋄ w) =
      B.send f (i.map trivial u) ⋄ i.map trivial w := by
  rw [i.mul, i.send trivial]

lemma mate_slots (k : CylinderModels K)
    {x y : DecoratedTangle e.signature} (f : (k.obj h).Hom x y) (p : OrderedPair) :
    (k.obj h).send (slotL (CupSystem.concatReverse e p) x.mirror) f ⋄
        (MovieRepresentation.ofStandard (k.skeinPresentation h)).cupMap x p =
      (k.obj h).send (slotR (CupSystem.concatReverse e p) y) (CupCap.reflect (k.reflection h) f) ⋄
        (MovieRepresentation.ofStandard (k.skeinPresentation h)).cupMap y p := by
  have h := adjunctionLaws.mate k f p
  rw [CylinderAlgebra.span_one, CylinderAlgebra.one_span] at h
  exact h

lemma MovieRepresentation.reprLeft {A : CylinderAlgebra h} (c : MovieRepresentation K A)
    (x y : DecoratedTangle e.signature) (p : OrderedPair) :
    Bijective (fun f : A.Hom x y =>
      A.send (slotL (CupSystem.concatReverse e p) x.mirror) f ⋄ c.cupMap x p) := by
  have h := adjunctionLaws.left c x y p
  simp_rw [A.span_one] at h
  exact h

lemma MovieRepresentation.reprRight {A : CylinderAlgebra h} (c : MovieRepresentation K A)
    (x : DecoratedTangle e.signature) (y : DecoratedTangle e.rev.signature) (p : OrderedPair) :
    Bijective (fun f : A.Hom x.mirror y =>
      A.send (slotR (CupSystem.concatReverse e p) x) f ⋄ c.cupMap x p) := by
  have h := adjunctionLaws.right c x y p
  simp_rw [A.one_span] at h
  exact h

end CupCap

open CupCap

namespace SpatialAlgebra.Calibration

variable {S : PhasePair} {r : S.Reflection} {k : CylinderModels K} (n : Calibration k r)

def cylinderCalibration (h : PhaseMode) : MovieRepresentation K (S.cylinderAlgebra h) :=
  ⟨_, k.skeinPresentation h, n.forward h⟩

omit [HasMovieOperations] in
lemma reflect_forgetfulAutomorphism {x y : DecoratedTangle e.signature}
    (f : (S.cylinderAlgebra h).Hom x y) :
    CupSystem.reflect (r.mirror h) f = CupCap.reflect (r.cylinderReflection h) f := by
  exact DFunLike.congr_fun (mapH_comp _ _) f

lemma forgetfulAutomorphism_forward {x y : DecoratedTangle e.signature} (f : (k.obj h).Hom x y) :
    CupSystem.reflect (r.mirror h) ((n.forward h).map trivial f) =
      (n.forward h).map trivial (CupCap.reflect (k.reflection h) f) := by
  rw [reflect_forgetfulAutomorphism, CupCap.reflect, CupCap.reflect, ← n.cylinderReflection]
  exact ((n.forward h).send trivial trivial e.flip ((k.reflection h).map f)).symm

variable [IntervalOperations]

lemma mate_plate {e : Cylinder.Boundary h Manifold.Collars.planeDisk}
    {x y : DecoratedTangle e.signature}
    (f : (S.cylinderAlgebra h).Hom x y) (p : OrderedPair) :
    (S.cylinderAlgebra h).send (slotL (CupSystem.concatReverse e p) x.mirror) f ⋄
        (n.cylinderCalibration h).cupMap x p =
      (S.cylinderAlgebra h).send (slotR (CupSystem.concatReverse e p) y)
        (CupSystem.reflect (r.mirror h) f) ⋄ (n.cylinderCalibration h).cupMap y p := by
  obtain ⟨g, hg⟩ := (n.fullyFaithfulOnDisks h e.signature x y).2 f
  change (n.forward h).map trivial g = f at hg
  subst f
  rw [n.forgetfulAutomorphism_forward]
  have eq := congrArg ((n.forward h).map trivial) (mate_slots k g p)
  exact (transfer_pair (n.forward h) (slotL (CupSystem.concatReverse e p) x.mirror) g
    ((MovieRepresentation.ofStandard (k.skeinPresentation h)).cupMap x p)).symm.trans
    (eq.trans (transfer_pair (n.forward h) (slotR (CupSystem.concatReverse e p) y)
      (CupCap.reflect (k.reflection h) g) ((MovieRepresentation.ofStandard (k.skeinPresentation h)).cupMap y p)))

omit [HasMovieOperations] [IntervalOperations] in
lemma reclip_join {M : Manifold.Collars.CollaredPiece 2} {b : Background h M}
    {x y x' y' : DecoratedTangle b}
    (ex : x = x') (ey : y = y') (f : (S.cylinderAlgebra h).Hom x y) :
    CupSystem.castEndpoints (F := S.globalDiagram h) ex ey f = castHom ex ey f := by
  cases ex; cases ey; rfl

def cupPairing (h : PhaseMode) : CupSystem (r.mirror h) where
  cup := (n.cylinderCalibration h).cupMap
  gr := adjunctionLaws.gr (n.cylinderCalibration h)
  reprLeft x y := (n.cylinderCalibration h).reprLeft x y _
  reprRight x y := (n.cylinderCalibration h).reprRight x y _
  mate f := n.mate_plate f _
  quarter x y e := by
    rw [reclip_join]
    exact adjunctionLaws.quarter (n.cylinderCalibration h) x y e

  one b := by
    rw [reclip_join]
    exact (n.cylinderCalibration h).cupMap_constantDecoration b _
  horizontal x y a foot hf hx hy := by
    rw [reclip_join]
    exact adjunctionLaws.horizontal (n.cylinderCalibration h) x y _ a foot hf hx hy
  transport x g pp s t hs ht := by
    have b := ((n.cylinderCalibration h).locallyRepresented_cupMap x pp).join hs ht
    obtain ⟨w, hw⟩ := (S.isLocal h).sample_onto (x := s) (y := t) _ b.compatible_with_paths
    refine ⟨w, fun p => ?_⟩
    rw [reclip_join]
    exact hw p

end SpatialAlgebra.Calibration

end

end OAI.Geometry.Skein
