import OAI.Geometry.ExoticSphere.Sweep.MotionInvariance
import OAI.Geometry.ExoticSphere.Sweep.OrientedCore
import OAI.Geometry.ExoticSphere.Sweep.PairTrace
import OAI.Geometry.ExoticSphere.Sweep.ProductCoordinates
import OAI.Geometry.ExoticSphere.Sweep.TorusTrace
import OAI.Geometry.ExoticSphere.Sweep.VacuumNormalization

/-!
Fit the two integral side bends to a dual pair and identify the graph value with the trace of a
ring.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false
namespace Sweep.Graph
open Manifold.Gluing _root_.Topology Filter Set Function
open scoped _root_.Manifold ContDiff
open _root_.OAI.Geometry.ExoticSphere.Sweep.Decomposition Skein Skein.TangleCategory Skein.FramedFamily Skein.PhasedTangle
  Skein.WeightedTangle Skein.FramedInsertion Skein.FramedInsertion.DiskCylinders

open Skein.CylinderMovie

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
set_option backward.isDefEq.lazyProjDelta false

namespace PairTrace

open FramedRing (ann tor)
open PosedTrace
open Sweep (OrderedTriple)
open Skein.FramedCurve (spin)
open OppositeRingMotions (middleTime)
local notation "Tr" => Interval
local notation "Iₕ" => Topology.Prism.interval

attribute [local instance] nonemptyAnnulus tor_compact
open Skein.SpatialAlgebra Skein.SweepTrace
variable {O : OrdinaryTheory} {T : TwistedTheory O}

lemma nestedFamilies (x : ClosedPath T.labels True (fun _ : Iₕ => stripSite) 0 1)
    (h : SlopeAndRay.HoldsAfterReduction T x.lo x.lo)
    (u : Arrow T.integral stripSite) (route : u.Route x.lo x.hi) (g : u.grade 0) :
    ∃ c : ℂ, u = c • (T.transport false).transportId x := by
  have grade : ((T.transport false).transportId x.symm * u).grade 0 :=
    add_zero (0 : Degree) ▸ Arrow.grade_mul ((T.transport false).grade_transportId _) g
  obtain ⟨c, k⟩ := h.line_self (((T.transport false).route_transportId x.symm).mul route) grade
  have e := congrArg ((T.transport false).transportId x * ·) k
  rw [←mul_assoc, (T.transport false).transportId_cancel', ← route.2, Interpretation.idArrow_mul,
    Arrow.smul_right] at e
  exact ⟨c, e.trans (congrArg _ (T.integral.mul_idArrow ((T.transport false).transportId x)))⟩

namespace GraphRealization

variable {p : Configuration tor} {m : Pose p} (d : GraphRealization m)

abbrev IntegralDualPair (T : TwistedTheory O) :=
  DualPair T.integral d.t (d.movingRingTerm T.labels)

lemma inner (N : RingBounds T) {i j : Tr} (h : i ≤ j) :
    SlopeAndRay.HoldsAfterReduction T ((Sweep.inside ann j i).up (d.movingRingTerm T.labels))
      ((Sweep.inside ann j i).up (d.movingRingTerm T.labels)) := by
  have e := Interval.inv_le h
  apply N.one _ _ (d.annularMovingRing_annular.rescaleHeight e)
  rw [← FramedRing.carry_tuckA d.annularMovingRing_annular e]
  exact (d.coloredLink_movingRingTerm T.labels).up _

lemma scale (N : RingBounds T) (D : d.IntegralDualPair T) :
    ∃ c, D.ScaledSnake (T.transport false) c := by
  refine nestedFamilies _ ?_ _ ?_ (D.snake_grade _)
  · rw [OrderedTriple.directPath_lo]
    exact d.inner N d.t.rh
  · rw [OrderedTriple.directPath_lo, OrderedTriple.directPath_hi]
    exact D.snake_route _

variable [HasMovieOperations] {K : BallOperations} {B : Graph.MovieEvaluation K O}
  {W : CollisionTransport T}
    {S : PhasePair} {F : SweepTrace.Sweep S.places}
    {R : DenseEmbedding (bareTheory (S.isLocal .bare)) O}

abbrev CompatibleDual (B : Graph.MovieEvaluation K O) (W : CollisionTransport T)
    (D : d.IntegralDualPair T) :=
  D.spectator = d.spectatorTerm T.labels ∧
    ComputesTrace B W d.admissibleGraph d.westward d.eastward d.pairSweep D.eta D.eps

lemma exists_compatibleDual (C : VacuumComparison B.toMovieEvaluation F R) :
    ∃ D, d.CompatibleDual B W D := by
  obtain ⟨u, v, h⟩ := d.sides B W
  obtain ⟨q, l, r⟩ := h.levels C
  exact ⟨⟨d.spectatorTerm T.labels, u, v, ⟨h.bendEndpoints.start, h.bendEndpoints.birth.eq
          (d.growing T.labels)⟩,
    ⟨h.bendEndpoints.death.eq (d.waning T.labels), h.bendEndpoints.finish⟩, (0, q), rfl, l, r⟩, rfl, h⟩

variable {d} {D : d.IntegralDualPair T}

lemma CompatibleDual.clean (h : d.CompatibleDual B W D) :
    T.reducedArrow (D.traceStroke (T.transport false) (sweepRegion T.labels (vacuumSite tor))
        (d.slackVacuumSite T.labels).admissibleInterval (d.ascendsVacuumSite _)) =
      B.evaluate (vacuumMovie K d.g) := by
  have f : CarriesFrame (vacuumSite tor)
      ((sweepRegion T.labels (vacuumSite tor)).sweepPath (d.slackVacuumSite T.labels).admissibleInterval D.spectator (d.ascendsVacuumSite _))
      d.pairSweep := by
    rw [h.1]; exact d.motion_carriesFrame _ _
  exact h.2.clean f

lemma CompatibleDual.total (h : d.CompatibleDual B W D) :
    D.localize.traceStroke W.toTransport (sweepRegion T.labels (standardSurface p))
      (d.slackStandardSurface T.labels).admissibleInterval (d.ascends _) =
      d.admissibleGraph.total B W := by
  have f : CarriesFrame (standardSurface p)
      ((sweepRegion T.labels (standardSurface p)).sweepPath (d.slackStandardSurface T.labels).admissibleInterval D.spectator (d.ascends _))
      d.pairSweep := by
    rw [h.1]; exact d.motion_carriesFrame _ _
  exact h.2.total f

end GraphRealization
end PairTrace
end Sweep.Graph

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false
namespace Sweep.Graph
open Manifold.Gluing _root_.Topology Filter Set Function
open scoped _root_.Manifold ContDiff
open _root_.OAI.Geometry.ExoticSphere.Sweep.Decomposition Skein Skein.TangleCategory Skein.FramedFamily Skein.PhasedTangle
  Skein.WeightedTangle Skein.FramedInsertion Skein.FramedInsertion.DiskCylinders

open Skein.CylinderMovie

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
set_option backward.isDefEq.lazyProjDelta false

namespace PairTrace

open FramedRing (ann tor)
open PosedTrace
open Sweep (OrderedTriple)
open Skein.FramedCurve (spin)
open OppositeRingMotions (middleTime)

attribute [local instance] nonemptyAnnulus tor_compact
open Skein.SpatialAlgebra Skein.SweepTrace FramedLink

/-- `BasedLoopClass` in the base of a strip. -/
def orientedLoop (hand : Bool) : BasedLoopClass ann.X :=
  ⟨(1, 0), orientedCoreLoop hand⟩

private def reverseBand : C(ann.X, ann.X) :=
  ⟨Prod.map id EnhancedSewing.reverseBand,
    continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd).neg.subtype_mk _)⟩

private lemma center (y) : reverseBand (y, 0) = (y, 0) :=
  Prod.ext rfl (Subtype.ext neg_zero)

private lemma twist (hand : Bool) :
    postBasedLoopClass reverseBand (orientedLoop hand) = orientedLoop hand := by
  obtain ⟨y, h⟩ :
      ∃ y : unitInterval → Circle,
        RepresentsPath (fun u => (y u, 0)) (orientedCoreLoop hand) := by
    have w : RepresentsPath (fun u => (roundPath u, 0)) generator :=
      RepresentsPath.mk (roundPath.map (continuous_id.prodMk continuous_const))
    cases hand
    · exact ⟨_, w.symm⟩
    · exact ⟨_, w⟩
  have k := h.map reverseBand
  erw [show reverseBand ∘ (fun u => (y u, 0)) = (fun u => (y u, 0)) from
    funext (fun _ => center _)] at k
  exact k.basedLoopClass h

abbrev torusSite (p : BoundaryPoints tor.cylinder) : Site := ⟨_, p⟩

variable {S : PhasePair}

lemma reading (F : SweepTrace.Sweep S.places) (p : BoundaryPoints tor.cylinder)
    (a : (torusSite p).obj) (hand : Bool) :
    F.trace (FramedRing.torusChart.strip (s := torusSite p)) a (orientedLoop hand).2 =
      F.trace (torusEmbedding AnnularWords.models p) a (orientedCoreLoop hand) :=
  (F.restrict _ (torusEmbedding AnnularWords.models p) reverseBand (fun _ _ => rfl)
    a (orientedLoop hand).2).trans (congrArg
      (fun d : BasedLoopClass ann.X => F.trace (torusEmbedding AnnularWords.models p) a d.2) (twist hand))

namespace GraphRealization
variable {p : Configuration tor} {m : Pose p} (d : GraphRealization m)

lemma tells :
    RepresentsLink ann.cylinder.inside d.annularMovingRing.annularFrame
      [centerLoop (orientedLoop m.hand)] := by
  have e : orientedCoreLoop m.hand =
      if d.annularMovingRing.det < 0 then generator else generator.symm := by
    rw [d.annularMovingRing_det]
    simp [orientedCoreLoop, Pose.hand, mul_neg_iff, d.t.l.pos, d.t.l.pos.not_gt]
  rw [orientedLoop, e]
  exact d.annularMovingRing_annular.represents_centralLoop

lemma face : faceSign d.g = !m.hand := by
  rw [faceSign, d.sweep.mark, Pose.hand]
  have k : 0 < (d.g.timeWeight*m.b) * (m.a*m.b) := by
    rw [show _ * (m.a*m.b) = (d.g.timeWeight*m.a) * (m.b*m.b) by ring]
    exact mul_pos d.sweep.direction_agrees (mul_self_pos.mpr m.b_ne_zero)
  rcases mul_pos_iff.mp k with ⟨a,b⟩|⟨a,b⟩
  · simp [a, b.not_gt]
  · simp [a.not_gt, b]

private lemma turn (F : SweepTrace.Sweep S.places) :
    (F.trace (FramedRing.torusChart.strip (s := VacuumNormalization.torusSite.site))
        VacuumNormalization.emptyWire.tangle
      (orientedLoop m.hand).2 0).val =
      vacuumCoeff F (faceSign d.g) := by
  have h :=
    reading F (VacuumNormalization.torusSite.site.p) VacuumNormalization.emptyWire.tangle m.hand
  erw [h, d.face, vacuumCoeff]
  cases m.hand <;> rfl

variable [HasMovieOperations] {K : BallOperations} {O : OrdinaryTheory} {T : TwistedTheory O}
    {B : Graph.MovieEvaluation K O} {W : CollisionTransport T} {F : SweepTrace.Sweep S.places}
    {R : DenseEmbedding (bareTheory (S.isLocal .bare)) O}
    {H : LaurentExpansion R T}

variable {d} {D : d.IntegralDualPair T}

lemma CompatibleDual.vacuum
    (h : d.CompatibleDual B W D) (localAgreement : AgreesLocally F H W)
    {c : ℂ} (scale : D.ScaledSnake (T.transport false) c) :
    B.evaluate (vacuumMovie K d.g) = c • R.mapArrow (vacuumCoeff F (faceSign d.g)) := by
  rw [← d.turn F, ← h.clean]
  exact localAgreement.regular (a := VacuumNormalization.emptyWire.tangle) (c := FramedRing.torusChart)
    (d.coloredLink_movingRingTerm T.labels) d.tells (d.slackVacuumSite T.labels) (d.ascendsVacuumSite _) scale

lemma CompatibleDual.identify
    (h : d.CompatibleDual B W D) (localAgreement : AgreesLocally F H W)
    (C : VacuumComparison B.toMovieEvaluation F R)
    {c : ℂ} (scale : D.ScaledSnake (T.transport false) c) :
    c = 1 ∧ C.vacuumValue (faceSign d.g) = vacuumCoeff F (faceSign d.g) := by
  obtain ⟨_, _, i⟩ := snap_movieInterval d.g
  exact C.vacuum_evaluation i ((i.mark _).trans (h.vacuum localAgreement scale))

omit [HasMovieOperations] in

lemma fan
    (localAgreement : AgreesLocally F H W)
    (D : d.IntegralDualPair T) (scale : D.ScaledSnake (T.transport false) 1)
    (x : DecoratedTangle (edge p).signature)
    (eq : bareWire (s := throughSite p) (throughWire p).tangle = x)
    (slack : (bareRegion T FramedRing.torusChart x).CanEnlarge d.t.hull) :
    ∃ u : T.laurentHom x x,
      D.localize.traceStroke W.toTransport (bareRegion T FramedRing.torusChart x)
        slack.admissibleInterval
        ((d.coloredLink_movingRingTerm T.labels).admissibleSweepTerm x FramedRing.torusChart one_ne_zero) =
          T.arrow x x u ∧
      ∀ n, H.expand u n = Morita.castEnd (A := actual (S.globalDiagram .bare) (edge p).signature) eq
        (F.trace (torusEmbedding AnnularWords.models (throughSite p).p) (throughWire p).tangle
            (orientedCoreLoop m.hand) n).val := by
  subst x
  obtain ⟨u, h, q⟩ :=
    localAgreement.scale (s := throughSite p) (a := (throughWire p).tangle) (c := FramedRing.torusChart)
    (d.coloredLink_movingRingTerm T.labels) d.tells slack (DualPair.bareSweep_scale W scale)
  refine ⟨u, h, fun n => ?_⟩
  erw [← reading F, q, one_smul]
  rfl

theorem bendTrace_expansion
    (d : GraphRealization m)
    (localAgreement : AgreesLocally F H W)
    (C : VacuumComparison B.toMovieEvaluation F R)
    (N : RingBounds T) :
    C.vacuumValue (!m.hand) = vacuumCoeff F (!m.hand) ∧
    ∃ u : T.laurentHom (throughWire p) (throughWire p),
      d.admissibleGraph.total B W = T.arrow _ _ u ∧
      ∀ n, H.expand u n = (theta F p m.hand n).val := by
  obtain ⟨D, h⟩ := d.exists_compatibleDual (W := W) C
  obtain ⟨c, k⟩ := d.scale N D
  obtain ⟨rfl, bell⟩ := h.identify localAgreement C k
  obtain ⟨u, e, q⟩ :=
    fan localAgreement D k (throughWire p) (PosedTrace.through_eq p) (d.slackStandardSurface T.labels)
  exact ⟨d.face ▸ bell, u, h.total.symm.trans e,
    fun n => (q n).trans (toThroughEnd_cls _).symm⟩

end GraphRealization
end PairTrace
end Sweep.Graph

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false
namespace Sweep.Graph
open Manifold.Gluing _root_.Topology Filter Set Function
open scoped _root_.Manifold ContDiff
open _root_.OAI.Geometry.ExoticSphere.Sweep.Decomposition Skein Skein.TangleCategory Skein.FramedFamily Skein.PhasedTangle
  Skein.WeightedTangle Skein.FramedInsertion Skein.FramedInsertion.DiskCylinders

open Skein.CylinderMovie

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
set_option backward.isDefEq.lazyProjDelta false

namespace PairTrace

open FramedRing (ann tor)
open PosedTrace
open Sweep (OrderedTriple)
open Skein.FramedCurve (spin)
open OppositeRingMotions (middleTime)
local notation "Tr" => Interval
local notation "Iₕ" => Topology.Prism.interval

open Skein.SpatialAlgebra Skein.SweepTrace

variable {p : Configuration tor}

lemma ring_push_eq {i : Tr} (h : i.Short) {s a b}
    (f : (axisRing 0 s (i.r*a) b).Annular) :
    Skein.FramedCurve.pushFrame (stripWindow i).e (axisRing 0 s (i.r*a) b).annularFrame =
      (axisRing i.c s a b).torusFrame := by
  have x : (axisRing 0 s (i.r*a) b).inset i = axisRing i.c s a b :=
    FramedRing.ext (mean_eq _) rfl
      (by
        change i.r⁻¹ • ((i.r*a) • _) = a • _
        rw [smul_smul, inv_mul_cancel_left₀ i.pos.ne'])
      rfl
  exact (FramedRing.carry_chartAt f h).trans (congrArg FramedRing.torusFrame x)

variable (m : Pose p)

lemma localMovingRing_annular : m.localMovingRing.Annular :=
  ⟨(0 : Band).property, m.height, by
    rw [Pose.localMovingRing, pinDet]
    exact mul_ne_zero (mul_ne_zero m.k.pos.ne' m.a_ne_zero) m.b_ne_zero⟩

lemma spectatorFits : m.spectatorA.Annular :=
  ⟨(0 : Band).property, level_neg m, by
    rw [Pose.spectatorA, pinDet]
    exact mul_ne_zero (mul_ne_zero m.k.pos.ne' m.a_ne_zero) (neg_ne_zero.mpr m.b_ne_zero)⟩

lemma heights_ne : m.localMovingRing.s ≠ m.spectatorA.s := by
  change m.s ≠ -m.s
  intro h
  apply m.height_ne_zero
  linarith

lemma heights_ne_path :
    Skein.FramedCurve.pushFrame (stripWindow m.k).e (m.localMovingRing.annularFrame + m.spectatorA.annularFrame) =
      path m 0 := by
  rw [Skein.FramedCurve.pushesFrame_add, path, pairMotion_zero]
  exact congrArg₂ (· + ·) (ring_push_eq m.short (localMovingRing_annular m))
    (ring_push_eq m.short (spectatorFits m))

variable {X : Labels}

lemma path_coloredLink {z : ClosedTerm X True stripSite}
    (h : Inset (stripWindow m.k) z (path m 0)) :
    Sweep.ColoredLink z 1 (m.localMovingRing.annularFrame + m.spectatorA.annularFrame) := by
  rw [Inset, ← heights_ne_path, (Skein.FramedCurve.PushesFrame.canonical _ _).back'] at h
  exact h

lemma path_end : path m 1 = path m 0 :=
  (pairMotion_one ..).trans (pairMotion_zero ..).symm

lemma path_pair (u : Iₕ) :
    path m u = (m.movingRing u.val).torusFrame + m.spectator.torusFrame := by
  rw [path, pairMotion, glide_self]
  rfl

lemma races {x : BackgroundPath X False (standardSurface p)}
    (hx : CarriesFrame (standardSurface p) x (path m)) :
    FollowsPair m x where
  plain t := (hx t).plain
  black t := (congrFun (hx t).weightedFrame _).trans ((standardSurface p).stack_zero _)
  pair t := (congrFun (hx t).weightedFrame _).trans (((standardSurface p).stack_1 _).trans (path_pair m t))
  off t _ a b := (congrFun (hx t).weightedFrame _).trans ((standardSurface p).stack_off _ a b)

lemma tube : PosedTrace.Tube p m.k ((interval_avoidsMarks m).vacuumInsertionContext X) :=
  ⟨rfl, (interval_avoidsMarks m).weightedFrame X, (interval_avoidsMarks m).plain X,
      (interval_avoidsMarks m).empty X⟩

attribute [local instance] tor_compact

variable {m} [HasMovieOperations] {O : OrdinaryTheory} {T : TwistedTheory O}
    {K : BallOperations} {B : Graph.MovieEvaluation K O} {W : CollisionTransport T}
    {S : PhasePair} {F : SweepTrace.Sweep S.places}
    {R : DenseEmbedding (bareTheory (S.isLocal .bare)) O}

theorem GraphRealization.loop (d : GraphRealization m)
    (C : VacuumComparison B.toMovieEvaluation F R) (N : RingBounds T) :
    Nonempty (RingSweepFactorization W m (d.admissibleGraph.total B W)) := by
  obtain ⟨u, v, q⟩ := d.center B W
  have kite := path_coloredLink m q.bendEndpoints.birth
  have death : v.src = u.tgt := by
    have h := q.bendEndpoints.death
    rw [path_end] at h
    exact h.eq q.bendEndpoints.birth
  obtain ⟨left, right⟩ := q.integralBends C rfl death
    (N.two _ _ _ (localMovingRing_annular m) (spectatorFits m) (heights_ne m) kite)
  obtain ⟨x, hx, price⟩ := q.evaluate
  exact ⟨_, PairTrace.tube m, _, kite, x, races m hx,
    (q.bendEndpoints.enters hx _).symm,
    ((q.bendEndpoints.exits hx _).symm.trans (congrArg _ death)),
    u, v, left, right, price.symm⟩

end PairTrace
end Sweep.Graph

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false
namespace Sweep.Graph
open Manifold.Gluing _root_.Topology Filter Set Function
open scoped _root_.Manifold ContDiff
open _root_.OAI.Geometry.ExoticSphere.Sweep.Decomposition Skein Skein.TangleCategory Skein.FramedFamily Skein.PhasedTangle
  Skein.WeightedTangle Skein.FramedInsertion Skein.FramedInsertion.DiskCylinders

open Skein.CylinderMovie

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
set_option backward.isDefEq.lazyProjDelta false

namespace PairTrace

open FramedRing (ann tor)
open PosedTrace
open Sweep (OrderedTriple)
open Skein.FramedCurve (spin)
open OppositeRingMotions (middleTime)
local notation "Tr" => Interval

attribute [local instance] tor_compact
open Skein.SpatialAlgebra Skein.SweepTrace

lemma clearTrack (p : Configuration tor) : ∃ k : Tr, k.Short ∧ Clear p k := by
  let s := Prod.snd '' (p.sites : Set tor.X)
  have f : s.Finite := p.sites.finite_toSet.image _
  obtain ⟨_, ⟨u, _, rfl⟩, h⟩ := ((Set.Infinite.image
    (Manifold.PlanarIsotopy.spin_bijIco 0).injOn (Set.Ico_infinite (by norm_num))).sdiff f).nonempty
  obtain ⟨l, r, ⟨lu, ur⟩, e⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (Manifold.PlanarIsotopy.spin_continuous.continuousAt (f.isClosed.isOpen_compl.mem_nhds h))
  obtain ⟨k, a, b⟩ := Interval.inside (lt_min (lu.trans ur) (show l < l+1 by linarith))
  rw [lt_min_iff] at b
  refine ⟨k, Interval.short_iff.mpr (by linarith [b.2]), ?_⟩
  rintro z hz ⟨x, hx, n⟩
  exact e (show x ∈ Ioo l r from ⟨a.trans_le hx.1, hx.2.trans_lt b.1⟩)
    ⟨z, hz, n.symm⟩

lemma pose (p : Configuration tor) {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ m : Pose p, m.a = a ∧ m.b = b := by
  obtain ⟨k, h, c⟩ := clearTrack p
  exact ⟨⟨k, 1/2, a, b, h, c, by constructor <;> norm_num, by norm_num, ha, hb⟩, rfl, rfl⟩

lemma poseFor (p : Configuration tor) (hand : Bool) :
    ∃ m : Pose p, m.hand = hand := by
  obtain ⟨m, a, b⟩ := pose p one_ne_zero
    (b := if hand then -1 else 1) (by cases hand <;> norm_num)
  refine ⟨m, ?_⟩
  rw [Pose.hand, a, b]
  cases hand <;> norm_num

abbrev graphOrientation := FramedInsertion.Graph tor.toOpenManifold

def leads (g : graphOrientation) := decide (g.timeWeight * g.depthWeight < 0)

variable {p : Configuration tor} {m : Pose p}

lemma exists_depth_zero_orientation (p : Configuration tor) (hand : Bool) :
    ∃ g : graphOrientation, AdmissibleGraph (standardSurface p) g ∧ leads g = hand ∧ g.depth =
      0 := by
  obtain ⟨m, rfl⟩ := poseFor p hand
  obtain ⟨d⟩ := graphRealization m
  let g := { d.g with depth := 0, timeWeight := m.a, depthWeight := m.b,
                      timeWeight_ne_zero := m.a_ne_zero, depthWeight_ne_zero := m.b_ne_zero }
  exact ⟨g, ⟨d.admissibleGraph.finite, d.admissibleGraph.unmarked⟩, rfl, rfl⟩

lemma leads_switch {q : Configuration tor} (P : GraphPlacement (standardSurface p)
      (standardSurface q))
    (g : graphOrientation) (h : g.depth = 0) :
    leads (P.transportGraph g) = switch P.band (leads g) := by
  change decide (g.timeWeight * (g.depthWeight / bandDerivative P.band g.depth) < 0) =
    if 0 < bandDerivative P.band 0 then leads g else !leads g
  rw [h, ← mul_div_assoc]
  have n := bandDerivative_ne (localDiffeoAt_diffeo P.band 0)
  have a := mul_ne_zero g.timeWeight_ne_zero g.depthWeight_ne_zero
  unfold leads
  rcases n.lt_or_gt with l|l <;> rcases a.lt_or_gt with b|b <;>
    simp [div_neg_iff, l, b, l.not_gt, b.not_gt]

private lemma inhabitedConf : Nonempty (Configuration tor) :=
  ⟨∅, fun x hx => (Finset.notMem_empty x hx).elim⟩

local instance nonemptyTorus : Nonempty tor.X := ⟨(1,1)⟩

variable [HasMovieOperations] {K : BallOperations} {O : OrdinaryTheory} {T : TwistedTheory O}
    {B : Graph.MovieEvaluation K O} {W : CollisionTransport T}
    {S : PhasePair} {F : SweepTrace.Sweep S.places}
    {R : DenseEmbedding (bareTheory (S.isLocal .bare)) O}
    {H : LaurentExpansion R T}

lemma agreesOnVacuum
    (localAgreement : AgreesLocally F H W)
    (C : VacuumComparison B.toMovieEvaluation F R)
    (N : RingBounds T) :
    C.AgreesOnVacuum := by
  intro pos
  obtain ⟨p⟩ := inhabitedConf
  obtain ⟨m, h⟩ := poseFor p (!pos)
  obtain ⟨d⟩ := graphRealization m
  simpa only [h, Bool.not_not] using (d.bendTrace_expansion localAgreement C N).1

abbrev RealizesCoefficients (F : SweepTrace.Sweep S.places) (H : LaurentExpansion R T)
    (fn : TorusEndFamily T) :=
  ∀ p hand n, H.expand (fn p hand) n = (theta F p hand n).val

variable
    (localAgreement : AgreesLocally F H W)
    (C : VacuumComparison B.toMovieEvaluation F R)
    (N : RingBounds T)
include localAgreement C N

lemma realizesCoefficients : ∃ fn, RealizesCoefficients F H fn := by
  suffices ∀ p hand, ∃ u : T.laurentHom (throughWire p) (throughWire p),
      ∀ n, H.expand u n = (theta F p hand n).val by
    choose f hf using this
    exact ⟨f, hf⟩
  intro p hand
  obtain ⟨m, rfl⟩ := poseFor p hand
  obtain ⟨d⟩ := graphRealization m
  obtain ⟨u, _, k⟩ := (d.bendTrace_expansion localAgreement C N).2
  exact ⟨u, k⟩

variable {fn : TorusEndFamily T} (chirp : RealizesCoefficients F H fn)
include chirp

lemma traced (d : GraphRealization m) :
    d.admissibleGraph.total B W = T.arrow _ _ (fn p m.hand) := by
  obtain ⟨u, tag, k⟩ := (d.bendTrace_expansion localAgreement C N).2
  have : u = fn p m.hand :=
    H.injective _ _ (Algebra.LaurentSeriesAtInfinity.ext (fun n => (k n).trans (chirp _ _ n).symm))
  exact this ▸ tag

lemma traces (g : graphOrientation) (sg : AdmissibleGraph (standardSurface p) g) :
    sg.total B W = T.arrow _ _ (fn p (leads g)) := by
  obtain ⟨m, a, b⟩ := pose p g.timeWeight_ne_zero g.depthWeight_ne_zero
  obtain ⟨d⟩ := graphRealization m
  have l : m.hand = leads g := by rw [Pose.hand,a,b]; rfl
  rw [← l, ← traced localAgreement C N chirp d]
  exact (AdmissibleGraph.together B W d.admissibleGraph sg
    (a ▸ d.sweep.direction_agrees)
    (by rw [d.sweep.mark,b]; exact mul_self_pos.mpr g.depthWeight_ne_zero)).symm

lemma draws {q : Configuration tor} (P : GraphPlacement (standardSurface p) (standardSurface q))
    (hand : Bool) :
    P.draw (T.arrow _ _ (fn p hand)) =
      T.arrow _ _ (fn q (switch P.band hand)) := by
  obtain ⟨g, sg, rfl, z⟩ := exists_depth_zero_orientation p hand
  rw [← traces localAgreement C N chirp g sg, P.total,
    traces localAgreement C N chirp (P.transportGraph g) _, leads_switch P g z]

lemma realizesTrace : PosedTrace.RealizesTrace W fn where
  grade p hand := by
    obtain ⟨m, rfl⟩ := poseFor p hand
    obtain ⟨d⟩ := graphRealization m
    have k := (d.center B W).total_grade C
    rw [traced localAgreement C N chirp d] at k
    exact k
  loop m := by
    obtain ⟨d⟩ := graphRealization m
    rw [← traced localAgreement C N chirp d]
    exact d.loop C N
  chart {p q} op _ sends f g fg bi hand := by
    obtain ⟨P, rfl⟩ :=
      GraphPlacement.make (b := standardSurface p) (c := standardSurface q) op sends f g fg bi
    have k : (P.band : Band → Band) = g :=
      funext fun u => congrArg Prod.snd
        (congrFun (P.prod_eq.symm.trans fg) (nonemptyTorus.some, u))
    rw [← k]
    exact draws localAgreement C N chirp P hand

omit chirp in
lemma traceComparison : Nonempty (TraceComparison F H W) :=
  let ⟨f, h⟩ := realizesCoefficients localAgreement C N
  ⟨f, realizesTrace localAgreement C N h, h⟩

end PairTrace
end Sweep.Graph

end

end OAI.Geometry.ExoticSphere
