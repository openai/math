import OAI.Geometry.ExoticSphere.Sweep.RingBounds
import OAI.Geometry.ExoticSphere.Sweep.RingMotion
import OAI.Geometry.ExoticSphere.Sweep.TorusCircuit

/-!
Relate a circuit with one moving ring and one fixed ring to the entry and exit bends of the annular
pair.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false
namespace Sweep.Graph
open Manifold.Gluing _root_.Topology Filter Set Function
open scoped _root_.Manifold ContDiff
open Skein Skein.TangleCategory Skein.FramedFamily Skein.PhasedTangle Skein.WeightedTangle
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open FramedRing (ann tor)
open PosedTrace

namespace SideBends
set_option backward.isDefEq.lazyProjDelta false

variable {O : OrdinaryTheory} {T : TwistedTheory O} {X : Labels} {p : Configuration tor}

lemma framedExtension_movingRing {m : Pose p} {v : RingSweepPath X p} (h : FollowsPair m v)
    (t : Topology.Prism.interval) :
    FramedExtension (v.atP t) (throughWire p) ((m.movingRing t.val).torusFrame +
        m.spectator.torusFrame) :=
  ⟨h.plain t, h.black t, h.pair t, h.off t⟩

lemma det_pin (x s a b : ℝ) : (axisRing x s a b).det = a*b := by
  simp [axisRing, FramedRing.det, FramedRing.e]

def centralRing (x a b : ℝ) : FramedRing := axisRing x 0 a (b/2)

lemma centralRing_det (x : ℝ) {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (centralRing x a b).det ≠ 0 := by
  rw [centralRing, det_pin]
  exact mul_ne_zero ha (div_ne_zero hb (by norm_num))

lemma commonRegularSlice_low (x a b : ℝ) :
    (centralRing x a b).rescaleHeight lowSlot = axisRing x (-(1/2)) a b := by
  apply FramedRing.ext
  · rfl
  · norm_num [centralRing, FramedRing.rescaleHeight, axisRing, LittleDisks.Homothety.f, lowSlot, CylinderReparam.OrderedPair.half]
  · rfl
  · norm_num [centralRing, FramedRing.rescaleHeight, axisRing, lowSlot, CylinderReparam.OrderedPair.half, smul_smul]
    ring

lemma commonRegularSlice_high (x a b : ℝ) :
    (centralRing x a b).flip.rescaleHeight highSlot = axisRing x (1/2) a (-b) := by
  apply FramedRing.ext
  · rfl
  · norm_num [centralRing, FramedRing.flip, FramedRing.rescaleHeight, axisRing, LittleDisks.Homothety.f, highSlot, CylinderReparam.OrderedPair.half]
  · rfl
  · norm_num [centralRing, FramedRing.flip, FramedRing.rescaleHeight, axisRing, highSlot, CylinderReparam.OrderedPair.half, smul_smul]
    ring

private abbrev M := AnnularWords.models

section positive
open CrossingBounds
variable (m : ℕ) [EvenSize m]

abbrev points := feet M m

private def normalizedInterval : Interval :=
  (⟨0, (length m)⁻¹, inv_pos.mpr (length_pos m)⟩ : LittleDisks.Homothety ℝ)

private lemma intervalK_short : (normalizedInterval m).Short := by
  rw [Interval.short_iff, LittleDisks.Homothety.lo_eq, LittleDisks.Homothety.hi_eq]
  change 0 + (length m)⁻¹ < 0 - (length m)⁻¹ + 1
  have : (length m)⁻¹ < (1 : ℝ)/2 := by
    rw [← one_div, div_lt_iff₀ (length_pos m)]
    linarith [floor_length m]
  linarith

private lemma intervalK_clear : PosedTrace.Clear (points m) (normalizedInterval m) := by
  intro z hz
  obtain ⟨i, rfl⟩ := (feet_sites M m _).mp hz
  rintro ⟨t, ⟨lo, hi⟩, e⟩
  rw [LittleDisks.Homothety.lo_eq] at lo
  rw [LittleDisks.Homothety.hi_eq] at hi
  change 0 - (length m)⁻¹ ≤ t at lo
  change t ≤ 0 + (length m)⁻¹ at hi
  have z : |t * length m| ≤ 1 := by
    rw [abs_mul, abs_of_pos (length_pos m), ← le_div_iff₀ (length_pos m), one_div]
    exact abs_le.mpr (by constructor <;> linarith)
  have k : angle m (t * length m) = angle m (transversePosition i) := by
    rw [angle, mul_div_cancel_right₀ _ (length_pos m).ne']
    exact e
  have := limits_X i
  have := abs_le.mp z
  linarith [angle_inj m k (abs_lt.mpr (by constructor <;> linarith))]

def pose : Pose (points m) where
  k := normalizedInterval m
  s := -(1/2)
  a := -length m
  b := 100
  short := intervalK_short m
  clear := intervalK_clear m
  height := ⟨by norm_num, by norm_num⟩
  height_ne_zero := by norm_num
  a_ne_zero := neg_ne_zero.mpr (length_pos m).ne'
  b_ne_zero := by norm_num

lemma pose_hand : (pose m).hand = true :=
  decide_eq_true (mul_neg_of_neg_of_pos
    (neg_neg_of_pos (length_pos m)) (by show (0:ℝ)<100; norm_num))

def movingRing (t : ℝ) := centralRing ((pose m).k.c - t) (pose m).a (pose m).b

lemma movingRing_toroidal (t : ℝ) : (movingRing m t).Toroidal :=
  ⟨⟨neg_one_lt_zero, zero_lt_one⟩, centralRing_det _ (pose m).a_ne_zero (pose m).b_ne_zero⟩

private lemma segment (t : Topology.Prism.interval) :
    (regularProfile m).val.segment (lap (regularProfile m)).val t =
      Profile.level (((pose m).k.c - t.val) * length m) := by
  apply Profile.ext
  · intro y
    change (1-(t.val : ℝ))*0 + (t.val : ℝ)*(0-length m) = (0-(t.val : ℝ))*length m
    ring
  · intro y
    change (1-(t.val : ℝ))*0 + (t.val : ℝ)*0 = 0
    ring

private lemma frame_eq_movingRing (t : ℝ) :
    MovingLoop.frame m (.level (((pose m).k.c - t)*length m)) 0 =
      (movingRing m t).torusFrame := by
  funext z
  let r : ℝ := (pose m).k.c - t
  have he :
      MovingLoop.On m (.level (r*length m)) 0 z ↔ (movingRing m t).onTorus z := by
    change (z.1.2 = angle m (r*length m) ∧ 100 * z.2.val = 0) ↔
      (z.1.2 = FramedCurve.spin r ∧ z.2.val = 0)
    rw [angle, mul_div_cancel_right₀ _ (length_pos m).ne']
    norm_num
  by_cases h : (movingRing m t).onTorus z
  · apply ContinuousLinearMap.ext
    intro v
    apply Manifold.SupportedIsotopy.axes.injective
    erw [MovingLoop.frame_apply (he.mpr h), FramedRing.evalT h]
    erw [SmoothGraph.differential_const (r*length m), SmoothGraph.differential_const 0]
    have hz : (Profile.level (r*length m)).tilt.val z.1.1 = 0 := rfl
    rw [hz]
    rw [scaledTangent_def]
    simp [Manifold.SupportedIsotopy.axes_apply, movingRing, centralRing, axisRing, pose, FramedRing.e]
    exact ⟨mul_comm .., by ring⟩
  · rw [FramedRing.torusFrame, ite_eq_right h]
    exact by_contradiction (fun nz => h (he.mp (MovingLoop.support.mp nz)))

lemma circuit_framedExtension (t : Topology.Prism.interval) :
    FramedExtension ((circuit X M m).atP t) (through M m) (movingRing m t.val).torusFrame := by
  rw [circuit, seg_at, segment]
  exact ⟨rfl, raisedLink_weight_zero .., (raisedLink_weight_one ..).trans (frame_eq_movingRing ..),
    fun _ n1 n0 => raisedLink_otherWeight _ _ _ _ n0 n1⟩

lemma L_framedExtension :
    FramedExtension (ClosedTerm.of (g := True) X (initialPair M m)) (through M m)
      (movingRing m 0).torusFrame := by
  rw [← circuit_lo]
  have h := circuit_framedExtension (X := X) m 0
  exact ⟨h.plain, h.black, h.lit, h.off⟩

local instance : Nonempty tor.X := ⟨(1,1)⟩

abbrev dot := footBoxPoint M m

abbrev stationaryWire := (initialPair M m).all

variable [CylinderReparam.IntervalOperations]

def layer (F : ReflectionEquivalence T) :
    Context T.labels True (ambientBoundary M m) (ambientBoundary M m) :=
  tensorRight (dot m) (spectator (dot m) F.minus (ClosedTerm.of T.labels (initialPair M m)))

lemma v_eq (F : ReflectionEquivalence T) {v : RingSweepPath T.labels (points m)}
    (h : FollowsPair (pose m) v) :
    v = MovingContext.fill (TermPath.const _ _ (layer m F)).loosen (circuit T.labels M m) := by
  apply TermPath.ext
  funext t
  have k := FramedExtension.fill_tensorRight (dot m) (circuit_framedExtension m t)
    (FramedExtension.spectator (dot m) F.minus (L_framedExtension m))
  erw [FramedRing.carry_flipT (movingRing_toroidal m 0),
    FramedRing.carry_tuckT (movingRing_toroidal m _) slot_low,
    FramedRing.carry_tuckT ((movingRing_toroidal m 0).flip) slot_high] at k
  have e : (movingRing m t.val).rescaleHeight lowSlot = (pose m).movingRing t.val :=
    commonRegularSlice_low ..
  have e' : (movingRing m 0).flip.rescaleHeight highSlot = (pose m).spectator := by
    rw [movingRing, commonRegularSlice_high, Pose.spectator, sub_zero]
    congr 1
    exact (neg_neg _).symm
  rw [e, e'] at k
  exact (framedExtension_movingRing h t).eq k

lemma layer_dim (F : ReflectionEquivalence T) :
    T.forgetfulLabels.term (layer m F) = leftTensor (dot m) O.labels (stationaryWire m).mirror :=
  tensorRight_dim _ _ _ _ (spectator_dim _ T.forgetfulLabels _ (L_framedExtension m) _
      (ForgetfulLabels.of ..))

variable {m}

theorem reducedTransport_circuit
    (W : CollisionTransport T) (F : ReflectionEquivalence T)
    (g : CrossingPoleOrders T) (shear : ReflectionScalar W F) (t : CrossingCircuit M m)
    {v : RingSweepPath T.labels (points m)} (h : FollowsPair (pose m) v) :
    ∃ f : Arrow O.interpretation (ambientBoundary M m).forgetWeights,
      f.Route (blackTerm O.labels (stationaryWire m)) (blackTerm O.labels (stationaryWire m)) ∧
      Nonempty (ReducedEvaluation O t (blackTerm O.labels (stationaryWire m)) f) ∧
      ReducedTransport W F v ((m : ℤ)/2)
        (O.action.applyContext (leftTensor (dot m) O.labels (stationaryWire m).mirror) f) := by
  obtain ⟨f, hTransport, price⟩ := circuit_reducedTransport W F t g shear
  have a := hTransport.clearsPole.reduced
  change f.Route (T.forgetfulLabels.closedTerm (circuit T.labels M m).lo)
    (T.forgetfulLabels.closedTerm (circuit T.labels M m).hi) at a
  rw [circuit_lo, circuit_hi, ForgetfulLabels.of] at a
  refine ⟨f, a, price, ?_⟩
  have e := hTransport.fill (TermPath.const _ _ (layer m F))
  rw [← v_eq m F h] at e
  erw [O.transport.carry_const _ _ _ (T.forgetfulLabels.term (layer m F)),
    layer_dim,show ((m/2:ℕ):ℤ) = (m:ℤ)/2 by omega] at e
  exact e

end positive

section vacuum

abbrev emptyEdge (U : Manifold.Collars.OrientedManifold 2) :=
  Cylinder.Boundary.bare (emptyConfig U) (emptyConfig U)

lemma vacant_rod (U : Manifold.Collars.OrientedManifold 2) :
    frame (CylinderReparam.constantDecoration (emptyEdge U).src) = 0 := by
  have h : frame (CylinderReparam.constantDecoration (emptyEdge U).src) =
      pullFrame (Inner U.cylinder) Prod.fst (emptyConfig U).w :=
    congrArg Field.frame (Cylinder.ExtendedDecoration.act_through _)
  have e : (emptyConfig U).w = 0 := by funext z; simp [emptyConfig,FramedPoints.w,FramedPoints.empty]
  rw [h, e]; rfl

def vacant : Pose (emptyConfig tor) where
  k := (⟨0, 1/4, by norm_num⟩ : LittleDisks.Homothety ℝ)
  s := -(1/2)
  a := -1
  b := 1
  short := by rw [Interval.short_iff,LittleDisks.Homothety.lo_eq,LittleDisks.Homothety.hi_eq]; norm_num
  clear := fun _ h => False.elim (Finset.notMem_empty _ h)
  height := ⟨by norm_num, by norm_num⟩
  height_ne_zero := by norm_num
  a_ne_zero := by norm_num
  b_ne_zero := by norm_num

lemma vacant_hand : vacant.hand = true := decide_eq_true (by norm_num [vacant])

lemma vacant_reducedTransport (W : CollisionTransport T) (F : ReflectionEquivalence T)
    {v : RingSweepPath T.labels (emptyConfig tor)}
    (h : FollowsPair vacant v) : ∃ f, ReducedTransport W F v 0 f := by
  have hm (t : Topology.Prism.interval) : DisjointWeights (v.atP t).profile := by
    apply SupportedAt.disjointWeights (k := 1)
    intro c n
    rcases eq_or_ne c 0 with rfl|m
    · exact (h.black t).trans (vacant_rod _)
    exact h.off t c n m
  exact ⟨_, ReducedTransport.regular W F (.reg 0 1 (v.plot.wrap (fun t _ => hm t)))⟩

end vacuum

variable {W : CollisionTransport T} {m : Pose p} {u : Arrow T.laurent (blackSite (throughWire p))}

abbrev reduceTube (a : RingSweepFactorization W m u) :
    Context O.labels True stripSite.forgetWeights (blackSite (throughWire p)).forgetWeights :=
  T.forgetfulLabels.term a.F

def closed (a : RingSweepFactorization W m u)
    (v : Arrow O.interpretation (blackSite (throughWire p)).forgetWeights) :=
  O.action.applyContext (reduceTube a) (T.reducedArrow a.nu) * v *
    O.action.applyContext (reduceTube a) (T.reducedArrow a.mu)

lemma closed_clearsPole (a : RingSweepFactorization W m u) {n v}
    (h : ClearsPole T n (W.transportId a.v) v) :
    ClearsPole T n u (closed a v) := by
  have b := ((ClearsPole.localize T a.nu).draw a.F).mul h
    (show a.F.fill a.nu.src = a.v.hi by rw [a.right.route.1, a.hi])
  have c := b.mul ((ClearsPole.localize T a.mu).draw a.F)
    (show a.v.lo = a.F.fill a.mu.tgt by rw [a.left.route.2, a.lo])
  rw [zero_add, add_zero, ← a.evaluate] at c
  exact c

variable {G : BareTheory} {R : DenseEmbedding G O} {θ : T.laurentHom (throughWire p)
    (throughWire p)}

lemma wave (a : RingSweepFactorization W m (T.arrow _ _ θ)) {n v}
    (h : ClearsPole T n (W.transportId a.v) v) (H : LaurentExpansion R T) :
    (H.expand θ).Bound n ∧ R.mapArrow (H.expand θ n) = closed a v :=
  (closed_clearsPole a h).bound_and_coeff H

end SideBends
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
open Skein Skein.TangleCategory Skein.FramedFamily Skein.PhasedTangle Skein.WeightedTangle
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open FramedRing (ann tor)
open PosedTrace

namespace SideBends
set_option backward.isDefEq.lazyProjDelta false

variable {O : OrdinaryTheory} {T : TwistedTheory O} {X : Labels} {p : Configuration tor}

open Sweep (blackSite blackTerm)
open Skein.CylinderReparam

private lemma vac_of_empty {D : OpenManifold 2} (x : FramedPoints D) (h : x.sites = ∅) :
    x = FramedPoints.empty D := by
  rcases x with ⟨s, f⟩
  change s = _ at h; subst s
  unfold FramedPoints.empty
  congr 1
  funext x h
  exact False.elim (Finset.notMem_empty _ h)

lemma vacuum_sig : stripSite.boundary = (emptyEdge ann).signature :=
  Background.unphased_ext ((vac_of_empty _ rfl).trans (vac_of_empty _ rfl).symm)

abbrev vacuumDot := (emptyEdge ann).src

lemma annularSite_eq : stripSite = BlackSite vacuumDot := by
  have key {a b : WeightedTangle.Boundary ann.cylinder} (e : a = b) (ha hb) :
      Site.weightZero a ha = Site.weightZero b hb := by cases e; rfl
  exact key vacuum_sig _ _

private lemma shallow {s : WeightedTangle.Site ann.cylinder} {x : ClosedTerm X True s} {w}
    (k : ColoredLink x 1 w) : FramedExtension x (constantDecoration vacuumDot) w :=
  ⟨k.plain, (k.alone 0 zero_ne_one).trans (vacant_rod ann).symm,
   k.wire, fun c n _ => k.alone c n⟩

private lemma single (T : TwistedTheory O) (g : FramedRing) (fit : g.Annular) :
    ∃ (x : ClosedTerm T.labels True (BlackSite vacuumDot)) (q : DecoratedTangle
        (Cylinder.Boundary.unit vacuumDot).signature),
      FramedExtension x (constantDecoration vacuumDot) g.annularFrame ∧
        T.forgetfulLabels.closedTerm x = blackTerm O.labels q := by
  have h :
      ∃ x : ClosedTerm T.labels True (BlackSite vacuumDot), ColoredLink x 1 g.annularFrame := by
    rw [← annularSite_eq]
    exact ⟨_, coloredLink_weightedTerm T.labels 1 fit.act⟩
  obtain ⟨x, h⟩ := h
  let z := ClosedTerm.asRegularTangle x h.plain
  refine ⟨x, z.all, shallow h,
    (congrArg T.forgetfulLabels.closedTerm (ClosedTerm.of_asRegularTangle x h.plain).symm).trans
      (ForgetfulLabels.of T.forgetfulLabels z)⟩

local instance : Nonempty ann.X := ⟨(1,0)⟩
local instance : Nonempty tor.X := ⟨(1,1)⟩

abbrev ofWire [IntervalOperations] {U : Manifold.Collars.OrientedManifold 2}
    {d : PhasedTangle.Boundary .bare U.toOpenManifold}
    (x : DecoratedTangle (Cylinder.Boundary.unit d).signature) : DecoratedTangle
      (Cylinder.Boundary.unit d).signature :=
  concat x x.mirror rfl .half

private lemma pair [IntervalOperations] (F : ReflectionEquivalence T) (m : Pose p)
    (hs : m.s = -(1/2))
    {z : ClosedTerm T.labels True (BlackSite vacuumDot)}
    (k : ColoredLink z 1 (m.localMovingRing.annularFrame + m.spectatorA.annularFrame)) :
    ∃ q, T.forgetfulLabels.closedTerm z = blackTerm O.labels (ofWire (d := vacuumDot) q) := by
  let g := centralRing 0 (m.k.r * m.a) m.b
  have fit : g.Annular :=
    ⟨⟨neg_one_lt_zero, zero_lt_one⟩, ⟨neg_one_lt_zero, zero_lt_one⟩,
     centralRing_det _ (mul_ne_zero m.k.pos.ne' m.a_ne_zero) m.b_ne_zero⟩
  have l : g.rescaleHeight lowSlot = m.localMovingRing := by rw [Pose.localMovingRing, hs]; exact commonRegularSlice_low ..
  have r : g.flip.rescaleHeight highSlot = m.spectatorA := by rw [Pose.spectatorA, hs, neg_neg]; exact commonRegularSlice_high ..
  obtain ⟨x, q, h, hq⟩ := single T g fit
  let y := spectator vacuumDot F.minus x
  have f :
      FramedExtension ((tensorRight vacuumDot y).fill x) (constantDecoration vacuumDot)
        (m.localMovingRing.annularFrame + m.spectatorA.annularFrame) := by
    have h' : FramedExtension x.allowCollisions (constantDecoration vacuumDot) g.annularFrame :=
      ⟨h.plain, h.black, h.lit, h.off⟩
    have j := FramedExtension.fill_tensorRight vacuumDot h' (FramedExtension.spectator vacuumDot F.minus h)
    erw [FramedRing.carry_flipA fit, FramedRing.carry_tuckA fit slot_low,
      FramedRing.carry_tuckA fit.flip slot_high, l, r] at j
    exact ⟨j.plain, j.black, j.lit, j.off⟩
  refine ⟨q, ?_⟩
  rw [(shallow k).eq f]
  exact tensorRight_fill_dim vacuumDot T.forgetfulLabels x y q q.mirror hq
    (spectator_dim vacuumDot _ F.minus h q hq)

/-- One-dimensional Hom spanning at grade zero. -/
structure SimpleBend {U : Manifold.Collars.CollaredPiece 2} {s : WeightedTangle.Site U}
    (x y : ClosedTerm O.labels True s)
    (u : Arrow O.interpretation s) : Prop where
  route : u.Route x y
  grade : u.grade 0
  nz : u.val ≠ 0
  line (v : Arrow O.interpretation s) : v.Route x y → v.grade 0 → ∃ c : ℂ, v = c • u

lemma reduced_simpleBend {x y} {u : Arrow T.integral stripSite}
    (h : IntegralBend x y u) :
    SimpleBend (T.forgetfulLabels.closedTerm x) (T.forgetfulLabels.closedTerm y)
      (T.reducedArrow u) :=
  ⟨T.reducedArrow_route h.route, T.reduction.grade_mapArrow h.grade, h.reduction_ne_zero,
      h.reduction_span⟩

abbrev throughSite (p : Configuration tor) := BlackSite (edge p).src

abbrev EdgeWire (p : Configuration tor) :=
  DecoratedTangle (Cylinder.Boundary.unit (edge p).src).signature

abbrev vacuumEdge := Cylinder.Boundary.unit vacuumDot

variable [IntervalOperations]

abbrev nondegenerate_annulus : NondegenerateInputs (fun _ : Unit => ann.cylinder) tor.cylinder :=
  fun _ => Or.inl ⟨(Classical.ofNonempty, 0)⟩

abbrev throughDiagram (O : OrdinaryTheory) (j : Unary vacuumEdge.signature (edge p).signature) :
    Context O.labels True (BlackSite vacuumDot) (throughSite p) :=
  Term.weightZero O.labels (fun _ => ⟨constantDecoration vacuumDot⟩)
    ⟨throughWire p⟩ j nondegenerate_annulus

structure CupCapRealization (y : EdgeWire p) (a b : Arrow O.interpretation (throughSite p)) where
  x : DecoratedTangle vacuumEdge.signature
  op : Unary vacuumEdge.signature (edge p).signature
  horiz : ∃ f : ann.X → tor.X, (op.placements ()).f = Prod.map f id
  sends : CylinderMovie.applyUnary op (constantDecoration vacuumDot) = throughWire p
  sendsOfWire : CylinderMovie.applyUnary op (ofWire x) = ofWire y
  α : Arrow O.interpretation (BlackSite vacuumDot)
  β : Arrow O.interpretation (BlackSite vacuumDot)
  cup : SimpleBend (blackTerm O.labels (constantDecoration vacuumDot)) (blackTerm O.labels (ofWire x)) α
  cap : SimpleBend (blackTerm O.labels (ofWire x)) (blackTerm O.labels (constantDecoration vacuumDot)) β
  cup_draw : a = O.action.applyContext (throughDiagram O op) α
  cap_draw : b = O.action.applyContext (throughDiagram O op) β

omit [IntervalOperations] in
lemma blackTerm_injective {U : Manifold.Collars.CollaredPiece 2} {s : WeightedTangle.Boundary U}
    {x y : DecoratedTangle s}
    (e : blackTerm X x = blackTerm X y) : x = y :=
  (RegularTangle.all_weightZero x).symm.trans
    ((congrArg RegularTangle.all (ofRegularTangle_injective e)).trans
        (RegularTangle.all_weightZero y))

omit [IntervalOperations] in
lemma reduce_blackTerm {U : Manifold.Collars.CollaredPiece 2} {s : WeightedTangle.Boundary U}
    (q : DecoratedTangle s)
    {Y : Labels} (k : ForgetfulLabels X Y) :
    k.closedTerm (blackTerm X q) = blackTerm Y q :=
  ClosedTerm.ext (forgetWeight_fixed (RegularTangle.weightZero_weightZero _)) (image_empty _)

private lemma extract
    (F : ReflectionEquivalence T) (m : Pose p) (hs : m.s = -(1/2)) (y : EdgeWire p)
    {s : WeightedTangle.Site ann.cylinder} (same : s = BlackSite vacuumDot)
    (j : Context T.labels True s (throughSite p))
    (map : j.placements () = (FramedRing.chartAt m.k).onCylinder)
    (plain : j.marks = ∅)
    {x z : ClosedTerm T.labels True s}
    (ini : ColoredLink x 0 0)
    (kite : ColoredLink z 1 (m.localMovingRing.annularFrame + m.spectatorA.annularFrame))
    (hit : j.fill x = blackTerm T.labels (throughWire p))
    (high : T.forgetfulLabels.closedTerm (j.fill z) = blackTerm O.labels (ofWire y))
    {u v : Arrow O.interpretation s.forgetWeights}
    (left : SimpleBend (T.forgetfulLabels.closedTerm x) (T.forgetfulLabels.closedTerm z) u)
    (right : SimpleBend (T.forgetfulLabels.closedTerm z) (T.forgetfulLabels.closedTerm x) v) :
    Nonempty (CupCapRealization y (O.action.applyContext (T.forgetfulLabels.term j) u)
        (O.action.applyContext (T.forgetfulLabels.term j) v)) := by
  subst s
  obtain ⟨q, hq⟩ := SideBends.pair F m hs kite
  have hx : x = blackTerm T.labels (constantDecoration vacuumDot) :=
    ini.eq (vacant_rod ann ▸ coloredLink_blackTerm _ _)
  have sx : T.forgetfulLabels.closedTerm x = blackTerm O.labels (constantDecoration vacuumDot) := by
    rw [hx]; exact reduce_blackTerm ..
  let B := Term.asRegularOp j plain
  let J : Unary vacuumEdge.signature (edge p).signature := B.pack
  have hj : T.forgetfulLabels.term j = throughDiagram O J :=
    (congrArg T.forgetfulLabels.term (Term.pure_asRegularOp j plain).symm).trans
      (ForgetfulLabels.pure T.forgetfulLabels B)
  have horiz : J.placements () = (FramedRing.chartAt m.k).onCylinder :=
    (congrFun (Term.asRegularOp_placements j plain) ()).trans map
  have lo : T.forgetfulLabels.closedTerm (j.fill x) = blackTerm O.labels (throughWire p) := by
    rw [hit, reduce_blackTerm]
  rw [ForgetfulLabels.fill, sx, hj] at lo
  rw [ForgetfulLabels.fill, hq, hj] at high
  rw [sx, hq] at left right
  rw [hj]
  refine ⟨⟨q, J, ⟨(FramedRing.chartAt m.k).f, ?_⟩, ?_, ?_, u, v, left, right, rfl, rfl⟩⟩
  · rw [horiz]; rfl
  · exact blackTerm_injective ((Term.plug_weightZero J nondegenerate_annulus _).symm.trans lo)
  · exact blackTerm_injective ((Term.plug_weightZero J nondegenerate_annulus _).symm.trans high)

variable {m : ℕ} [CrossingBounds.EvenSize m] {W : CollisionTransport T}
variable {u : Arrow T.laurent (throughSite (points m))}

theorem sideBends (F : ReflectionEquivalence T) (a : RingSweepFactorization W (pose m) u) :
    Nonempty (CupCapRealization (p := points m) (stationaryWire m)
      (O.action.applyContext (reduceTube a) (T.reducedArrow a.mu))
      (O.action.applyContext (reduceTube a) (T.reducedArrow a.nu))) := by
  have high :
      T.forgetfulLabels.closedTerm (a.F.fill a.z) = blackTerm O.labels (ofWire (d := dot m) (stationaryWire m)) := by
    rw [← a.lo, v_eq m F a.followsPair]
    change T.forgetfulLabels.closedTerm ((layer m F).fill
        (circuit T.labels AnnularWords.models m).lo) = _
    rw [circuit_lo, ForgetfulLabels.fill, layer_dim, ForgetfulLabels.of]
    exact leftTensor_hit ..
  exact extract F (pose m) rfl (stationaryWire m) annularSite_eq a.F a.tube.map a.tube.plain
    (coloredLink_empty ..) a.coloredLink a.tube.fill high
    (reduced_simpleBend a.left) (reduced_simpleBend a.right)

end SideBends
end Sweep.Graph

end

end OAI.Geometry.ExoticSphere
