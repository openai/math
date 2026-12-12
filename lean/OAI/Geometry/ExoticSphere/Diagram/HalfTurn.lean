import OAI.CategoryTheory.BigradedDG.Morita.BiproductTriangles
import OAI.Geometry.ExoticSphere.Diagram.BentTube
import OAI.Geometry.ExoticSphere.Diagram.CrossingReduction
import OAI.Geometry.ExoticSphere.Diagram.EndpointPairing

/-!
A half-turn of the crossing chart changes which strands split. Tracking the framing twist transfers
the evaluation relation to the rotated configuration.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
namespace Diagram.LocalCrossings
open Manifold.Gluing Manifold.TangentOrientation Manifold.Cutting
open Set Function Filter
open Skein.FramedFamily Skein.FramedCurve
open scoped _root_.Manifold ContDiff _root_.Topology

open Skein.TangleCategory Disk.Barrel
open Skein

structure AdmitsTruncation : Prop where
  truncate (Y : Manifold.Collars.OrientedManifold 3) {e a p b} :
    RealizesSplitTriple Y e a p b →
      ∃ (X : Manifold.Collars.OrientedManifold 3) (f : Manifold.Collars.OrientedEmbedding X Y), AvoidsPrescribedSet f ∧
        ∃ i j k, RealizesSplitTriple X e i j k ∧
          i.place f = a ∧ j.place f = p ∧ k.place f = b

structure ReversalRule : Prop where
  again (Y : Manifold.Collars.OrientedManifold 3) {c : Chart Y.orientation} {m a p b} :
    CrossingAndResolution 1 c m true a p b → Split c p →
      ∃ i j k, RealizesSplitTriple Y false i j k ∧
        Ribbon.Isotopic p i ∧ Ribbon.Isotopic a j ∧ Ribbon.Twist Y.orientation b k (-1)

open Skein.ResolutionCube OAI.Algebra.BigradedComplex
variable {Y : Manifold.Collars.OrientedManifold 3}
  {S : CategoryTheory.BigradedDG.Morita.BundledCategory} {price : Ribbon Y.toOpenManifold →
    GradedFamily S}

lemma rotate_answer (q : EvaluationInvariance Y price) {a p b d}
    (h : Ribbon.Twist Y.orientation b d (-1))
    (v : CrossingTriangle (price d) (price a) (price p)) :
    CrossingTriangle (price a) (price p) (price b) := by
  obtain ⟨m⟩ := q.hasShift
  intro k
  have v := v (k+1)
  rw [show k+1-1 = k by omega] at v
  have pull {x} (hx : x ∈ price d (k+1+1)) :
      ∃ y ∈ price b (k-1), Nonempty (S.ShiftedIso x y (-step)) := by
    have i := m.iso (0, -1) x
    have j := m.iso (AnnularWords.writheShift (-1)) (m.obj (0, -1) x)
    have r := (q.curl h i.symm).mpr hx
    have t := q.shift r j
    rw [show k+1+1+-1+2*(-1) = k-1 by omega] at t
    exact ⟨_, t, ⟨i.trans j⟩⟩
  constructor
  · intro y hy
    obtain ⟨x, z, hx, hz, t⟩ := v.middle hy
    obtain ⟨_, hw, ⟨u⟩⟩ := pull hx
    exact ⟨_, _, hz, hw, t.rotate u⟩
  · intro z hz
    obtain ⟨x, y, hx, hy, t⟩ := v.right hz
    obtain ⟨_, hw, ⟨u⟩⟩ := pull hx
    exact ⟨_, _, hy, hw, t.rotate u⟩

  · intro w hw
    have i := m.iso (AnnularWords.writheShift 1) w
    have j := m.iso (0, 1) (m.obj (AnnularWords.writheShift 1) w)
    have r := q.shift hw i
    rw [show k-1+2*1 = k+1+1+-1 by omega] at r
    obtain ⟨_, _, hy, hz, t⟩ := v.left ((q.curl h j).mp r)
    exact ⟨_, _, hy, hz, t.rotate (i.trans j).symm⟩

variable (R : ReversalRule)
    (q : EvaluationInvariance Y price)
    (stamp : ∀ {e a p b}, RealizesSplitTriple Y e a p b → SignedCrossing e (price a) (price p)
        (price b))
include R q stamp

open CrossingNormalization

lemma crossingTriangle_of_crossingBump {z} (a : CrossingBump Y.orientation z) :
    CrossingTriangle (price (z 0)) (price (z 1)) (price (z 2)) := by
  obtain ⟨m, f⟩ := ChartCoefficients.bendProfile a.radius_pos a.rounded
  obtain ⟨A, P, V, hA, hP, _⟩ := DiagonalChart.crossingAndResolution f true
  change CrossingAndResolution _ _ _ _ _ _ (z 2) at V
  change Ribbon.Isotopic (z 0) A at hA
  rcases choice_tips V with s|s|s
  · rw [q.move hA, q.move hP]
    exact stamp ⟨_, _, V.lower (by norm_num), s⟩
  · obtain ⟨i, j, k, b, u, v, w⟩ := R.again Y V s
    rw [q.move hA, q.move hP, q.move u, q.move v]
    exact rotate_answer q w (stamp b)
  · obtain ⟨A', P', V', a', p', w⟩ := DiagonalChart.crossingAndResolution f false
    have n := stamp ⟨_, _, V'.lower (by norm_num), w (DiagonalChart.dual s)⟩
    change Ribbon.Isotopic (z 2) _ at a'
    rw [q.move a', q.move p']
    exact n

omit R q stamp

theorem split_reduction (R : ReversalRule) (C : AdmitsTruncation) :
    CrossingReduction RealizesSplitTriple where
  all {Y S price} q stamp := by
    rintro t ⟨w, f, h⟩
    obtain ⟨a⟩ := normalizedTriple h
    rw [q.move (a.adjustedCrossing 0).move, q.move (a.adjustedCrossing 1).move,
        q.move (a.adjustedCrossing 2).move]
    exact crossingTriangle_of_crossingBump R q (fun k => by
      obtain ⟨_, _, M, _, _, _, V, rfl, rfl, rfl⟩ := C.truncate Y k
      exact stamp _ _ M V) a.crossingBump

end Diagram.LocalCrossings

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
namespace Diagram.LocalCrossings
open Manifold.Gluing Manifold.TangentOrientation Manifold.Cutting
open Set Function Filter
open Skein.FramedFamily Skein.FramedCurve
open scoped _root_.Manifold ContDiff _root_.Topology

open Skein.TangleCategory Disk.Barrel
open Skein

namespace FrameTwist

variable {M : OpenManifold 3} {o : Orientation.Field M}

def twistMap (m : BendProfile) (e : Bool) (q : Solid) :=
  axialPoint (axisCoord q) (rotateNormal (m.angle e (axisCoord q)) (normalCoords q))

variable (m : BendProfile)

lemma twist_preserves_axis (e q) : axisCoord (twistMap m e q) = axisCoord q := rfl

lemma twist_normal_coord (e q) :
    normalCoords (twistMap m e q) = rotateNormal (m.angle e (axisCoord q)) (normalCoords q) :=
  normalCoord_axialPoint ..

lemma barrel_roll (e q) : twistMap m e q ∈ barrel ↔ q ∈ barrel := by
  change (|axisCoord q| ≤ 1 ∧ ‖normalCoords (twistMap m e q)‖ ≤ 1) ↔ _
  rw [twist_normal_coord, norm_rotateNormal]
  rfl

lemma roll_inv (e q) : twistMap m (!e) (twistMap m e q) = q :=
  extPoint rfl
    (by rw [twist_normal_coord, twist_normal_coord, twist_preserves_axis, m.angle_not, rotateNormal_neg])

lemma roll_inj (e) : Injective (twistMap m e) :=
  LeftInverse.injective (roll_inv m e)

lemma pointOfNormal_onto : Surjective pointOfNormal := fun p => ⟨(axisCoord p, normalCoords p), rfl⟩

lemma pointOfNormal_d (x v u) :
    derivAt LocalCrossings.CylinderModel ambientSpace pointOfNormal (x, v) (0, u) =
      axialPoint 0 u := by
  rw [← (LocalDiffeoAt.smoothAt (pointOfNormal_pos.regular (x, v))).d_slice u]
  refine (diff_axialPoint (smoothAt_const (B := R) x) smoothAt_id u).trans ?_
  rw [d_const, d_id]
  rfl

lemma roll_guide (e) :
    twistMap m e ∘ pointOfNormal = guide (m.angle e) (fun _ => 0) := by
  funext p
  change axialPoint p.1 (rotateNormal (m.angle e p.1) (normalCoords (axialPoint p.1 p.2))) =
    axialPoint p.1 (0 + rotateNormal (m.angle e p.1) p.2)
  rw [normalCoord_axialPoint, zero_add]

lemma roll_pos (e) :
    Manifold.Orientation.PreservesOrientation spaceOrientation spaceOrientation (twistMap m e) := by
  apply pointOfNormal_pos.of_comp_right pointOfNormal_onto
  rw [roll_guide]
  exact guide_pos (m.smoothAt_angle e) (fun _ => smoothAt_const _)

lemma roll_d (e p v) :
    derivAt ambientSpace ambientSpace (twistMap m e) p (axialPoint 0 v) =
      axialPoint 0 (rotateNormal (m.angle e (axisCoord p)) v) := by
  obtain ⟨⟨x, w⟩, rfl⟩ := pointOfNormal_onto p
  have t : SmoothAt ambientSpace ambientSpace (twistMap m e) (pointOfNormal (x, w)) :=
    LocalDiffeoAt.smoothAt ((roll_pos m e).regular _)
  have s : SmoothAt LocalCrossings.CylinderModel ambientSpace pointOfNormal (x, w) :=
    LocalDiffeoAt.smoothAt (pointOfNormal_pos.regular _)
  have eq :=
    SmoothAt.d_comp (A := LocalCrossings.CylinderModel) (B := ambientSpace) (x := (x, w))
      (f := pointOfNormal) t s
  rw [← pointOfNormal_d x w, ← ContinuousLinearMap.comp_apply, ← eq, roll_guide]
  exact guide_d (m.smoothAt_angle e) (fun _ => smoothAt_const _) x w v

lemma front (e q) : m.crossingSupport e (twistMap m e q) ↔ ThroughLanes q := by
  simp only [BendProfile.crossingSupport, BendProfile.twistedCenter, twist_normal_coord,
      twist_preserves_axis, ThroughLanes]
  exact exists_congr fun _ => (rotateNormal_inj _).eq_iff

lemma back_X (q) : ThroughLanes (twistMap m true q) ↔ m.crossingSupport false q := by
  rw [← front m false, show false = !true from rfl, roll_inv]

lemma fixes_complement (e q) (k : axisCoord q ≤ -m.parameter) : twistMap m e q = q :=
  extPoint rfl (by rw [twist_normal_coord, m.angle_west _ _ k, rotateNormal_zero])

lemma holding (e q) (h : m.smoothingSupport q) : m.smoothingSupport (twistMap m e q) := by
  have l : m.parameter ≤ |axisCoord q| := h.1.symm ▸ (m.parameter_lt_roundedAbs _).le
  rcases le_abs.mp l with p|n
  · have v := twist_normal_coord m e q
    rw [m.angle_east _ _ p, rotateNormal_half] at v
    have y : (twistMap m e q).1.2 = -q.1.2 := congrArg (fun v : Skein.Euclidean 2 => v 0) v
    have z : (twistMap m e q).2 = -q.2 := congrArg (fun v : Skein.Euclidean 2 => v 1) v
    exact ⟨by rw [twist_preserves_axis, y, mul_neg, m.even]; exact h.1, by rw [z, h.2, neg_zero]⟩
  rwa [fixes_complement _ _ _ (le_neg.mp n)]

lemma keep (q) : m.smoothingSupport (twistMap m true q) ↔ m.smoothingSupport q :=
  ⟨fun k => roll_inv m true q ▸ holding m (!true) _ k, holding m true q⟩

def twistChart (c : Chart o) : Chart o where
  f := c.f ∘ twistMap m true
  pos _ n := ((roll_pos m true).pointwise _).comp (c.pos _ ((barrel_roll ..).mpr n))
  inj := c.inj.comp (roll_inj m true).injOn (fun _ n => (barrel_roll ..).mpr n)

lemma twist_fixes_entryPoint (c : Chart o) (b) :
    (twistChart m c).f (entryPoint b) = c.f (entryPoint b) :=
  congrArg c.f (fixes_complement m _ _ (by change -(3/4) ≤ _; linarith [m.k_half]))

def cutoff (x : ℝ) := Real.smoothTransition ((x - 9/10) * 20)

lemma fade_lo {x} (l : x ≤ 9/10) : cutoff x = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

lemma fade_hi {x} (l : 19/20 ≤ x) : cutoff x = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

lemma smoothAt_fade (x) : SmoothAt R R cutoff x :=
  (smoothAt_self_iff ..).mpr (Eventually.of_forall fun _ =>
    (Real.smoothTransition.contDiff.comp (show ContDiff ℝ ∞
      (fun x : ℝ => (x - 9/10) * 20) from by fun_prop)).contDiffAt)

def correctedAngle (x : ℝ) := m.angle true x - (1/2 : ℝ) * cutoff x

lemma dial_low {x} (l : x ≤ 9/10) : correctedAngle m x = m.angle true x := by
  rw [correctedAngle, fade_lo l, mul_zero, sub_zero]

lemma dial_west {x} (l : x ≤ -m.parameter) : correctedAngle m x = 0 := by
  rw [dial_low m (by linarith [m.parameter_pos]), m.angle_west _ _ l]

lemma dial_east {x} (l : m.parameter ≤ x) : correctedAngle m x = 1/2 - (1/2) * cutoff x := by
  rw [correctedAngle, m.angle_east _ _ l, rowHeight, sideSign, ite_eq_left rfl, one_mul]

lemma dial_off {x} (l : 19/20 ≤ |x|) : correctedAngle m x = 0 := by
  rcases le_abs.mp l with r|r
  · rw [dial_east m (by linarith [m.k_half]), fade_hi r]; ring
  exact dial_west m (by linarith [m.k_half])

lemma smoothAt_dial (x) : SmoothAt R R (correctedAngle m) x :=
  (m.smoothAt_angle ..).sub ((smoothAt_const (B := R) (1/2 : ℝ)).mul (smoothAt_fade _))

def rotatedNormal (t : ℝ) := axialPoint 0 (quarterTurn (rotateNormal t firstUnit))

lemma smoothAt_spark (t) : SmoothAt R ambientSpace rotatedNormal t :=
  smoothAt_axialPoint (smoothAt_const 0) (smoothAt_rotateNormal (smoothAt_const _)
      (smoothAt_rotateNormal smoothAt_id (smoothAt_const _)))

lemma spark_zero : rotatedNormal 0 = vertical := by
  rw [rotatedNormal, rotateNormal_zero, quarterTurn_zen]; rfl

lemma spark_roll {p} (l : axisCoord p ≤ 9/10) :
    derivAt ambientSpace ambientSpace (twistMap m true) p Diagram.vertical =
      rotatedNormal (correctedAngle m (axisCoord p)) := by
  change derivAt ambientSpace ambientSpace _ _ (axialPoint 0 (normalCoords Diagram.vertical)) = _
  rw [roll_d, dial_low _ l, rotatedNormal, ← quarterTurn_zen, quarterTurn, rotateNormal_add,
      rotateNormal_add,
    add_comm _ (1/4 : ℝ)]

def rotateAt (τ : ℝ) (q : Solid) := rotatedNormal (τ * correctedAngle m (axisCoord q))

lemma smoothAt_rotateAt (z : ℝ × Solid) :
    SmoothAt (R.prod ambientSpace) ambientSpace (uncurry (rotateAt m)) z :=
  (smoothAt_fst.mul ((smoothAt_snd.comp_smoothMap (smoothAt_axisCoord _)).comp_smoothMap
        (smoothAt_dial _ _))).comp_smoothMap (smoothAt_spark _)

/-! ## Field change -/

variable (c : Chart o)

def localCoord (x : M.X) : Solid :=
  invFunOn c.f barrel x

lemma localCoord_f {q} (k : q ∈ barrel) : localCoord c (c.f q) = q :=
  c.inj.leftInvOn_invFunOn k

lemma localCoord_here {q} (k : q ∈ bore) : LocalDiffeoAt M ambientSpace (localCoord c) (c.f q) :=
  (c.regular (bore_subset k)).of_left
    (eventually_of_mem (open_bore.mem_nhds k) (fun _ n => localCoord_f _ (bore_subset n)))

lemma of_area {x} (k : x ∈ c.area) :
    localCoord c x ∈ barrel ∧ c.f (localCoord c x) = x := by
  obtain ⟨q, k, rfl⟩ := k
  rw [localCoord_f _ k]
  exact ⟨k, rfl⟩

def strip (r : ℝ) : Set M.X := c.f '' {q ∈ barrel | |axisCoord q| ≤ r}

lemma compact_strip (r) : IsCompact (strip c r) :=
  (compact_barrel.inter_right (isClosed_le continuous_axisCoord.abs
        continuous_const)).image_of_continuousOn
    (fun _ k => (c.regular k.1).continuous.continuousWithinAt)

variable (a : Ribbon M)

def pushedFrame (τ : ℝ) (q : Solid) : ModelSpace M := derivAt ambientSpace M c.f q (rotateAt m τ q)

open Classical in
def frameField (τ : ℝ) (x : M.X) : ModelSpace M :=
  if x ∈ a.s ∩ c.area then pushedFrame m c τ (localCoord c x) else a.v x

variable {a c}

lemma tape_zero (τ) {x} (n : x ∉ a.s) : frameField m c a τ x = 0 := by
  rw [frameField, ite_eq_right (fun k => n k.1)]
  exact a.zero x n

lemma tape_on (τ) {q} (k : q ∈ barrel) (h : c.f q ∈ a.s) :
    frameField m c a τ (c.f q) = pushedFrame m c τ q := by
  rw [frameField, ite_eq_left (show c.f q ∈ a.s ∩ c.area from ⟨h, _, k, rfl⟩), localCoord_f _ k]

lemma tape_respects {b : Ribbon M} (τ) {x} (e : a.v x = b.v x) :
    frameField m c a τ x = frameField m c b τ x := by
  unfold frameField
  have j : x ∈ a.s ↔ x ∈ b.s := by rw [mem_support_iff,mem_support_iff,e]
  classical
  exact if_congr (and_congr j Iff.rfl) rfl e

variable {S : Solid → Prop} (f : SupportInChart 1 c a S)
include f
lemma tape_exteriorSupport : frameField m c a 0 = a.v := by
  funext x
  rw [frameField]; split
  case isTrue h =>
    obtain ⟨k, q, r, rfl⟩ := h
    rw [localCoord_f _ r, pushedFrame, rotateAt, zero_mul, spark_zero, f.up _ r r.1 k]
  rfl

lemma tape_rest (τ) {x} (n : x ∉ strip c (19/20)) :
    frameField m c a τ x = a.v x := by
  rw [frameField]; split
  case isTrue h =>
    obtain ⟨k, q, r, rfl⟩ := h
    have v : 19/20 ≤ |axisCoord q| := le_of_not_gt fun j => n ⟨q,⟨r,j.le⟩,rfl⟩
    rw [localCoord_f _ r, pushedFrame, rotateAt, dial_off _ v, mul_zero, spark_zero, f.up _ r r.1 k]
  rfl
omit f

lemma along_solid {n} {A : OpenManifold n} {s : Set A.X} {x}
    {g v : A.X → Solid} (h : SmoothAt A ambientSpace g x) (k : SmoothAt A ambientSpace v x) :
    VelocityAlong A ambientSpace g v s x :=
  ((velocityAlong_vec h.fst.fst.smoothGermWithin k.fst.fst.smoothGermWithin).pair
    (velocityAlong_vec h.fst.snd.smoothGermWithin k.fst.snd.smoothGermWithin)).pair
    (velocityAlong_vec h.snd.smoothGermWithin k.snd.smoothGermWithin)

variable {D : Bool → LocalCrossings.CylinderModel.X → Solid} (h : FramedTubes S D)
include f h

lemma tape_along [T2Space M.X] {n} {A : OpenManifold n} {s : Set A.X} {x}
    {g : A.X → M.X} {t : A.X → ℝ} (hx : x ∈ s)
    (v : SmoothAt A M g x) (l : SmoothAt A R t x)
    (e : MapsTo g s a.s) :
    VelocityAlong A M g (fun z => frameField m c a (t z) (g z)) s x := by
  by_cases k : g x ∈ strip c (19/20)
  · obtain ⟨q, ⟨r, y⟩, ge⟩ := k
    have sm := h.small ((f.support_iff q r).mp (ge.symm ▸ e hx))
    have b : q ∈ bore := ⟨y.trans_lt (by norm_num), sm.trans_lt (by norm_num)⟩
    have w :=
      v.comp_smoothMap (show SmoothAt M ambientSpace (localCoord c) (g x) from ge ▸
          (localCoord_here c b).smoothAt)
    have u : g x ∈ c.slot := ⟨_, b, ge⟩

    have inside : ∀ᶠ z in 𝓝[s] x, g z ∈ a.s ∩ c.area :=
      by
        filter_upwards [self_mem_nhdsWithin,
          (v.continuous.eventually (c.open_slot.eventually_mem u)).filter_mono nhdsWithin_le_nhds]
          with z a b using ⟨e a, c.subset_area b⟩
    refine ((along_solid w ((l.pair w).comp_smoothMap (smoothAt_rotateAt m _))).post hx
      (c.regular (of_area c (c.subset_area u)).1).smoothAt).congr
      (inside.mono fun _ n => (of_area c n.2).2) ?_
    filter_upwards [inside] with z n
    rw [frameField, ite_eq_left n]; rfl
  exact ((a.along _ (e hx)).pre v.smoothGermWithin hx
    (eventually_of_mem self_mem_nhdsWithin (fun _ m => e m))).congr .rfl
      (((v.continuous.eventually ((compact_strip c _).isClosed.isOpen_compl.eventually_mem k)).filter_mono
        nhdsWithin_le_nhds).mono fun _ n => (tape_rest m f _ n).symm)

omit f h

def FrameNonzero (D : Bool → LocalCrossings.CylinderModel.X → Solid) (t : ℝ) : Prop :=
  ∀ b x, ∃ v : Skein.Euclidean 2, v ≠ 0 ∧
    rotateAt m t (core (D b) x) = derivAt LocalCrossings.CylinderModel ambientSpace (D b) (x, 0)
      (0, v)

lemma zenith (l : ℝ) : rotateNormal l firstUnit ≠ 0 :=
  fun e => firstAxis_ne (rotateNormal_inj _ (e.trans (map_zero _).symm))

lemma straightTubeMap_frameNonzero (t) : FrameNonzero m straightTubeMap t := by
  intro b x
  refine ⟨_, zenith (t * correctedAngle m x), ?_⟩
  rw [straightTubeMap_d]
  rfl

lemma stitch_frameNonzero (e t) : FrameNonzero m (m.twistedTube e) t := by
  intro b x
  refine ⟨_, zenith (t * correctedAngle m x), ?_⟩
  rw [BendProfile.twistedTube_roundedAbs]
  rfl

include f h

lemma tape_out {t} (g : FrameNonzero m D t) (x) (k : x ∈ a.s) :
    frameField m c a t x ∉ tangent M a.s x := by
  by_cases n : x ∈ strip c (19/20)
  · obtain ⟨q, ⟨r, l⟩, rfl⟩ := n
    rw [tape_on _ _ r k, pushedFrame]
    obtain ⟨b, y, rfl⟩ := (h.support_iff _).mp ((f.support_iff _ r).mp k)
    obtain ⟨v, w, e⟩ := g b y
    rw [e]
    exact h.sticks_out f b ((h.range_lt b _ (by norm_num)).mp (l.trans_lt (by norm_num))) w
  rw [tape_rest m f _ n]
  exact a.out x k

def twistedFrame [T2Space M.X] (g : FrameNonzero m D 1) : Ribbon M where
  s := a.s
  v := frameField m c a 1
  transverseField := ⟨a.curveSet, fun _ k => tape_along m f h k smoothAt_id
    (smoothAt_const (B := R) (1 : ℝ)) (fun _ j => j), tape_out m f h g⟩
  interiorPoint := a.interiorPoint
  zero := fun _ => tape_zero _ _

variable [T2Space M.X]

lemma twist_is_motion (g : ∀ t, FrameNonzero m D t) :
    Ribbon.Isotopic a (twistedFrame m f h (g 1)) := by
  have r := Ribbon.smoothFamily_const (P := R) compact_seg a
  have v : FramedCurve.RibbonFamily R M seg (fun _ => a.s) (uncurry (frameField m c a)) :=
    ⟨r.compact, r.localFamilyParametrization, fun _ k => tape_along m f h k smoothAt_snd smoothAt_fst (fun _ j => j.2),
      fun _ k => tape_out m f h (g _) _ k.2⟩
  exact Ribbon.isotopic v rfl (fun _ _ => congrFun (tape_exteriorSupport m f).symm _) rfl
    (fun _ _ => rfl)

lemma supportInChart_twist (g : FrameNonzero m D 1) {S' : Solid → Prop}
    (rule : ∀ q, S (twistMap m true q) ↔ S' q) :
    SupportInChart (9/10) (twistChart m c) (twistedFrame m f h g) S' where
  support_iff q r := (f.support_iff _ ((barrel_roll ..).mpr r)).trans (rule _)
  up q r l k := by
    have v := (barrel_roll m true q).mpr r
    change frameField m c a 1 (c.f _) = derivAt ambientSpace M (c.f ∘ twistMap m true) q
      Diagram.vertical
    have s : SmoothAt ambientSpace ambientSpace (twistMap m true) q :=
      LocalDiffeoAt.smoothAt ((roll_pos m true).regular _)
    change c.f (twistMap m true q) ∈ a.s at k
    rw [tape_on _ _ v k, (c.regular v).smoothAt.d_comp s,
      ContinuousLinearMap.comp_apply, spark_roll _ ((le_abs_self _).trans l),
      pushedFrame, rotateAt, twist_preserves_axis, one_mul]

lemma rest (g : FrameNonzero m D 1)
    {E : Bool → LocalCrossings.CylinderModel.X → Solid} {b T}
    (f' : SupportInChart 1 c b T) (i : FramedTubes T E) (g' : FrameNonzero m E 1)
    (e : Away c a b) :
    Away (twistChart m c) (twistedFrame m f h g) (twistedFrame m f' i g') := by
  intro x n
  apply tape_respects
  apply e
  rintro ⟨q, ⟨r, y⟩, rfl⟩
  exact n ⟨twistMap m false q, ⟨(barrel_roll ..).mpr r, y⟩,
    congrArg c.f (roll_inv m false q)⟩

end FrameTwist
end Diagram.LocalCrossings

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
namespace Diagram.LocalCrossings
open Manifold.Gluing Manifold.TangentOrientation Manifold.Cutting
open Set Function Filter
open Skein.FramedFamily Skein.FramedCurve
open scoped _root_.Manifold ContDiff _root_.Topology

open Skein.TangleCategory Disk.Barrel
open Skein

namespace FrameTwist

variable {M : OpenManifold 3} {o : Orientation.Field M} (m : BendProfile)

def cutoffAngle (x : ℝ) : ℝ := 1/2 * (cutoff (-x) - cutoff x - 1)

lemma smoothAt_dim (x) : SmoothAt R R cutoffAngle x :=
  (smoothAt_const (B := R) (1/2 : ℝ)).mul
    (((smoothAt_id.neg.comp_smoothMap (smoothAt_fade _)).sub (smoothAt_fade x)).sub
        (smoothAt_const (B := R) (1 : ℝ)))

lemma dim_left (x) (l : x < -(19/20)) : cutoffAngle x = 0 := by
  rw [cutoffAngle, fade_hi (by linarith : 19/20 ≤ -x), fade_lo (by linarith)]
  ring

lemma dim_right (x) (l : 19/20 < x) : cutoffAngle x = -1 := by
  rw [cutoffAngle, fade_lo (by linarith : -x ≤ 9/10), fade_hi l.le]
  ring

lemma spark_one (q) : rotateAt m 1 q = rotatedNormal (correctedAngle m (axisCoord q)) := by
  rw [rotateAt, one_mul]

lemma west_rotateAt (x) : rotateAt m 1 (core (m.bentTube false) x) = vertical := by
  have n := m.bentTube_k false x
  change _ < -1 * _ at n
  rw [spark_one, dial_west m (by linarith), spark_zero]

open Skein.SeparatingCut.Phases

lemma zen_palindrome (x) :
    flipUnit (rotateNormal x firstUnit) = rotateNormal (-x) firstUnit := by
  apply inPlane.injective
  rw [flip_plane, rotateNormal, rotateNormal, Manifold.PlanarIsotopy.spin_neg, rotationMatrix_plane,
      rotationMatrix_plane, firstAxis_plane,
    mul_one, mul_one, Circle.coe_inv_eq_conj]

lemma spark_half : rotatedNormal (1/2) = -vertical := by
  rw [rotatedNormal,show (1/2:ℝ) = rowHeight true by simp [rowHeight,sideSign],
    rotateNormal_half, _root_.map_neg, quarterTurn_zen]
  apply extPoint
  · exact (neg_zero (G := ℝ)).symm
  rw [normalCoord_axialPoint, normalCoords, normalCoords, ← _root_.map_neg]
  rfl

lemma east_rotateAt (x : ℝ) :
    rotateAt m 1 (core (m.bentTube true) x) =
      derivAt LocalCrossings.CylinderModel ambientSpace (m.bentTube true) (x, 0)
        (0, rotateNormal (cutoffAngle x) firstUnit) := by
  rw [spark_one, m.bentTube_x, sideSign, ite_eq_left rfl, one_mul, one_mul,
    dial_east m (m.parameter_lt_roundedAbs x).le]
  by_cases p : 1/2 < x
  · rw [m.high_roundedAbs _ _ _ (by simpa [sideSign] using p),
      m.roundedAbs_eq x ((by linarith : 1/4 ≤ x).trans (le_abs_self _)),abs_of_pos (by linarith : 0 < x)]
    have e : 1/2 - 1/2 * cutoff x = cutoffAngle x + 1 := by
      rw [cutoffAngle, fade_lo (by linarith : -x ≤ 9/10)]; ring
    rw [rotatedNormal, e, rotateNormal, spin_period]
    rfl

  by_cases n : x < -(1/2)
  · rw [m.low_roundedAbs _ _ _ (by simpa [sideSign] using n),
      m.roundedAbs_eq x ((by linarith : 1/4 ≤ -x).trans (neg_le_abs _)),abs_of_neg (by linarith : x < 0)]
    have e : 1/2 - 1/2 * cutoff (-x) = -cutoffAngle x := by
      rw [cutoffAngle, fade_lo (by linarith : x ≤ 9/10)]; ring
    rw [rotatedNormal, e, zen_palindrome]
  have e : cutoffAngle x = rowHeight false := by
    rw [cutoffAngle, fade_lo (by linarith : -x ≤ 9/10), fade_lo (by linarith : x ≤ 9/10)]
    norm_num [rowHeight, sideSign]
  have l : m.roundedAbs x ≤ 9/10 := by
    rcases le_total (1/4) |x| with u|u
    · rw [m.roundedAbs_eq x u]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    exact (m.roundedAbs_le x u).trans (by norm_num)
  rw [fade_lo l, mul_zero, sub_zero, spark_half, e, rotateNormal_half, ← m.lick_roundedAbs true x,
    ← _root_.map_neg (derivAt LocalCrossings.CylinderModel ambientSpace _ (x, 0))]
  congr 1
  exact Prod.ext (neg_zero) rfl

lemma frameNonzero : FrameNonzero m m.bentTube 1 := by
  rintro (_|_) x
  · exact ⟨_, firstAxis_ne, by rw [west_rotateAt, m.lick_roundedAbs]⟩
  exact ⟨_, zenith _, east_rotateAt ..⟩

variable {c : Chart o} {b : Ribbon M} [T2Space M.X]

def twistedDiagram (f : SupportInChart 1 c b m.smoothingSupport) : Ribbon M :=
  twistedFrame m f m.bentTube_framedTubes (frameNonzero m)

lemma curl [SecondCountableTopology M.X] (f : SupportInChart 1 c b m.smoothingSupport) :
    Ribbon.Twist o b (twistedDiagram m f) (-1) := by
  refine (m.bentTube_framedTubes.arcTube f (by norm_num) le_rfl true).twist rfl
    (r := 19/20) (by norm_num) (by norm_num) (by norm_num) ?_
    cutoffAngle smoothAt_dim dim_left dim_right ?_
  · intro y n
    change b.v y = frameField m c b 1 y
    by_cases k : y ∈ strip c (19/20)
    · by_cases j : y ∈ b.s
      · obtain ⟨q, ⟨r, l⟩, rfl⟩ := k
        rw [tape_on _ _ r j, pushedFrame, f.up _ r r.1 j]
        obtain ⟨a, x, rfl⟩ := (m.bentTube_framedTubes.support_iff _).mp ((f.support_iff _ r).mp j)
        cases a
        · rw [west_rotateAt]
        · exact (n ⟨x, abs_le.mp ((m.bentTube_framedTubes.range_le true _ (by norm_num)).mp l),
                rfl⟩).elim
      rw [tape_zero _ _ j, b.zero y j]
    exact (tape_rest m f 1 k).symm
  · intro x k
    have l : |x| ≤ 1 := k.trans (by norm_num)
    change frameField m c b 1 (c.f (core (m.bentTube true) x)) = _
    rw [tape_on _ _ (m.bentTube_framedTubes.bar true l) (m.bentTube_framedTubes.mark f true l),
      pushedFrame, east_rotateAt, m.bentTube_framedTubes.push _ _ l]

end FrameTwist

open FrameTwist

theorem reversal_rule : ReversalRule where
  again Y {c m a p b} v s := by
    refine ⟨_, _, _, ⟨twistChart m c, m, ?_, ?_⟩,
      twist_is_motion m v.cross (m.realizes_tubes true) (stitch_frameNonzero m true),
      twist_is_motion m v.throughLanes framed_tubes (straightTubeMap_frameNonzero m),
      curl m v.bent⟩
    · exact ⟨supportInChart_twist _ _ _ _ (front m true), supportInChart_twist _ _ _ _ (back_X m),
        supportInChart_twist _ _ _ _ (keep m),
        rest _ _ _ _ _ _ _ (v.crossing_agrees_off.symm),
        rest _ _ _ _ _ _ _ (v.crossing_agrees_off.symm.trans v.smoothing_agrees_off)⟩
    rw [Split, FrameTwist.twist_fixes_entryPoint, FrameTwist.twist_fixes_entryPoint]
    exact s

end Diagram.LocalCrossings

end

end OAI.Geometry.ExoticSphere
