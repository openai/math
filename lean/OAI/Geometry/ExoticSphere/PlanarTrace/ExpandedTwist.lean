import OAI.Geometry.ExoticSphere.PlanarTrace.ExpandedCrossing
import OAI.Geometry.ExoticSphere.PlanarTrace.TwistProfile

/-!
The offset strands in a full twist form a two-crossing braid. The twist and crossing calculations
give the local evaluation rules.
-/

/-! ## Expanded twist -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace PlanarTrace
open Set Function Filter _root_.Topology
open Manifold.Gluing Manifold.Cutting
open Skein hiding unitSphere
open Skein.FramedFamily Skein.TangleCategory Skein.FramedCurve

open Disk.Barrel Diagram
open Disk.CouponChart Disk.WritheRelations Disk.Matching
open OAI.Algebra.BigradedComplex (Degree)
open AnnularWords (writheShift)
open Manifold.TangentOrientation Manifold.Surface
open Skein.SeparatingCut.Phases

open Skein.Projection.Braid

namespace TwistProfile
variable {k : ℤ} (S : TwistProfile k)

def angle (t) := 2 * Real.pi * (-S.turns t)

def laneOffset (r) (i) (t) :=
  (r * strandY i * Real.cos (S.angle t), r * strandY i * Real.sin (S.angle t))

lemma laneOffset_radial (r i t) :
    radial (axisPoint t (S.laneOffset r i t)) =
      rotationMatrix (spin (-S.turns t)) (r • offset i) := by
  apply inPlane.injective
  rw [rotationMatrix_plane, map_smul]
  change _ = (Circle.exp (S.angle t) : ℂ) * _
  apply Complex.ext <;>
    simp [inPlane, radial, laneOffset, -Complex.ofReal_sin, -Complex.ofReal_cos, offset,
        Circle.coe_exp,
      zip2_fst, zip2_snd] <;> ring

lemma laneOffset_rotation (r i t) :
    S.twistedCoords (axisPoint t (S.laneOffset r i t)) = r • offset i := by
  erw [twistedCoords, TwistProfile.rotation, S.laneOffset_radial, ← ContinuousLinearMap.comp_apply,
      ← rotationMatrix_mul,
    ← Winding.spin_add, add_neg_cancel, Winding.spin_zero, rotationMatrix_one]
  rfl

lemma level (t v r i) :
    S.twistedCoords (axisPoint t v) = r • offset i ↔ v = S.laneOffset r i t := by
  rw [← S.laneOffset_rotation r i t]
  refine ⟨fun h => ?_, by rintro rfl; rfl⟩
  have e : (v.2, -v.1) = ((S.laneOffset r i t).2, -(S.laneOffset r i t).1) :=
    zip2.injective ((PositiveDet.spinny (S.rotation t)).bij.1 h)
  exact Prod.ext (neg_inj.mp (congrArg Prod.snd e)) (congrArg Prod.fst e)

lemma diff_angle : Differentiable ℝ S.angle := by
  have d : Differentiable ℝ S.turns := fun t =>
    ((smoothAt_self_iff ..).mp (S.smooth t)).self_of_nhds.differentiableAt (by simp)
  exact (d.neg).const_mul _

lemma diff_laneOffset (r i) : Differentiable ℝ (S.laneOffset r i) :=
  (S.diff_angle.cos.const_mul _).prodMk (S.diff_angle.sin.const_mul _)

lemma radial_eq (x) : radial x = standardNormal 1 0 x := by simp [radial, standardNormal_one]

def parallelLanes : ParallelLanes none where
  normalCoords := S.twistedCoords
  verticalFrame t := rotationMatrix (S.rotation t) firstUnit
  laneCoords := S.laneOffset
  center _ := (0, 0)
  level := S.level
  base := by simp [laneOffset]
  limit i t _ := by
    have h : Continuous S.angle := S.diff_angle.continuous
    have c : Continuous (fun p : ℝ × ℝ => S.laneOffset p.1 i p.2) := by
      unfold laneOffset; fun_prop
    simpa only [laneOffset, zero_mul] using c.continuousAt (x := ((0 : ℝ), t)) |>.tendsto
  translate_normalCoords x t := by
    have e : radial (translateHeight x t) = radial x + t • firstUnit := by
      rw [radial, radial, firstUnit, ← map_smul, ← map_add]
      simp [translateHeight]
    rw [twistedCoords, e, map_add, map_smul]
    rfl
  narrow := fun _ _ => narrow_zero
  boundary_formula s := by
    filter_upwards [S.rotation_near_end s] with t h v
    change rotationMatrix (S.rotation t) _ = _
    rw [h, rotationMatrix_one]
    exact radial_eq _

lemma untwisted_standardFrame (t) : StandardFrame untwisted.parallelLanes t 0 :=
  Eventually.of_forall fun _ _ => (untwisted_twistedCoords _).trans (radial_eq _)

lemma framedLanes_turn {w r} (pos : 0 < r) (h : FramedLanes S.parallelLanes r w) :
    Turning w k := by
  refine ⟨S.turns, fun _ _ => (S.smooth _).continuous.continuousWithinAt,
    (eventually_lt_nhds (by norm_num : (-1 : ℝ) < -1/2)).mono fun _ i => S.left i.le,
    S.right (by norm_num), fun x m => ?_⟩
  rcases lane h m.1 m.2 with e | ⟨_,_ | _⟩
  rw [e, direction_posSMul (inv_pos.mpr pos)]
  exact pointDir_rotationMatrix _

lemma separate {r} (pos : 0 < r) (x) : Injective (fun i => S.laneOffset r i x) := by
  intro i j e
  have a : offset i = offset j := by
    apply smul_right_injective _ pos.ne'
    dsimp only at e ⊢
    rw [← S.laneOffset_rotation r i x, ← S.laneOffset_rotation r j x, e]
  exact doubleBoundary.y_strict.injective (neg_inj.mp (congrArg Prod.snd (zip2.injective a)))

lemma realizes_crossings {w r cs} (pos : 0 < r) (h : FramedLanes S.parallelLanes r w)
    (p : Projection.Braid.Diagram (S.laneOffset r) cs) :
    CrossingData w (cs.map Crossing.code) := by
  refine ⟨_, _, _, ⟨p, fun t i v => ?_,
    fun _ => (S.diff_laneOffset _ _).continuous.continuousOn,
    fun _ _ => S.separate pos _⟩, rfl⟩
  rw [h.lanes t i]
  simp only [reduceCtorEq, false_and, exists_const, or_false]
  exact exists_congr (fun _ => eq_comm)

lemma cos_eq_zero {r t i j} (pos : 0 < r) (h : Tie (S.laneOffset r) t i j) :
    Real.cos (S.angle t) = 0 :=
  by_contra fun n => h.ne (doubleBoundary.y_strict.injective
    (mul_left_cancel₀ pos.ne' (mul_right_cancel₀ n h.eq)))

lemma exists_crossing {r t d} (pos : 0 < r) (z : Real.cos (S.angle t) = 0)
    (l : 0 < d) (a : HasDerivAt S.angle d t) :
    ∃ i j, IsCrossing (S.laneOffset r) ⟨t, 0, true⟩ i j := by
  have y (i) : (S.laneOffset r i t).1 = 0 := by simp [laneOffset,z]
  have ne : (S.laneOffset r 0 t).2 ≠ (S.laneOffset r 1 t).2 :=
    fun e => zero_ne_one (S.separate pos t
      (Prod.ext ((y 0).trans (y 1).symm) e))
  obtain ⟨i, j, h⟩ : ∃ i j, (S.laneOffset r i t).2 < (S.laneOffset r j t).2 :=
    ne.lt_or_gt.elim (fun h => ⟨_, _, h⟩) (fun h => ⟨_, _, h⟩)
  have n : i ≠ j := by rintro rfl; exact h.false
  refine ⟨i, j, ⟨n, (y i).trans (y j).symm⟩, ?_, ?_, ?_, decide_eq_true h⟩
  · intro x y u
    have := u.ne
    omega
  · have slope (i) : slopeY (S.laneOffset r) t i = -(S.laneOffset r i t).2 * d :=
      (a.cos.const_mul (r * strandY i)).deriv.trans (by simp only [laneOffset]; ring)
    change slopeY _ t j < slopeY _ t i
    rw [slope, slope]
    exact mul_lt_mul_of_pos_right (neg_lt_neg h) l
  · simp [y]

end TwistProfile

namespace ExpandedTwist

open Real (smoothTransition)

def step (x : ℝ) := smoothTransition (8*x) * x

def progress (x : ℝ) := 1 - ExpandedTwist.step (1 - ExpandedTwist.step (1/2+x))

lemma step_left {x} (h : x ≤ 0) : ExpandedTwist.step x = 0 := by
  rw [ExpandedTwist.step, Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]

lemma step_right {x} (h : 1/8 ≤ x) : ExpandedTwist.step x = x := by
  rw [ExpandedTwist.step, Real.smoothTransition.one_of_one_le (by linarith), one_mul]

lemma step_lo (x) : 0 ≤ ExpandedTwist.step x := by
  rcases le_total x 0 with h | h
  · exact (step_left h).symm.le
  exact mul_nonneg (Real.smoothTransition.nonneg _) h

lemma step_bound {x} (h : x ≤ 1) : ExpandedTwist.step x ≤ 1 := by
  rcases le_total x 0 with i | i
  · rw [step_left i]; norm_num
  exact (mul_le_of_le_one_left i (Real.smoothTransition.le_one _)).trans h

lemma step_inv {y} (h : 1/8 ≤ y) (x) : ExpandedTwist.step x = y ↔ x = y := by
  refine ⟨fun e => ?_, by rintro rfl; exact step_right h⟩
  rcases le_total x 0 with i | i
  · rw [step_left i] at e; linarith
  have l : ExpandedTwist.step x ≤ x :=
    mul_le_of_le_one_left i (Real.smoothTransition.le_one _)
  rwa [step_right (by linarith)] at e

lemma progress_seg (x) : progress x ∈ seg :=
  ⟨sub_nonneg.mpr (step_bound (sub_le_self _ (step_lo _))),
    sub_le_self _ (step_lo _)⟩

lemma progress_match {t} (h : t ∈ Icc (-3/8 : ℝ) (3/8)) (x) :
    progress x = 1/2+t ↔ x = t := by
  rcases h with ⟨l, r⟩
  rw [progress,show ∀ a b : ℝ, 1 - a = b ↔ a = 1 - b by intros; constructor <;> intro <;> linarith,step_inv (by linarith),sub_right_inj,step_inv (by linarith),
    add_right_inj]

def fullTwist : TwistProfile 1 where
  turns x := -(progress x)
  smooth t := by
    have d : ContDiff ℝ (↑(⊤:ℕ∞)) step :=
      (Real.smoothTransition.contDiff.comp (by fun_prop)).mul contDiff_id
    exact (smoothAt_self_iff ..).mpr (Eventually.of_forall fun _ =>
      (contDiff_const.sub (d.comp (contDiff_const.sub
        (d.comp (contDiff_const.add contDiff_id))))).neg.contDiffAt)
  left h := by
    rw [progress, step_left (show 1/2 + _ ≤ 0 by linarith), step_right (by norm_num)]
    norm_num
  right h := by
    rw [progress, step_right (show 1/8 ≤ 1/2 + _ by linarith), step_left (by linarith)]
    norm_num

lemma angle_eq (x) : fullTwist.angle x = 2*Real.pi * progress x := by
  simp [fullTwist, TwistProfile.angle]

lemma cos_eq_zero_iff (x) :
    Real.cos (fullTwist.angle x) = 0 ↔ x = -1/4 ∨ x = 1/4 := by
  rw [angle_eq, Real.cos_eq_zero_iff]
  have e := progress_match (x := x) (t := -1/4) (by constructor <;> norm_num)
  have e' := progress_match (x := x) (t := 1/4) (by constructor <;> norm_num)
  rw [← e, ← e']
  constructor
  · rintro ⟨k, h⟩
    have l : progress x = (2 * k + 1 : ℝ) / 4 := by
      apply mul_left_cancel₀ Real.pi_ne_zero
      linarith
    have lo : (-1 : ℝ) < k := by linarith [(progress_seg x).1]
    have hi : (k : ℝ) < 2 := by linarith [(progress_seg x).2]
    norm_cast at lo hi
    rw [l]
    rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl <;> norm_num
  rintro (z | z) <;> rw [z]
  · exact ⟨0, by push_cast; ring⟩
  exact ⟨1, by push_cast; ring⟩

lemma crossing_valid {r x} (pos : 0 < r) (t : x = -1/4 ∨ x = 1/4) :
    x ∈ strandInterval ∧ ∃ i j, IsCrossing (fullTwist.laneOffset r) ⟨x, 0, true⟩ i j := by
  refine ⟨by rcases t with rfl | rfl <;> constructor <;> norm_num,
    fullTwist.exists_crossing pos ((cos_eq_zero_iff x).mpr t)
      (show 0 < 2*Real.pi*1 by positivity)
      ((((hasDerivAt_id' x).const_add (1/2)).const_mul _).congr_of_eventuallyEq ?_)⟩
  have i : x ∈ Ioo (-3/8 : ℝ) (3/8) := by
    rcases t with rfl | rfl <;> constructor <;> norm_num
  filter_upwards [isOpen_Ioo.eventually_mem i] with u j
  rw [angle_eq, (progress_match (Ioo_subset_Icc_self j) u).mpr rfl]

def crossingPair : List Crossing := [⟨-1/4, 0, true⟩, ⟨1/4, 0, true⟩]

lemma realizes_pair {r} (pos : 0 < r) :
    Projection.Braid.Diagram (fullTwist.laneOffset r) crossingPair where
  differentiable _ _ _ := fullTwist.diff_laneOffset _ _ _
  injective x _ := fullTwist.separate pos x
  sorted := by norm_num [crossingPair,precedes]
  crossings := by
    simp only [crossingPair, List.mem_cons, List.not_mem_nil, or_false]
    rintro _ (rfl | rfl)
    · exact crossing_valid pos (.inl rfl)
    exact crossing_valid pos (.inr rfl)
  complete x _ _ _ h := by
    rcases (cos_eq_zero_iff x).mp (fullTwist.cos_eq_zero pos h) with rfl | rfl
    · exact ⟨⟨_, 0, true⟩, by simp [crossingPair], rfl⟩
    exact ⟨⟨_, 0, true⟩, by simp [crossingPair], rfl⟩

lemma realizes_fullTwist {w r} (pos : 0 < r) (h : FramedLanes fullTwist.parallelLanes r w) :
    CrossingData w [(0, true), (0, true)] ∧ Turning w 1 :=
  ⟨fullTwist.realizes_crossings pos h (realizes_pair pos), fullTwist.framedLanes_turn pos h⟩

end ExpandedTwist

variable {M : OpenManifold 3} [T2Space M.X] {o : Orientation.Field M} {w v : Frame M}
  {f : Circle → M.X} {c : Chart o} {b : ℝ}
  {g g' : M.X → Skein.Euclidean 2}

lemma RealizesTwist.exists_redStrandChart {k} {S : TwistProfile k} (h : RealizesTwist S f c b w g) :
    ∃ K, RedStrandChart S.parallelLanes b c (.redLink w h.tidy) g K := by
  obtain ⟨K, _, u⟩ := tubularNeighborhood (m := .redLink w h.tidy) h.frameFunction univ_mem
  refine ⟨K, u, ⟨?_, fun _ e => nomatch e⟩, ?_, ?_, h.pos,
    fun t i => h.eq_scaledTwist.filter_mono (nhds_le_nhdsSet (narrow_zero.mem_cylinder i))⟩
  · exact fun x i => ⟨fun m => ((c.regular i).supp_iff.mp m <| rfl).elim,
      fun ⟨_, e, _⟩ => nomatch e⟩
  · change IsConnected (TangleCategory.support w)
    rw [h.single]
    exact isConnected_range h.circuit.ct
  · intro t i v
    exact ⟨fun m => congrArg lateralOf ((h.axisGraph_shape _ m.1).mp m.2),
      by rintro rfl; exact h.supportedOnGraph.mem i⟩

lemma TwistInsertion.redStrand_offset (h : TwistInsertion ExpandedTwist.fullTwist f c b w v g g') :
    RelatedWrithe o (.redLink v h.after.tidy) (.redLink w h.before.tidy) := by
  refine ⟨2, h.red_twist_shift, ?_⟩
  obtain ⟨L, l⟩ := h.after.exists_redStrandChart
  obtain ⟨R, r⟩ := h.before.exists_redStrandChart
  have p : LocalReplacement c (.redLink v h.after.tidy) (.redLink w h.before.tidy) g' g L R :=
    ⟨l.toTubularNeighborhood, r.toTubularNeighborhood, ⟨.rfl, h.out⟩, h.share⟩
  simpa only [sub_zero] using p.evaluation_difference h.after.pos
    (l.twirl ExpandedTwist.realizes_fullTwist)
    (r.flat fun t _ => TwistProfile.untwisted_standardFrame t)

lemma blueStrand (X : Manifold.Collars.OrientedManifold 3) {w f}
    (t : CompactFraming X.toOpenManifold w)
    (k : OrientedLoop X.orientation w f) (e : TangleCategory.support w = range f) :
    ∃ v s, Reframing X.orientation f w v 1 ∧
      WritheRelation X.orientation (.blueLink v s) (.blueLink w t) 1 ∧
      GradedRelation X.orientation (.blueLink v s) (.blueLink w t) (0, -1) := by
  obtain ⟨_, _, _, _, _, h⟩ := twistInsertion_slot ExpandedTwist.fullTwist t k e
  exact ⟨_, _, h.reframing_one, h.blue_twist_shift, h.blueStrand_postal⟩

lemma redStrand (X : Manifold.Collars.OrientedManifold 3) {w f}
    (t : CompactFraming X.toOpenManifold w)
    (k : OrientedLoop X.orientation w f) (e : TangleCategory.support w = range f) :
    ∃ v s, Reframing X.orientation f w v 1 ∧
      RelatedWrithe X.orientation (.redLink v s) (.redLink w t) := by
  obtain ⟨_, _, _, _, _, h⟩ := twistInsertion_slot ExpandedTwist.fullTwist t k e
  exact ⟨_, _, h.reframing_one, h.redStrand_offset⟩

end PlanarTrace

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere.PlanarTrace

theorem planar_evaluation : Disk.WritheRelations.DegreeLaws :=
  ⟨blueStrand, redStrand, fun _ _ _ _ => planar, switch⟩

end OAI.Geometry.ExoticSphere.PlanarTrace
