import OAI.Geometry.ExoticSphere.CrossingBounds.CrossingStates

/-!
Height and lateral adjustments let two vertical strands pass through an enclosure while the hoop
exits at a prescribed end.
-/

/-! Height and drift for the pair placement. -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace CrossingBounds
open Manifold.Gluing Manifold.Cutting Manifold.Surface
open Set Filter Function _root_.Topology
open scoped ContDiff
open Skein.FramedFamily
open Skein
open Manifold.SupportedIsotopy (axes)

open Skein.WeightedTangle
open Skein.WeightedTangle.Crossing (Offset)
set_option genInjectivity false

namespace Enclosure

lemma sign_flip (b) : sign (!b) = -sign b := by cases b <;> norm_num [sign]

lemma abs_sign (b) : |sign b| = 1 := by cases b <;> norm_num [sign]

lemma abs_scale (b x) : |sign b * x| = |x| := by rw [abs_mul,abs_sign,one_mul]

lemma twice_sign (b x) : sign b * (sign b * x) = x := by
  rw [← mul_assoc, ← sq, sign_sq, one_mul]

lemma abs_at {b : Bool} {x} (hx : 0 ≤ sign b * x) : |x| = sign b * x := by
  rw [← abs_scale b, abs_of_nonneg hx]

lemma abs_pick (x : ℝ) : ∃ b, |x| = sign b * x :=
  if h : 0 ≤ x then ⟨true, by simp [sign, abs_of_nonneg h]⟩
  else ⟨false, by simp [sign, abs_of_neg (not_le.mp h)]⟩

variable {m : ℕ} [EvenSize m] (i : Fin m)

def mid := axialPosition i + 50

def angleAt (r : ℝ) := angle m (mid i + r)

def angularOffset (y : Circle) := offset m (mid i) y

lemma angleAt_angularOffset (y) : angleAt i (angularOffset i y) = y := angle_offset ..

lemma angularOffset_angleAt {r} (h : |r| < 100) : angularOffset i (angleAt i r) = r :=
  offset_exact _ _ (by linarith [floor_length m])

def poleOffset (b : Bool) := sign b * 50

lemma abs_poleOffset (b) : |poleOffset b| = 50 := by rw [poleOffset,abs_scale]; norm_num

lemma mark_angleAt_add (b x) :
    angleAt i (poleOffset b + x) = angle m (axialPosition (leg i b) + x) := by
  cases b
  · refine congrArg (angle m) ?_
    dsimp [mid, leg, poleOffset, sign]
    simp only [Bool.cond_false]
    ring
  rw [leg, Bool.cond_true, successorIndex_Y, sub_add_eq_add_sub, angle_periodOffset_sub]
  refine congrArg (angle m) ?_
  dsimp [mid, poleOffset, sign]
  simp only [Bool.cond_true]
  ring

lemma mark_angleAt (b) : angleAt i (poleOffset b) = (foot (leg i b)).1 := by
  simpa only [foot, add_zero] using mark_angleAt_add i b 0

lemma pole_of_adjacent {k : Fin m} {r} (h : |r| < 100)
    (e : angleAt i r = (foot k).1) :
    ∃ b, k = leg i b ∧ r = poleOffset b := by
  obtain ⟨b, u⟩ := abs_pick r
  have v : |r - poleOffset b| < 100 := by
    rw [← abs_scale b, mul_sub, poleOffset, twice_sign, ← u, abs_lt]
    constructor <;> linarith [abs_nonneg r]

  rw [← add_sub_cancel (poleOffset b) r, mark_angleAt_add] at e
  obtain ⟨j, l⟩ := near_Y (leg i b) (j := k) e (by rw [add_sub_cancel_left]; exact v)
  exact ⟨b, j.symm, by linarith⟩

def transverseOffset (b : Bool) := cond b (transversePosition i - 100) (transversePosition i)

lemma angle_transverseOffset (b r) :
    angle m (transverseOffset i b - r) = angle m (transversePosition (leg i b) - r) := by
  cases b
  · rfl
  rw [leg, Bool.cond_true, successorIndex_X, add_sub_right_comm, angle_periodOffset_add]
  rfl

lemma base_local (b) {r} (h : |r| < 10) :
    base i (angle m (axialPosition (leg i b) + r)) = transverseOffset i b := by
  cases b
  · exact base_left _ h
  · exact base_right _ h

lemma base_mark (b) :
    angle m (base i (angleAt i (poleOffset b))) = (foot (leg i b)).2 := by
  have g : base i (angleAt i (poleOffset b)) = transverseOffset i b := by
    rw [← add_zero (poleOffset b), mark_angleAt_add, base_local _ _ (by norm_num)]
  rw [g]
  simpa only [foot, sub_zero] using angle_transverseOffset i b 0

lemma base_differential_mark (b v) :
    (base i).differential (angleAt i (poleOffset b)) v = 0 := by
  rw [← add_zero (poleOffset b), mark_angleAt_add]
  exact SmoothGraph.differential_flat _ ((continuous_abs.continuousAt.eventually
    (gt_mem_nhds (by norm_num : |(0:ℝ)| < 10))).mono fun _ => base_local i b) v

/-- Unsigned lift. -/
def heightAdjustment (x : ℝ) :=
  (1 - cutoff 60 61 x) * (53 + cutoff 67 68 x * (curve x - 68))

lemma heightAdjustment_smooth : ContDiff ℝ ∞ heightAdjustment :=
  (contDiff_const.sub (cutoff_smooth ..)).mul
    (contDiff_const.add ((cutoff_smooth ..).mul (curve_smooth.sub contDiff_const)))

lemma heightAdjustment_low {x} (h : |x| ≤ 60) : heightAdjustment x = 0 := by
  rw [heightAdjustment, cutoff_one (by norm_num) h, sub_self, zero_mul]

lemma heightAdjustment_high {x} (h : 68 ≤ |x|) : heightAdjustment x = 53 := by
  rw [heightAdjustment, cutoff_zero (by norm_num) (by norm_num) (by linarith),
    cutoff_zero (by norm_num) (by norm_num) h]
  ring

lemma heightAdjustment_mid {x} (h : 61 ≤ |x|) (k : |x| ≤ 67) :
    heightAdjustment x = |x| - 15 := by
  rw [heightAdjustment, cutoff_zero (by norm_num) (by norm_num) h, cutoff_one (by norm_num) k,
    curve_far (by linarith)]
  ring

private lemma heightAdjustment_inner {x} (h : |x| ≤ 61) : 0 ≤ heightAdjustment x ∧ heightAdjustment x ≤ 46 := by
  by_cases k : |x| ≤ 60
  · rw [heightAdjustment_low k]; norm_num
  obtain ⟨l, r⟩ := cutoff_mem 60 61 x
  rw [heightAdjustment, cutoff_one (r := 67) (by norm_num : (67 : ℝ) < 68) (by linarith),
      curve_far (by linarith)]
  constructor <;> nlinarith

private lemma heightAdjustment_outer {x} (h : 67 ≤ |x|) : 52 ≤ heightAdjustment x ∧ heightAdjustment x ≤ 53 := by
  by_cases k : 68 ≤ |x|
  · rw [heightAdjustment_high k]; norm_num
  obtain ⟨l, r⟩ := cutoff_mem 67 68 x
  rw [heightAdjustment, cutoff_zero (by norm_num) (by norm_num) (by linarith),
      curve_far (by linarith)]
  constructor <;> nlinarith

lemma heightAdjustment_range (x) : 0 ≤ heightAdjustment x ∧ heightAdjustment x ≤ 53 := by
  rcases le_total |x| 61 with h|h
  · constructor <;> linarith [heightAdjustment_inner h]
  rcases le_total 67 |x| with k|k
  · constructor <;> linarith [heightAdjustment_outer k]
  rw [heightAdjustment_mid h k]; constructor <;> linarith

lemma heightAdjustment_narrow {x} (h : heightAdjustment x < 51) : |x| < 67 :=
  lt_of_not_ge (fun k => by linarith [heightAdjustment_outer k])

lemma heightAdjustment_inv {x} (h : 49 < heightAdjustment x) (k : heightAdjustment x < 51) :
    heightAdjustment x = |x| - 15 :=
  heightAdjustment_mid (le_of_not_gt fun l => by linarith [heightAdjustment_inner l.le])
    (heightAdjustment_narrow k).le

variable (d : Bool)

def heightProfile : HeightAdjustment where
  toSmoothGraph := (periodicGraph m (mid i) heightAdjustment heightAdjustment_smooth (d := 68)
    (by linarith [floor_length m]) (fun _ h => heightAdjustment_high h.le)).scale (sign d)
  bound y := by
    change |sign d * heightAdjustment (angularOffset i y)| ≤ _
    rw [abs_scale, abs_le]
    constructor <;> linarith [heightAdjustment_range (angularOffset i y)]

lemma heightProfile_val (y) :
    heightProfile i d y = sign d * heightAdjustment (angularOffset i y) := rfl

lemma heightProfile_angleAt {r} (h : |r| < 100) :
    heightProfile i d (angleAt i r) = sign d * heightAdjustment r := by
  rw [heightProfile_val, angularOffset_angleAt _ h]

lemma heightProfile_low {r} (h : |r| ≤ 60) :
    heightProfile i d (angleAt i r) = 0 := by
  rw [heightProfile_angleAt _ _ (by linarith), heightAdjustment_low h, mul_zero]

lemma heightProfile_flat (b) : FlatNearFoot (heightProfile i d) (leg i b) := by
  intro r h
  rw [← mark_angleAt_add]
  apply heightProfile_low
  linarith [abs_add_le (poleOffset b) r, abs_poleOffset b]

lemma heightProfile_differential (b) {r} (l : 61 < sign b * r) (h : sign b * r < 67) (v) :
    (heightProfile i d).differential (angleAt i r) ((scaledTangent m (angleAt i r)).symm v) =
      sign d * (sign b * v) := by
  have g :
      (fun x => heightProfile i d (angleAt i x)) =ᶠ[𝓝 r] fun x => sign d * (sign b * x - 15) := by
    filter_upwards [(continuous_const.mul continuous_id').continuousAt.eventually
      (Ioo_mem_nhds l h)] with x hx
    obtain ⟨u, w⟩ : 61 < sign b * x ∧ sign b * x < 67 := hx
    have e : |x| = sign b * x := abs_at (by linarith)
    rw [heightProfile_angleAt _ _ (by linarith), heightAdjustment_mid (by linarith) (by linarith),
        e]
  exact SmoothGraph.differential_angle _ g
    (((((TangentMap.self (A := R) r v).scale (sign b)).sub (TangentMap.rc 15)).eq
      (sub_zero _)).scale (sign d))

private lemma heightAdjustment_ext {a b : HeightAdjustment} (h : ∀ y, a y = b y) : a = b := by
  cases a; cases b
  cases SmoothGraph.ext h
  rfl

private def interpolateHeight (a : HeightAdjustment) (t : Topology.Prism.interval) :
    HeightAdjustment where
  toSmoothGraph := (0 : SmoothGraph).blend a.toSmoothGraph t.val
  bound y := by
    change |(_ : ℝ)*0 + (t.val:ℝ)*a y| ≤ _
    rw [mul_zero, zero_add, abs_mul, abs_of_nonneg t.prop.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) t.prop.2).trans (a.bound y)

private lemma asc_flat (b t) :
    FlatNearFoot (interpolateHeight (heightProfile i d) t) (leg i b) := by
  intro r h
  change (_ : ℝ)*0 + (t.val : ℝ)*heightProfile i d _ = 0
  rw [heightProfile_flat i d b r h]
  ring

def movingState (t : Topology.Prism.interval) : State (leg i) :=
  twoState i (fun b => interpolate (tie i b) Crossing.collision t) _
    (fun b => asc_flat i d b t)

def centerState : State (leg i) where
  profile := ⟨base i, 0⟩
  height := heightProfile i d
  resolutions _ := Crossing.collision
  inj := leg_inj i
  matchSlot b := by
    rw [← twoSlotProfile_hit]
    exact (twoState i (fun _ => Crossing.collision) _ (heightProfile_flat i d)).matchSlot b
  catchSlot k := by
    rw [← twoSlotProfile_hit]
    exact (twoState i (fun _ => Crossing.collision) _ (heightProfile_flat i d)).catchSlot k

lemma movingState_zero : movingState i d 0 = tied i := by
  apply State.ext
  · simp only [movingState, twoState, interpolate_zero, tied]
  · apply heightAdjustment_ext
    intro y
    change (1-0)*0 + 0*heightProfile i d y = 0
    ring
  exact funext (fun _ => interpolate_zero ..)

lemma movingState_one : movingState i d 1 = centerState i d := by
  apply State.ext
  · simp only [movingState, twoState, interpolate_one, centerState, twoSlotProfile_hit]
  · apply heightAdjustment_ext
    intro y
    change (1-1)*0 + 1*heightProfile i d y = heightProfile i d y
    ring
  exact funext (fun _ => interpolate_one ..)

lemma movingState_smoothFamily (M : AnnularWords.Models) :
    PhasedTangle.InsertionPlot (fun t => ((movingState i d t).op M).pack) :=
  (State.op_smoothFamily M (movingState i d) ⟨_, _, fun _ => (twoSlotProfile_interpolate ..).symm⟩
    ⟨_, _, fun _ => rfl⟩ (fun _ => ⟨_, _, fun _ => rfl⟩)).pack

private def outward (y : ℝ) :=
  Real.smoothTransition (y-61) - Real.smoothTransition (-y-61)

private lemma outward_smooth : ContDiff ℝ ∞ outward :=
  (Real.smoothTransition.contDiff.comp (by fun_prop)).sub
    (Real.smoothTransition.contDiff.comp (by fun_prop))

private lemma outward_mono : Monotone outward :=
  fun _ _ h => sub_le_sub (Real.smoothTransition.monotone (by linarith))
    (Real.smoothTransition.monotone (by linarith))

private lemma outward_bound (y) : |outward y| ≤ 1 :=
  abs_le.mpr ⟨(by linarith : (-1 : ℝ) ≤ 0-1).trans
    (sub_le_sub (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)),
    (sub_le_self _ (Real.smoothTransition.nonneg _)).trans (Real.smoothTransition.le_one _)⟩

private lemma outward_middle {y} (h : |y| ≤ 61) : outward y = 0 := by
  rw [abs_le] at h
  rw [outward, Real.smoothTransition.zero_of_nonpos (by linarith),
    Real.smoothTransition.zero_of_nonpos (by linarith),sub_self]

private lemma outward_far (b) {y} (h : 62 ≤ sign b * y) : outward y = sign b := by
  cases b
  · change 62 ≤ -1 * y at h
    rw [outward, Real.smoothTransition.zero_of_nonpos (by linarith),
      Real.smoothTransition.one_of_one_le (by linarith),zero_sub]
    rfl
  change 62 ≤ 1 * y at h
  rw [outward, Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.zero_of_nonpos (by linarith),sub_zero]
  rfl

private def exitBump (t : ℝ) := cutoff (1/2) 1 (t-50) * (t-49)

private lemma exitBump_smooth : ContDiff ℝ ∞ exitBump :=
  ((cutoff_smooth ..).comp (by fun_prop)).mul (by fun_prop)

private lemma exitBump_range (t) : 0 ≤ exitBump t ∧ exitBump t ≤ 2 := by
  by_cases h : 1 ≤ |t-50|
  · rw [exitBump, cutoff_zero (by norm_num) (by norm_num) h]
    norm_num
  obtain ⟨l, r⟩ := abs_lt.mp (not_le.mp h)
  obtain ⟨a, b⟩ := cutoff_mem (1/2) 1 (t-50)
  rw [exitBump]
  constructor <;> nlinarith

def bendCoord (t y : ℝ) := y + exitBump t * outward y

lemma bendCoord_low {t : ℝ} (h : t ≤ 49) (y) : bendCoord t y = y := by
  rw [bendCoord, exitBump, cutoff_zero (by norm_num) (by norm_num)
    ((by linarith : 1 ≤ -(t-50)).trans (neg_le_abs _))]
  ring

lemma bendCoord_middle (t) {y} (h : |y| ≤ 61) : bendCoord t y = y := by
  rw [bendCoord, outward_middle h, mul_zero, add_zero]

lemma bendCoord_mark (t b) : bendCoord t (poleOffset b) = poleOffset b :=
  bendCoord_middle t ((abs_poleOffset b).trans_le (by norm_num))

lemma bendCoord_bound (t y) : |bendCoord t y - y| ≤ 2 := by
  rw [bendCoord, add_sub_cancel_left, abs_mul, abs_of_nonneg (exitBump_range t).1]
  exact (mul_le_of_le_one_right (exitBump_range t).1 (outward_bound y)).trans
    (exitBump_range t).2

lemma bendCoord_wall {t} (h : |t-50| ≤ 1/2) (b) {y} (k : 62 ≤ sign b * y) :
    bendCoord t y = y + sign b * (t-49) := by
  rw [bendCoord, exitBump, cutoff_one (by norm_num) h, outward_far b k]
  ring

lemma bendCoord_strict (t) : StrictMono (bendCoord t) :=
  fun _ _ h => add_lt_add_of_lt_of_le h
    (mul_le_mul_of_nonneg_left (outward_mono h.le) (exitBump_range t).1)

lemma bendCoord_positive (t) :
    Manifold.Orientation.PreservesOrientation Manifold.Orientation.realOrientation
      Manifold.Orientation.realOrientation (bendCoord t) := by
  let f y := exitBump t * outward y
  have s : ContDiff ℝ ∞ f := contDiff_const.mul outward_smooth
  have m : Monotone f :=
    fun _ _ h => mul_le_mul_of_nonneg_left (outward_mono h) (exitBump_range t).1
  change Manifold.Orientation.PreservesOrientation Manifold.Orientation.realOrientation
    Manifold.Orientation.realOrientation (fun y : ℝ => y + f y)
  apply Manifold.Orientation.positive_real (contDiff_id.add s)
  intro x
  rw [deriv_fun_add (by fun_prop) (s.differentiable (by simp) x), deriv_id]
  exact add_pos_of_pos_of_nonneg zero_lt_one m.deriv_nonneg

lemma bendCoord_smooth {k : ℕ} {A : OpenManifold k} {t y : A.X → ℝ} {p}
    (h : SmoothAt A R t p) (l : SmoothAt A R y p) :
    SmoothAt A R (fun x => bendCoord (t x) (y x)) p :=
  l.add ((h.post _ exitBump_smooth R.atlas.dim).mul (l.post _ outward_smooth R.atlas.dim))

section
variable {t : ℝ} (h : |t-50| ≤ 1/2)

def endpointOffset (b : Bool) := sign b * 64

lemma endpointOffset_size (b) : |endpointOffset b| = 64 := by rw [endpointOffset,abs_scale]; norm_num

include h

lemma bendCoord_endpointOffset (b) : bendCoord t (endpointOffset b) = sign b * (t+15) := by
  rw [endpointOffset, bendCoord_wall h b (by rw [twice_sign]; norm_num)]
  ring

lemma heightAdjustment_bendCoord_endpointOffset (b) :
    heightAdjustment (bendCoord t (endpointOffset b)) = t := by
  obtain ⟨l, r⟩ := abs_le.mp h
  have s : |bendCoord t (endpointOffset b)| = t+15 := by
    rw [bendCoord_endpointOffset h, abs_scale, abs_of_nonneg (by linarith)]
  rw [heightAdjustment_mid (by linarith) (by linarith), s]; ring

lemma heightAdjustment_exit (y) :
    t = heightAdjustment (bendCoord t y) ↔ ∃ b, y = endpointOffset b := by
  constructor
  · intro e
    obtain ⟨l, r⟩ := abs_le.mp h
    obtain ⟨b, u⟩ := abs_pick (bendCoord t y)
    refine ⟨b, (bendCoord_strict t).injective ?_⟩
    have g : sign b * bendCoord t y = t + 15 := by
      rw [heightAdjustment_inv (by linarith) (by linarith), u] at e
      linarith
    rw [bendCoord_endpointOffset h, ← g, twice_sign]
  rintro ⟨b, rfl⟩
  exact (heightAdjustment_bendCoord_endpointOffset h b).symm

lemma differential_endpointOffset (b v) :
    let y := angleAt i (bendCoord t (endpointOffset b))
    (heightProfile i d).differential y ((scaledTangent m y).symm v) =
      sign d * (sign b * v) := by
  have s : sign b * bendCoord t (endpointOffset b) = t+15 := by rw [bendCoord_endpointOffset h,twice_sign]
  obtain ⟨l, r⟩ := abs_le.mp h
  exact heightProfile_differential i d b (by linarith) (by linarith) v

end

variable {k : ℕ} {A : OpenManifold k} {t y : A.X → ℝ} {p : A.X} {v : ModelSpace A} {s r : ℝ}

lemma tangentMap_at_mark (Y : TangentMap A R y p v r) (b) (e : y p = poleOffset b) :
    TangentMap A R (fun x => bendCoord (t x) (y x)) p v r :=
  Y.germ (by
    have h : |y p| < 61 := by rw [e,abs_poleOffset]; norm_num
    filter_upwards [(show ContinuousAt y p from Y.smooth.continuous).abs.eventually
        (gt_mem_nhds h)] with q hq
    exact (bendCoord_middle (t q) hq.le).symm)

lemma tangentMap_at_endpointOffset (T : TangentMap A R t p v s) (Y : TangentMap A R y p v r) (b)
    (h : |t p - 50| < 1/2) (e : y p = endpointOffset b) :
    TangentMap A R (fun x => bendCoord (t x) (y x)) p v (r + sign b * s) := by
  apply (Y.add (((T.sub (TangentMap.rc 49)).eq (sub_zero _)).scale (sign b))).germ
  have g : 62 < sign b * y p := by rw [e,endpointOffset,twice_sign]; norm_num
  filter_upwards [((show ContinuousAt t p from T.smooth.continuous).sub
        continuousAt_const).abs.eventually (gt_mem_nhds h),
    (continuousAt_const.mul (show ContinuousAt y p from Y.smooth.continuous)).eventually (lt_mem_nhds g)] with q hq gq
  exact (bendCoord_wall hq.le b gq.le).symm

end Enclosure
end CrossingBounds

end

end OAI.Geometry.ExoticSphere
