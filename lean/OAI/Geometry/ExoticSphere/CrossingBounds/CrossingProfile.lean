import OAI.Geometry.ExoticSphere.CrossingBounds.Hoop
import OAI.Geometry.Skein.WeightedTangle.Crossing.Model

/-!
Alternating visits of the hoop to the strands are joined by bridges. Local profiles confine possible
collisions to the prescribed patches.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace CrossingBounds
open Skein.PhasedTangle Skein.WeightedTangle
open scoped ContDiff

section
variable {m : ℕ}

def weight (i : Fin m) (b : Bool) : ℝ := if b = oddIndex i then 1 else 0

lemma weight_loop (i : Fin m) : weight i (oddIndex i) = 1 := ite_eq_left rfl

lemma wt_through (i : Fin m) : weight i (!oddIndex i) = 0 := by simp [weight]

lemma wt_ne (i : Fin m) : weight i false ≠ weight i true := by
  unfold weight; cases oddIndex i <;> simp

abbrev site (i : Fin m) := Crossing.crossingSite (weight i) Crossing.standardFraming

def stop (i : Fin m) (e : Crossing.Offset) : ColoredTangle (CrossingBounds.site i) :=
  Crossing.coloredCrossing _ _ e (.inl (wt_ne i))

def incomingResolution (i : Fin m) := if oddIndex i then Crossing.plus else Crossing.minus

def outgoingResolution (i : Fin m) := if oddIndex i then Crossing.minus else Crossing.plus

lemma incomingResolution_ne (i : Fin m) : (incomingResolution i).val ≠ 0 := by
  rw [incomingResolution]; split; exact Crossing.plus_pos.ne'; exact Crossing.minus_neg.ne

lemma outgoingResolution_ne (i : Fin m) : (outgoingResolution i).val ≠ 0 := by
  rw [outgoingResolution]; split; exact Crossing.minus_neg.ne; exact Crossing.plus_pos.ne'

lemma incomingResolution_val (i : Fin m) : (incomingResolution i).val = alternatingSign i / 4 := by
  simp only [incomingResolution, alternatingSign]; split <;> norm_num [Crossing.plus, Crossing.minus]

lemma outgoingResolution_val (i : Fin m) :
    (outgoingResolution i).val = -(alternatingSign i / 4) := by
  simp only [outgoingResolution, alternatingSign]; split <;> norm_num [Crossing.plus, Crossing.minus]

abbrev before (i : Fin m) : RegularTangle (CrossingBounds.site i) :=
  Crossing.regularCrossing _ _ (incomingResolution i) (incomingResolution_ne i)

abbrev after (i : Fin m) : RegularTangle (CrossingBounds.site i) :=
  Crossing.regularCrossing _ _ (outgoingResolution i) (outgoingResolution_ne i)

def interpolate (e f : Crossing.Offset) (t : Topology.Prism.interval) : Crossing.Offset :=
  ⟨(1-(t.val : ℝ))*e.val + (t.val : ℝ)*f.val,
    abs_le.mpr (convex_Icc _ _ (abs_le.mp e.prop) (abs_le.mp f.prop)
      (sub_nonneg.mpr t.prop.2) t.prop.1 (sub_add_cancel ..))⟩

lemma interpolate_zero (e f : Crossing.Offset) : interpolate e f 0 = e := by
  apply Subtype.ext
  change (1-(0 : ℝ))*_+0*_ = _
  simp

lemma interpolate_one (e f : Crossing.Offset) : interpolate e f 1 = f := by
  apply Subtype.ext
  change (1-(1 : ℝ))*_+1*_ = _
  simp

lemma interpolate_smoothFamily (e f : Crossing.Offset) : Crossing.OffsetPlot (interpolate e f) := by
  let a (t : ℝ) := (1-t)*e.val+t*f.val
  have h : ContDiff ℝ ∞ a := by fun_prop
  exact PlotVal.of_coord (A := Skein.FramedFamily.R) (P := Topology.Prism.interval) a (fun _ =>
    (Skein.FramedFamily.smoothAt_self_iff ..).mpr (.of_forall fun _ => h.contDiffAt))

abbrev resolutionPath (i : Fin m) := interpolate (incomingResolution i) (outgoingResolution i)

def leg (i : Fin m) (b : Bool) := cond b (successor i) i

def adjoiningLabels (i : Fin m) : (b : Bool) → RegularTangle (CrossingBounds.site (leg i b))
  | false => after i
  | true => before (successor i)

end

variable (M : AnnularWords.Models) {m : ℕ} [EvenSize m]

abbrev OneSlotMotion (i : Fin m) :=
  RegularOp (fun _ : Unit => CrossingBounds.site i) (ambientBoundary M m)

structure Station (i : Fin m) where
  start : CrossingBounds.Profile
  finish : CrossingBounds.Profile
  op : Topology.Prism.interval → OneSlotMotion M i
  smoothFamily : RegularOpPlot op
  clear : ∀ t, (op t).regularOp (fun _ => stop i (resolutionPath i t)) =
    linkWithLoop M m (start.segment finish t)

abbrev TwoSlotMotion (i : Fin m) :=
  RegularOp (fun b => CrossingBounds.site (leg i b)) (ambientBoundary M m)

variable {M}

structure Transition {i : Fin m} (s : Station M i) (r : Station M (successor i)) where
  center : CrossingBounds.Profile
  centerOp : TwoSlotMotion M i
  leftOp : Topology.Prism.interval → OneSlotMotion M i
  rightOp : Topology.Prism.interval → OneSlotMotion M (successor i)
  left_smoothFamily : RegularOpPlot leftOp
  right_smoothFamily : RegularOpPlot rightOp
  clear : (centerOp.filled (adjoiningLabels i)).toColoredTangle = linkWithLoop M m center
  clear_left : ∀ t, ((leftOp t).filled (fun _ => after i)).toColoredTangle =
    linkWithLoop M m (s.finish.segment center t)
  clear_right : ∀ t, ((rightOp t).filled (fun _ => before (successor i))).toColoredTangle =
    linkWithLoop M m (center.segment (r.start.carry i) t)
  left_start : (leftOp 0).placements () = (s.op 1).placements ()
  left_center : (leftOp 1).placements () = centerOp.placements false
  right_center : (rightOp 0).placements () = centerOp.placements true
  right_finish : (rightOp 1).placements () = (r.op 0).placements ()

variable (M m) in
structure CrossingCircuit where
  station : (i : Fin m) → Station M i
  transition : (i : Fin m) → Transition (station i) (station (successor i))
  anchor : ∀ t, CrossingBounds.Regular m
    ((Profile.level 0).segment (station (first m)).start t)

namespace Station

variable {i : Fin m} (s : Station M i)

lemma clear_start :
    ((s.op 0).filled (fun _ => before i)).toColoredTangle = linkWithLoop M m s.start := by
  have h := s.clear 0
  rw [resolutionPath, interpolate_zero, Profile.segment_zero] at h
  exact h

lemma clear_finish :
    ((s.op 1).filled (fun _ => after i)).toColoredTangle = linkWithLoop M m s.finish := by
  have h := s.clear 1
  rw [resolutionPath, interpolate_one, Profile.segment_one] at h
  exact h

lemma start_regular : CrossingBounds.Regular m s.start := by
  rw [← linkWithLoop_disjointWeights_iff (M := M), ← s.clear_start]
  exact RegularTangle.disjointWeights _

lemma finish_regular : CrossingBounds.Regular m s.finish := by
  rw [← linkWithLoop_disjointWeights_iff (M := M), ← s.clear_finish]
  exact RegularTangle.disjointWeights _

end Station
end CrossingBounds

end

end OAI.Geometry.ExoticSphere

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
open Skein.WeightedTangle.Crossing (Offset bump)

variable (m : ℕ) [EvenSize m]

private lemma centered (c : ℝ) (y : Circle) :
    ∃ x : ℝ, |x| ≤ length m / 2 ∧ angle m (c+x) = y := by
  obtain ⟨x, ⟨l, r⟩, e⟩ := exists_angle_preimage m y (c-length m/2)
  exact ⟨x-c, abs_le.mpr (by constructor <;> linarith), by rwa [add_sub_cancel ..]⟩

def offset (c : ℝ) (y : Circle) := (centered m c y).choose

lemma offset_bound (c : ℝ) (y) : |offset m c y| ≤ length m / 2 :=
  (centered m c y).choose_spec.1

lemma angle_offset (c : ℝ) (y) : angle m (c+offset m c y) = y :=
  (centered m c y).choose_spec.2

lemma offset_exact (c : ℝ) {x} (hx : |x| < length m / 2) :
    offset m c (angle m (c+x)) = x := by
  apply add_left_cancel (a := c)
  apply angle_inj m (angle_offset m c _)
  rw [abs_lt] at *
  constructor <;> linarith [abs_le.mp (offset_bound m c (angle m (c+x)))]

def periodicGraph (c : ℝ) (f : ℝ → ℝ) (s : ContDiff ℝ ∞ f)
    {b d : ℝ} (hd : d < length m / 2) (t : ∀ x, d < |x| → f x = b) : SmoothGraph where
  val y := f (offset m c y)
  smooth y := by
    obtain ⟨x, hx, rfl⟩ := centered m c y
    let r : LocalDiffeoAt R smoothCircle (angle m) (c+x) := here_angle m _
    let g : Circle → ℝ := r.inv
    have gg : g (angle m (c+x)) = c+x := r.at_inv
    have gc : ContinuousAt g (angle m (c+x)) := r.localDiffeoAt_inv.smoothAt.continuous
    have v : SmoothAt smoothCircle R (fun z => f (g z - c)) (angle m (c+x)) :=
      (r.localDiffeoAt_inv.smoothAt.sub (smoothAt_const (B := R) c)).post f s R.atlas.dim
    apply v.congr
    have l : |g (angle m (c+x)) - c| < length m - d := by
      rw [gg, add_sub_cancel_left]
      linarith
    have ct : ContinuousAt (fun z => |g z - c|) (angle m (c+x)) :=
      (gc.sub continuousAt_const).abs
    filter_upwards [ct.eventually (gt_mem_nhds l), r.right] with z hz e
    change |g z - c| < length m - d at hz
    change angle m (g z) = z at e
    by_cases p : g z = c + offset m c z
    · rw [p, add_sub_cancel_left]
    have q : length m ≤ |g z - (c + offset m c z)| :=
      le_of_not_gt fun h => p (angle_inj m (e.trans (angle_offset m c z).symm) h)
    rw [← sub_sub] at q
    have k := abs_sub (g z - c) (offset m c z)
    rw [t _ (by linarith [offset_bound m c z]), t (offset m c z) (by linarith)]

variable {m}

lemma offset_here (i : Fin m) {r : ℝ} (h : |r| < 10) :
    offset m (axialPosition i) (angle m (axialPosition i + r)) = r :=
  offset_exact _ _ (by linarith [floor_length m])

lemma offset_away {i j : Fin m} (ij : i ≠ j) {r : ℝ} (h : |r| < 10) :
    90 < |offset m (axialPosition i) (angle m (axialPosition j + r))| := by
  by_contra! l
  let t := offset m (axialPosition i) (angle m (axialPosition j+r))
  have e : angle m (axialPosition i + t - r) = angle m (axialPosition j) := by
    have e : angle m (axialPosition i + t) = angle m (axialPosition j+r) := angle_offset ..
    obtain ⟨k, hk⟩ := (angle_eq m).mp e
    exact (angle_eq m).mpr ⟨k, by rw [hk]; ring⟩
  exact ij (near_Y i e (by
    rw [abs_lt] at *
    have : |t| ≤ 90 := l
    constructor <;> linarith [abs_le.mp this])).1

/-! Even cuff (also for drifts, lifts). -/
def cutoff (r s x : ℝ) := Real.smoothTransition ((s^2-x^2)/(s^2-r^2))

lemma cutoff_smooth (r s) : ContDiff ℝ ∞ (cutoff r s) :=
  Real.smoothTransition.contDiff.comp (by fun_prop)

lemma cutoff_mem (r s x) : cutoff r s x ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

lemma cutoff_zero {r s x} (hr : 0 ≤ r) (rs : r < s) (h : s ≤ |x|) :
    cutoff r s x = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
    (by nlinarith [sq_abs x]) (by nlinarith))

lemma cutoff_one {r s x} (rs : r < s) (h : |x| ≤ r) : cutoff r s x = 1 :=
  Real.smoothTransition.one_of_one_le ((le_div_iff₀ (by
    nlinarith [abs_nonneg x] : 0 < s^2-r^2)).mpr (by
      nlinarith [abs_nonneg x, sq_abs x]))

def stepCrossingProfile (i : Fin m) : SmoothGraph :=
  periodicGraph m (axialPosition i) (cutoff 10 40) (cutoff_smooth ..)
    (show 40 < length m/2 by linarith [floor_length m])
    (fun _ hx => cutoff_zero (by norm_num) (by norm_num) hx.le)

lemma step_here (i : Fin m) {r} (h : |r| < 10) :
    stepCrossingProfile i (angle m (axialPosition i+r)) = 1 :=
  cutoff_one (by norm_num) ((offset_here i h).symm ▸ h.le)

lemma step_away {i j : Fin m} (ij : i ≠ j) {r} (h : |r| < 10) :
    stepCrossingProfile i (angle m (axialPosition j+r)) = 0 :=
  cutoff_zero (by norm_num) (by norm_num) ((by norm_num : (40 : ℝ) ≤ 90).trans
    (offset_away ij h).le)

lemma bump_deriv_zero (x : ℝ) (h : 1/4 < |x|) : deriv bump x = 0 := by
  have e : Crossing.bump =ᶠ[𝓝 x] fun _ => 0 :=
    (continuous_abs.continuousAt.eventually (lt_mem_nhds h)).mono
      (fun _ hy => Crossing.bump_zero hy.le)
  exact e.deriv_eq.trans (deriv_const ..)

def crossingBump (i : Fin m) : SmoothGraph :=
  periodicGraph m (axialPosition i) bump Crossing.bump_smooth (d := 1/4)
    (by linarith [floor_length m])
    (fun _ h => Crossing.bump_zero h.le)

def crossingBumpD (i : Fin m) : SmoothGraph :=
  periodicGraph m (axialPosition i) (deriv bump) (contDiff_infty_iff_deriv.mp
      Crossing.bump_smooth).2
    (d := 1/4) (by linarith [floor_length m]) bump_deriv_zero

lemma crossingBump_away {i j : Fin m} (ij : i ≠ j) {r} (h : |r| < 10) :
    crossingBump i (angle m (axialPosition j+r)) = 0 :=
  Crossing.bump_zero ((by norm_num : (1 : ℝ)/4 ≤ 90).trans (offset_away ij h).le)

lemma crossingBumpD_away {i j : Fin m} (ij : i ≠ j) {r} (h : |r| < 10) :
    crossingBumpD i (angle m (axialPosition j+r)) = 0 :=
  bump_deriv_zero _ ((by norm_num : (1 : ℝ)/4 < 90).trans (offset_away ij h))

lemma crossingBump_here (i : Fin m) {r} (h : |r| < 10) :
    crossingBump i (angle m (axialPosition i+r)) = bump r :=
  congrArg bump (offset_here i h)

lemma crossingBumpD_here (i : Fin m) {r} (h : |r| < 10) :
    crossingBumpD i (angle m (axialPosition i+r)) = deriv bump r :=
  congrArg (deriv bump) (offset_here i h)

/-! Local profile law and linear steps. -/

structure CrossingProfile (p : CrossingBounds.Profile) (i : Fin m) (e : Offset) (x : ℝ) : Prop where
  graph (r : ℝ) : |r| < 10 → p.position (angle m (axialPosition i+r)) = x + alternatingSign i * e.val * bump r
  tilt (r : ℝ) : |r| < 10 → p.tilt (angle m (axialPosition i+r)) = -e.val * deriv bump r

def FlatNearFoot (a : HeightAdjustment) (i : Fin m) : Prop :=
  ∀ r : ℝ, |r| < 10 → a (angle m (axialPosition i+r)) = 0

structure LocalProfile (p : CrossingBounds.Profile) (a : HeightAdjustment) (i : Fin m)
    (e : Offset) :
    Prop where
  crossingProfile : ∃ x, angle m x = angle m (transversePosition i) ∧ CrossingProfile p i e x
  low : FlatNearFoot a i

section
omit [EvenSize m]

lemma flat_zero (i : Fin m) : FlatNearFoot 0 i := fun _ _ => rfl

variable {p q : CrossingBounds.Profile} {i : Fin m} {e f : Offset} {x : ℝ}

lemma CrossingProfile.center (h : CrossingProfile p i e x) :
    p.position (foot i).1 = x + alternatingSign i * e.val := by
  have l := h.graph 0 (by norm_num)
  rw [add_zero, Crossing.bump_one (by norm_num), mul_one] at l
  exact l

lemma CrossingProfile.incomingResolution_value (h : CrossingProfile p i (incomingResolution i) x) :
    p.position (foot i).1 = x + 1/4 := by
  rw [h.center, incomingResolution_val]
  linear_combination sq_n i / 4

lemma CrossingProfile.outgoingResolution_value (h : CrossingProfile p i (outgoingResolution i) x) :
    p.position (foot i).1 = x - 1/4 := by
  rw [h.center, outgoingResolution_val]
  linear_combination -(sq_n i) / 4

lemma Profile.seg_h (p q : CrossingBounds.Profile) (t y) :
    (p.segment q t).position y = (1-(t.val : ℝ))*p.position y+(t.val : ℝ)*q.position y := rfl

lemma Profile.seg_k (p q : CrossingBounds.Profile) (t y) :
    (p.segment q t).tilt y = (1-(t.val : ℝ))*p.tilt y+(t.val : ℝ)*q.tilt y := rfl

lemma CrossingProfile.interpolate (h : CrossingProfile p i e x) (l : CrossingProfile q i f x) (t) :
    CrossingProfile (p.segment q t) i (CrossingBounds.interpolate e f t) x := by
  constructor
  · intro r b; rw [Profile.seg_h, h.graph r b, l.graph r b]
    dsimp only [CrossingBounds.interpolate]; ring
  · intro r b; rw [Profile.seg_k, h.tilt r b, l.tilt r b]
    dsimp only [CrossingBounds.interpolate]; ring

lemma CrossingProfile.segment (h : CrossingProfile p i e x) (l : CrossingProfile q i e x) (t) :
    CrossingProfile (p.segment q t) i e x := by
  have s : CrossingBounds.interpolate e e t = e := Subtype.ext (by dsimp [CrossingBounds.interpolate]; ring)
  exact s ▸ h.interpolate l t

lemma CrossingProfile.carry (h : CrossingProfile p i e x) (j : Fin m) :
    CrossingProfile (p.carry j) i e (x - periodOffset j) where
  graph r b := by rw [Profile.carry_h,h.graph r b]; ring
  tilt r b := by rw [Profile.carry_k,h.tilt r b]

end

def HitsFoot (p : CrossingBounds.Profile) (i : Fin m) :=
  angle m (p.position (foot i).1) = (foot i).2

def singleSlotProfile (i : Fin m) (e : Offset) : CrossingBounds.Profile where
  position := SmoothGraph.const (transversePosition i) + (crossingBump i).scale (alternatingSign i * e.val)
  tilt := (crossingBumpD i).scale (-e.val)

lemma singleSlotProfile_h (i : Fin m) (e : Offset) (y) :
    (singleSlotProfile i e).position y = transversePosition i + alternatingSign i * e.val *
      crossingBump i y := rfl

lemma singleSlotProfile_k (i : Fin m) (e : Offset) (y) :
    (singleSlotProfile i e).tilt y = -e.val * crossingBumpD i y := rfl

lemma singleSlotProfile_crossingProfile (i : Fin m) (e : Offset) :
    CrossingProfile (singleSlotProfile i e) i e (transversePosition i) where
  graph _ b := by rw [singleSlotProfile_h,crossingBump_here _ b]
  tilt _ b := by rw [singleSlotProfile_k,crossingBumpD_here _ b]

lemma singleSlotProfile_interpolate (i : Fin m) (e f : Offset) (t) :
    (singleSlotProfile i e).segment (singleSlotProfile i f) t = singleSlotProfile i
      (interpolate e f t) := by
  apply Profile.ext <;> intro y
  · simp only [Profile.seg_h, singleSlotProfile_h, interpolate]; ring
  · simp only [Profile.seg_k, singleSlotProfile_k, interpolate]; ring

lemma singleSlotProfile_away {i k : Fin m} (ki : k ≠ i) (e) :
    (singleSlotProfile i e).position (foot k).1 = transversePosition i := by
  have := crossingBump_away ki.symm (r := 0) (by norm_num)
  rw [add_zero] at this
  change crossingBump i (foot k).1 = _ at this
  rw [singleSlotProfile_h, this, mul_zero, add_zero]

lemma singleSlotProfile_localProfile (i : Fin m) (e) : LocalProfile (singleSlotProfile i e) 0 i e :=
  ⟨⟨_, rfl, singleSlotProfile_crossingProfile i e⟩, flat_zero i⟩

lemma singleSlotProfile_hitsFoot {i k : Fin m} {e} (h : HitsFoot (singleSlotProfile i e) k) :
    k = i := by
  by_contra ki
  rw [HitsFoot, singleSlotProfile_away ki] at h
  exact ki (X_injective h.symm)

lemma singleSlotProfile_anchor (m : ℕ) [EvenSize m] (t) :
    let i := first m
    Regular m ((Profile.level 0).segment (singleSlotProfile i (incomingResolution i)) t) := by
  intro i k h
  rw [Profile.seg_h] at h
  have x : transversePosition i = -50 := by simp [i,first,transversePosition,axialPosition]
  rw [show (Profile.level 0).position (foot k).1 = 0 from rfl, mul_zero, zero_add] at h
  change _ = angle m (transversePosition k) at h
  have tl : 0 ≤ (t.val : ℝ) := t.prop.1
  have tr : (t.val : ℝ) ≤ 1 := t.prop.2
  by_cases ki : k = i
  · subst k
    rw [(singleSlotProfile_crossingProfile ..).incomingResolution_value] at h
    have := (near_X i h (abs_lt.mpr (by rw [x]; constructor <;> linarith))).2
    rw [x] at this; linarith
  rw [singleSlotProfile_away ki] at h
  exact ki (near_X i h (abs_lt.mpr (by rw [x]; constructor <;> linarith))).1.symm

def base (i : Fin m) : SmoothGraph :=
  SmoothGraph.const (transversePosition i) - (stepCrossingProfile (successor i)).scale 100

lemma base_val (i : Fin m) (y) :
    base i y = transversePosition i - 100 * stepCrossingProfile (successor i) y := rfl

lemma base_left (i : Fin m) {r} (h : |r| < 10) :
    base i (angle m (axialPosition i+r)) = transversePosition i := by
  rw [base_val, step_away (successorIndex_ne i) h, mul_zero, sub_zero]

lemma base_right (i : Fin m) {r} (h : |r| < 10) :
    base i (angle m (axialPosition (successor i)+r)) = transversePosition i - 100 := by
  rw [base_val, step_here _ h, mul_one]

def twoSlotProfile (i : Fin m) (e f : Offset) : CrossingBounds.Profile where
  position := base i + (crossingBump i).scale (alternatingSign i * e.val) +
    (crossingBump (successor i)).scale (alternatingSign (successor i) * f.val)
  tilt := (crossingBumpD i).scale (-e.val) + (crossingBumpD (successor i)).scale (-f.val)

lemma twoSlotProfile_h (i : Fin m) (e f) (y) :
    (twoSlotProfile i e f).position y = base i y + alternatingSign i * e.val * crossingBump i y +
      alternatingSign (successor i) * f.val * crossingBump (successor i) y := rfl

lemma twoSlotProfile_k (i : Fin m) (e f) (y) :
    (twoSlotProfile i e f).tilt y = -e.val * crossingBumpD i y + -f.val *
      crossingBumpD (successor i) y := rfl

lemma twoSlotProfile_left (i : Fin m) (e f) :
    CrossingProfile (twoSlotProfile i e f) i e (transversePosition i) where
  graph _ b := by
    rw [twoSlotProfile_h, base_left _ b, crossingBump_here _ b, crossingBump_away
        (successorIndex_ne i) b, mul_zero, add_zero]
  tilt _ b := by
    rw [twoSlotProfile_k, crossingBumpD_here _ b, crossingBumpD_away (successorIndex_ne i) b,
        mul_zero, add_zero]

lemma twoSlotProfile_right (i : Fin m) (e f) :
    CrossingProfile (twoSlotProfile i e f) (successor i) f (transversePosition i - 100) where
  graph _ b := by
    rw [twoSlotProfile_h, base_right _ b, crossingBump_away (successorIndex_ne i).symm b, mul_zero,
        add_zero, crossingBump_here _ b]
  tilt _ b := by
    rw [twoSlotProfile_k, crossingBumpD_away (successorIndex_ne i).symm b, mul_zero, zero_add,
        crossingBumpD_here _ b]

lemma twoSlotProfile_away {i k : Fin m} (ki : k ≠ i) (kj : k ≠ successor i) (e f) :
    (twoSlotProfile i e f).position (foot k).1 = transversePosition i := by
  have b : |(0:ℝ)| < 10 := by norm_num
  rw [twoSlotProfile_h,base_val,show (foot k).1 = angle m (axialPosition k+0) by rw [add_zero]; rfl,
    step_away kj.symm b, crossingBump_away ki.symm b, crossingBump_away kj.symm b]
  ring

lemma twoSlotProfile_hitsFoot {i k : Fin m} {e f} (h : HitsFoot (twoSlotProfile i e f) k) :
    k = i ∨ k = successor i := by
  by_contra! ne
  rw [HitsFoot, twoSlotProfile_away ne.1 ne.2] at h
  exact ne.1 (X_injective h.symm)

lemma twoSlotProfile_interpolate (i : Fin m) (e f e' f' t) :
    (twoSlotProfile i e f).segment (twoSlotProfile i e' f') t =
      twoSlotProfile i (interpolate e e' t) (interpolate f f' t) := by
  apply Profile.ext <;> intro y
  · simp only [Profile.seg_h, twoSlotProfile_h, interpolate]; ring
  · simp only [Profile.seg_k, twoSlotProfile_k, interpolate]; ring

lemma angle_right (i : Fin m) :
    angle m (transversePosition i - 100) = angle m (transversePosition (successor i)) := by
  rw [successorIndex_X, angle_periodOffset_add]

lemma twoSlotProfile_localProfile (i : Fin m) (pair : Bool → Offset) (a : HeightAdjustment)
    (b : Bool)
    (h : FlatNearFoot a (leg i b)) :
    LocalProfile (twoSlotProfile i (pair false) (pair true)) a (leg i b) (pair b) := by
  refine ⟨?_, h⟩
  cases b
  · exact ⟨_, rfl, twoSlotProfile_left ..⟩
  · exact ⟨_, angle_right i, twoSlotProfile_right ..⟩

lemma twoSlotProfile_hit (i : Fin m) :
    twoSlotProfile i Crossing.collision Crossing.collision = ⟨base i, 0⟩ := by
  apply Profile.ext <;> intro y
  · simp [twoSlotProfile_h, Crossing.collision]
  · change _ = 0
    simp [twoSlotProfile_k, Crossing.collision]

abbrev start (i : Fin m) := singleSlotProfile i (incomingResolution i)

abbrev finish (i : Fin m) := singleSlotProfile i (outgoingResolution i)

abbrev center (i : Fin m) :=
  twoSlotProfile i (outgoingResolution i) (incomingResolution (successor i))

abbrev nextProfile (i : Fin m) := (start (successor i)).carry i

lemma nextProfile_crossingProfile (i : Fin m) :
    CrossingProfile (nextProfile i) (successor i) (incomingResolution (successor i))
      (transversePosition i - 100) := by
  have h :=
    (singleSlotProfile_crossingProfile (successor i) (incomingResolution (successor i))).carry i
  rw [successorIndex_X, add_sub_cancel_right] at h
  exact h

lemma nextProfile_away {i k : Fin m} (kj : k ≠ successor i) :
    (nextProfile i).position (foot k).1 = transversePosition i - 100 := by
  rw [nextProfile, start, Profile.carry_h, singleSlotProfile_away kj, successorIndex_X,
      add_sub_cancel_right]

lemma step_left_localProfile (i : Fin m) (t) :
    LocalProfile ((finish i).segment (center i) t) 0 i (outgoingResolution i) :=
  ⟨⟨_, rfl, (singleSlotProfile_crossingProfile ..).segment (twoSlotProfile_left ..) t⟩, flat_zero i⟩

lemma step_right_localProfile (i : Fin m) (t) :
    LocalProfile ((center i).segment (nextProfile i) t) 0 (successor i)
      (incomingResolution (successor i)) :=
  ⟨⟨_, angle_right i, (twoSlotProfile_right ..).segment (nextProfile_crossingProfile i) t⟩,
      flat_zero _⟩

private structure FootBounds (i : Fin m) (p : CrossingBounds.Profile) : Prop where
  left : p.position (foot i).1 ∈ Icc (transversePosition i - 100) (transversePosition i - 1/4)
  right : p.position (foot (successor i)).1 ∈ Icc (transversePosition i - 100 + 1/4) (transversePosition i)
  others (k : Fin m) : k ≠ i → k ≠ successor i →
    p.position (foot k).1 ∈ Icc (transversePosition i - 100) (transversePosition i)

omit [EvenSize m] in
private lemma FootBounds.segment {i : Fin m} {p q : CrossingBounds.Profile}
    (h : FootBounds i p) (l : FootBounds i q) (t : Topology.Prism.interval) :
    FootBounds i (p.segment q t) :=
  have c {y a b} (u : p.position y ∈ Icc a b) (v : q.position y ∈ Icc a b) :
      (p.segment q t).position y ∈ Icc a b :=
    convex_Icc _ _ u v (sub_nonneg.mpr t.prop.2) t.prop.1 (sub_add_cancel ..)
  ⟨c h.left l.left, c h.right l.right,
   fun k ki kj => c (h.others k ki kj) (l.others k ki kj)⟩

private lemma FootBounds.regular {i : Fin m} {p : CrossingBounds.Profile} (h : FootBounds i p) :
    Regular m p := by
  intro k e
  rcases eq_or_ne k i with rfl|ki
  · obtain ⟨l, u⟩ := h.left
    have v := angle_inj_small m (y := transversePosition k) e
      (abs_lt.mpr (by constructor <;> linarith))
    linarith
  rcases eq_or_ne k (successor i) with rfl|kj
  · obtain ⟨l, u⟩ := h.right
    have v := angle_inj_small m (e.trans (angle_right i).symm)
      (abs_lt.mpr (by constructor <;> linarith))
    linarith
  obtain ⟨l, u⟩ := h.others k ki kj
  rcases l.eq_or_lt with l|l
  · rw [← l] at e
    exact kj (X_injective (e.symm.trans (angle_right i)))
  exact ki (near_X i (j := k) e (abs_lt.mpr (by constructor <;> linarith))).1.symm

private lemma footBounds_finish (i : Fin m) : FootBounds i (finish i) where
  left := by rw [finish,(singleSlotProfile_crossingProfile ..).outgoingResolution_value]; constructor <;> linarith
  right := by rw [finish,singleSlotProfile_away (successorIndex_ne i)]; constructor <;> linarith
  others _ ki _ := by rw [finish,singleSlotProfile_away ki]; constructor <;> linarith

private lemma footBounds_center (i : Fin m) : FootBounds i (center i) where
  left := by rw [center,(twoSlotProfile_left ..).outgoingResolution_value]; constructor <;> linarith
  right := by rw [center,(twoSlotProfile_right ..).incomingResolution_value]; constructor <;> linarith
  others _ ki kj := by rw [center,twoSlotProfile_away ki kj]; constructor <;> linarith

private lemma footBounds_nextProfile (i : Fin m) : FootBounds i (nextProfile i) where
  left := by rw [nextProfile_away (successorIndex_ne i).symm]; constructor <;> linarith
  right := by rw [(nextProfile_crossingProfile i).incomingResolution_value]; constructor <;> linarith
  others _ _ kj := by rw [nextProfile_away kj]; constructor <;> linarith

lemma step_left_regular (i : Fin m) (t) :
    Regular m ((finish i).segment (center i) t) :=
  ((footBounds_finish i).segment (footBounds_center i) t).regular

lemma step_right_regular (i : Fin m) (t) :
    Regular m ((center i).segment (nextProfile i) t) :=
  ((footBounds_center i).segment (footBounds_nextProfile i) t).regular

lemma SmoothGraph.differential_angle (a : SmoothGraph) {c r : ℝ} {f : ℝ → ℝ}
    (eq : (fun u => a (angle m (c+u))) =ᶠ[𝓝 r] f)
    {v w : ℝ} (h : TangentMap R R f r v w) :
    a.differential (angle m (c+r)) ((scaledTangent m (angle m (c+r))).symm v) = w :=
  have l : TangentMap R R (fun u : ℝ => c+u) r v v :=
    ((TangentMap.rc c).add (TangentMap.self (A := R) r v)).eq (zero_add v)
  ((l.outgoingResolution (tangentMap_angle m _ _)).outgoingResolution (a.tangentMap _ _)).uniq
    (h.germ eq.symm)

lemma SmoothGraph.differential_flat (a : SmoothGraph) {c r k : ℝ}
    (eq : (fun u => a (angle m (c+u))) =ᶠ[𝓝 r] fun _ => k) (v : ModelSpace smoothCircle) :
    a.differential (angle m (c+r)) v = 0 := by
  obtain ⟨v, rfl⟩ := (scaledTangent m (angle m (c+r))).symm.surjective v
  exact a.differential_angle eq (TangentMap.rc _)

lemma bump_smooth (x) : SmoothAt R R bump x :=
  (smoothAt_self_iff ..).mpr (.of_forall fun _ => Crossing.bump_smooth.contDiffAt)

variable {p : CrossingBounds.Profile} {i : Fin m} {e : Offset} {a : HeightAdjustment}

lemma FlatNearFoot.differential (h : FlatNearFoot a i) {r} (hr : |r| < 10) (v : ModelSpace smoothCircle) :
    a.differential (angle m (axialPosition i+r)) v = 0 :=
  SmoothGraph.differential_flat a.toSmoothGraph ((continuous_abs.continuousAt.eventually
        (gt_mem_nhds hr)).mono h) v

lemma LocalProfile.differential (h : LocalProfile p a i e) {r} (hr : |r| < 10) (v : ModelSpace smoothCircle) :
    p.position.differential (angle m (axialPosition i+r)) v =
      alternatingSign i * e.val * (scaledTangent m (angle m (axialPosition i+r)) v *
          deriv bump r) := by
  obtain ⟨x, _, g⟩ := h.crossingProfile
  obtain ⟨v, rfl⟩ := (scaledTangent m (angle m (axialPosition i+r))).symm.surjective v
  rw [ContinuousLinearEquiv.apply_symm_apply]
  exact p.position.differential_angle
    ((continuous_abs.continuousAt.eventually (gt_mem_nhds hr)).mono g.graph)
    (((TangentMap.rc x).add (((TangentMap.self (A := R) r v).comp_real (CrossingBounds.bump_smooth _)).scale _)).eq (zero_add _))

lemma LocalProfile.angle_graph (h : LocalProfile p a i e) {r} (hr : |r| < 10) :
    angle m (p.position (angle m (axialPosition i+r))) = angle m (transversePosition i +
        alternatingSign i * e.val * bump r) := by
  obtain ⟨x, b, g⟩ := h.crossingProfile
  rw [g.graph _ hr]
  obtain ⟨k, rfl⟩ := (angle_eq m).mp b
  exact (angle_eq m).mpr ⟨k, by ring⟩

omit [EvenSize m] in
lemma LocalProfile.tilt (h : LocalProfile p a i e) {r} (hr : |r| < 10) :
    p.tilt (angle m (axialPosition i+r)) = -e.val * deriv bump r := by
  obtain ⟨_, _, g⟩ := h.crossingProfile
  exact g.tilt r hr

end CrossingBounds

end

end OAI.Geometry.ExoticSphere
