module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Heng
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge.Lantern.Swell
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge.Lantern.Calibration
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge.Cistern
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge.Aeon.Annum
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.KRing

/-!
# Reading the calibration signal and lighting the lantern

Cf. ADS rgeo on torque. We want to apply the calibration criterion
`CalTheory`. It requires:

* two launch axes, with twist and other properties;
* the round screen description;
* the quantitative readings (initially and at affine parameter 0.3)
  of the screen coordinates of two columns.

Our readings concern genuine launch-label variations—the columns
we already understand well in physical coordinates. (Calibration
also involves a third column.) We read screen coordinates via the
corotating spherical projection.

Also get the symbol estimate, using a time column. This gets us to
`Armada.light`, the final general criterion for `ReadyHalf`.
Second part: assembly through `PaidLantern`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge.Lantern

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped ZoomCalc.FPrice KArith
section
open scoped ZoomCalc.KRing

open DSL Ultra ZoomCalc
open Silo Stave Stage
open scoped Matrix ZoomCalc.Fast.Table ZoomCalc.Fast
open Geod

open Matrix Set Lake
open ZoomCalc.Cart (size)

namespace Keel

variable [Zoom] [Request] [Design] [Block] [Grain] [Lake]

section
variable (k : Keel K) (q : K4) (f : K → Ledger K) (v : K)

/-- At a point of this family's slab (include armada and tuning). -/
structure Berth (w : ℝ) : Prop extends k.Post q f v where
  fleetReady : k.Armada f w
  beat : High 0 (k.gain - 1)

/-- Launch axes. `aback` is in the longitude direction; `inward` will be
radial with a slight correction by `aback` so as to lie also in the
tile. -/
def aback := vec3 (- (k.deck + k.gap (k.label q).1)) 1 0

def sheer := vec3 (- k.yaw (f v) q) 0 1

def flap (u : Launch K) := difZ (k.angle (f v)) (k.label q).1 u

def skew := k.flap q f v (k.sheer q f v) / (beta - k.flap q f v (k.aback q))

def inward := k.sheer q f v + k.skew q f v • k.aback q

def lever : Shaft where
  d := k.guide (f v)
  f := k.fringe (f v)
  ℓ := (k.label q).1
  u := k.inward q f v
  v := k.aback q

/-- Round screen. -/
def glass := Round.screen k.spin (k.lever q f v) (k.z (f v) q) (k.lam (f v) q)

end

variable [GenericTheory] [ArcTheory] [ElemTheory] [AxK.Theory] [Geod.Theory]

-- fixed analytic and geodesic theories in this section

set_option linter.unusedSectionVars false

/-! ## Axes -/

namespace Berth
variable {k : Keel K} {q : K4} {f : K → Ledger K} {v : K} {w : ℝ} (h : k.Berth q f v w)
include h

lemma windage : |k.gain - 1| ≤ canopy⁻¹ ^ 40 := by
  zprice +sign [h.beat, canopy_exact, show 0 < canopy by dip]

lemma guided : (k.guide (f v)).Ready w (k.oar (f v) q) (k.label q) := h.fleetReady.ready h.toWet

lemma fringe :
    (k.fringe (f v)).Ready w (k.guide (f v)) (k.label q).1 := h.fleetReady.fringe_ready h.clear v

lemma wind_hol : HolAt (k.angle (f v)) (k.label q).1 := h.fleetReady.angleHol v _

lemma flap {u : Launch K} (hu : size u ≤ 10) : |k.flap q f v u| ≤ drop^1000 := by
  let d := k.decode (u, 0)
  have e : k.label d = (u, 0) := enc_dec h.pos.ne' _ _
  have a := (k.label_has (HasDifZ.id (x := q) (v := d))).fst
  rw [e] at a
  have b : HasDifZ (k.yaw (f v)) q d _ := a.comp h.wind_hol
  rw [← Cart.size_k]; apply derivative_est b
  have sd : size d ≤ 100 / drop^1000 := by
    apply four; dsimp [d, decode, dec, fourLe]
    rw [show Hall.Scalar.sqrt 27 = K.sqrt 27 from rfl, show Hall.Scalar.sqrt 3 = K.sqrt 3 from rfl]
    dip via [σ] [h.spin, k.σ_abs, hu]
  refine Filter.Eventually.of_forall fun t => ?_
  rw [Cart.size_k]
  apply (h.steady _ _).trans
  rw [add_sub_cancel_left, Cart.size_smul, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (by dip [id sd]) (abs_nonneg t)

lemma aback : size (k.aback q) ≤ 2 := by
  apply three; dsimp [threeLe, Keel.aback]; dip [h.deck, h.gap_mem]

lemma sheer : size (k.sheer q f v) ≤ 2 := by
  apply three; dsimp [threeLe, Keel.sheer]; dip [h.yaw q]

lemma flap_aback : |k.flap q f v (k.aback q)| ≤ drop^1000 :=
  h.flap (by dip [h.aback])

lemma skew : |k.skew q f v| ≤ drop^999 := by
  have a := h.flap (u := k.sheer q f v) (by dip [h.sheer])
  dip via [Keel.skew] [a, h.flap_aback, beta_mem]

lemma inward :
    size (k.inward q f v) ≤ 3 ∧ k.inward q f v 1 = k.skew q f v ∧ k.inward q f v 2 = 1 := by
  rw [Keel.inward]; constructor
  · dip [h.sheer, h.aback, h.skew]
  · simp [Keel.sheer, Keel.aback]

lemma flap_inward : k.flap q f v (k.inward q f v) = k.skew q f v * beta := by
  rw [Keel.inward, Keel.flap, h.wind_hol.difZ_dir_add, h.wind_hol.difZ_dir_smul]
  rw [← Keel.flap, ← Keel.flap, smul_eq_mul, ← eq_sub_iff_add_eq, ← mul_sub, Keel.skew]
  exact (div_mul_cancel₀ _ (by dip [h.flap_aback, beta_mem])).symm

def plane (k : Keel K) (q : K4) (f : K → Ledger K) (v : K) (u : Launch K) :=
  u 0 + (k.deck + k.gap (k.label q).1) * u 1 + k.yaw (f v) q * u 2

lemma plane_inward : plane k q f v (k.inward q f v) = 0 := by
  dsimp [plane, Keel.inward, Keel.sheer, Keel.aback]; kring +merge

lemma plane_aback : plane k q f v (k.aback q) = 0 := by
  simp [plane, Keel.aback]

lemma along (u) (a : plane k q f v u = 0) :
    (k.guide (f v)).j (k.label q).1 ⬝ᵥ u = 0 := by
  rw [guide, smul_dotProduct]
  have b : vec3 1 (k.deck + k.gap (k.label q).1) (k.yaw (f v) q) ⬝ᵥ u = 0 := by
    rw [dotProduct, Fin.sum_univ_three]; dsimp; rw [one_mul]; exact a
  rw [← yaw, b, smul_zero]

lemma tile (u) :
    difZ (k.fringe (f v)).tile (k.label q).1 u =
    k.gain * (plane k q f v u + k.gap (k.label q).1 * (k.flap q f v u / beta - u 1)) := by
  rw [(k.tile_has h.clear (h.wind_hol.hasDifZ u)).difZ, ← yaw, ← Keel.flap, plane]
  karith

lemma tv_eq :
    (k.lever q f v).tv =
    k.gain * (k.gap (k.label q).1 * (k.flap q f v (k.aback q) / beta - 1)) := by
  erw [Shaft.tv, h.tile, h.plane_aback, zero_add]
  rfl

lemma tv :
    |(k.lever q f v).tv| ∈ Icc (canopy⁻¹ ^ 30 / 10) (10*canopy⁻¹^30) := by
  rw [h.tv_eq]
  dip [h.windage, h.gap_mem, h.flap_aback, beta_mem]

lemma zeroAxis :
    (k.guide (f v)).j (k.label q).1 0 = k.ratio q := mul_one _

lemma hub : (k.lever q f v).Ready w (k.oar (f v) q) (q 3) where
  guide := h.guided
  fringe := h.fringe
  axes := by
    refine ⟨?_, h.along _ h.plane_inward, h.along _ h.plane_aback, ?_, ?_, abs_pos.mp (by dip [h.tv])⟩
    · exact (h.zeroAxis.trans_ne (k.ratio_pos q).ne')
    · change difZ (k.fringe (f v)).tile (k.label q).1 (k.inward q f v) = _
      rw [h.tile, h.plane_inward, h.flap_inward, h.inward.2.1, mul_div_cancel_right₀ _ beta_pos.ne',
        sub_self, mul_zero, add_zero, mul_zero]
    · exact fun e => one_ne_zero (h.inward.2.2.symm.trans (congrFun e 2))

lemma lo : (k.lever q f v).lo = !![k.skew q f v, 1;1, 0] := by
  simp only [Shaft.lo, lever, Shaft.leafV, Keel.fringe, Pi.zero_apply, smul_zero, sub_zero, tails,
    h.inward.2.1, h.inward.2.2]
  rfl

lemma tilt (u) : difZ (k.lever q f v).f.tilt (k.lever q f v).ℓ u =
    -(k.ratio q * (beta*u 2)) / k.gap (k.label q).1 / k.gain :=
  (ddiv _ (k.tilt_has h.clear u)).difZ

lemma kappa : (k.lever q f v).kappa = 0 := by
  rw [Shaft.kappa, h.tilt,
    show (k.lever q f v).v 2 = 0 from rfl,
    show (k.lever q f v).f.focus = 0 from rfl]
  simp

lemma twist :
    (k.lever q f v).twist ∈ Icc 0.0001 0.0002 := by
  have g := h.fleetReady.exact.low.ne_zero
  rw [h.hub.initial.twist, h.tilt, show (k.lever q f v).u 2 = 1 from h.inward.2.2,
    h.tv_eq, mul_one, ← mul_assoc, div_mul_cancel₀ _ g,
    ← mul_assoc, div_mul_cancel₀ _ (k.gap_pos _).ne', show (beta:K)=K.sqrt 3 / 100000 from rfl]
  dip [h.ratio, h.flap_aback]

lemma clockback :
    (k.glass q f v).time (k.time (f v) q) = q 3 :=
  mul_div_cancel_left₀ _ h.lam_ne

lemma angle : Round.Angle k.spin (f v).nom (k.glass q f v)
    (k.z (f v) q) (k.time (f v) q) (drop^994) :=
  (h.service.angle (a := k.lever q f v) h.planted h.t rfl h.lam_ne h.seed
    (by exact h.clockback.symm ▸ h.hub)).1

lemma station : Cal.Station (k.glass q f v) (drop^994) (k.time (f v) q) where
  ready := by rw [h.clockback]; exact ⟨_, _, h.hub⟩
  placed := h.angle.carries.1 _ right_mem_uIcc
  metric := h.angle.metric
  rate := h.angle.rate
  cross := h.angle.cross
  col_u := h.angle.u
  col_n := h.angle.n
  col_v := h.angle.v

lemma det : Price 0 ((k.lever q f v).g (q 3)).det := by
  change Price 0 ((f v).nom ((k.guide (f v)).Z (k.label q))).det
  rw [h.Z]
  have a := (h.service.slate (k.hop (f v) q).1 (show |_ - _| ≤ 0.01 by dip [h.frame.band])).det
  zprice +sign [a]

end Berth

/-! ## Column readings -/

section
variable (k : Keel K) (q : K4) (f : K → Ledger K) (v : K)

/-- Plate-coordinate response vector to moving along a launch axis;
and measured pair in the screen. -/
def haul (u : Launch K) := k.reply q f v 0 (u, 0)
def measure (u : Launch K) :=
  Round.coords k.spin (f v).nom (k.hop (f v) q) (k.push (f v) q (k.haul q f v u))

end

namespace Berth
variable {k : Keel K} {q : K4} {f : K → Ledger K} {v : K} {w : ℝ} (h : k.Berth q f v w)
include h

lemma col (u) :
    (difZ (k.guide (f v)).ride (k.label q) (u, 0)).1 =
    k.push (f v) q (k.haul q f v u) :=
  ((holRide h.guided).hasDifZ (u, 0)).fst.difZ.symm.trans (h.reply _)

lemma readings :
    (k.glass q f v).xu (k.time (f v) q) = k.measure q f v (k.inward q f v) ∧
    (k.glass q f v).xn (k.time (f v) q) = k.measure q f v (k.aback q) := by
  obtain ⟨_, g⟩ := h.angle.columns
  obtain ⟨a, b, _⟩ := g mem_disc_self
  rw [h.clockback] at a b
  simp only [measure, ← h.col]; exact ⟨a, b⟩

lemma radial_eq (u) :
    k.measure q f v u 0 =
    (k.spin * k.haul q f v u 2 -
     (k.haul q f v u 0 / K.sqrt 27 / k.speed (f v) q) * (k.spin * k.VEnd (f v) q)) /
    K.sqrt 3 := by
  rw [measure, Round.coords]
  simp only [Matrix.cons_val_zero, dotProduct_sub, dotProduct_smul, h.push_dr,
    Round.T, h.push_time, VEnd, Round.V, mul_div_cancel₀ _ h.pos.ne']
  rfl

lemma time_bound {u : Launch K} (b : size u ≤ 10) :
    |k.haul q f v u 0| ≤ canopy^37 := by
  have a : size ((u, 0):Coord K) ≤ 10 := by dip [b]
  have g := h.reply_size (w := 0) (by dip) a
  change |Bridge.bodily k.spin (k.reply q f v 0 (u, 0)) 0| ≤ _
  dip [g]

lemma deep₂ :
    |k.deep q f v 2 - Round.cosh (q 3)| ≤ 4*drop := by
  have a : |k.deep q f v 2 - k.deepVec (f v) q 2| ≤ 3*drop := by dip [h.deep_near]
  rw [deepVec, Pi.single_eq_same] at a
  change |_ - coshK _| ≤ _
  dip [id a, (hyper_diff h.lag_short (by dip [h.step] : |q 3| < 3)).1, h.lag]

lemma radial {u : Launch K} (b : size u ≤ 10) :
    |k.measure q f v u 0 - u 2 * Round.cosh (q 3)| ≤ canopy⁻¹ := by
  have e : k.spin * k.haul q f v u 2 =
      k.spin * k.ripple q f v 0 u 2 + (u 2 * k.deep q f v 2) * K.sqrt 3 := by
    dsimp [haul, Keel.reply]
    kring +merge [h.pos.ne']
  rw [h.radial_eq, e, sub_div, add_div, mul_div_cancel_right₀ _ s3.ne',
    sub_right_comm, _root_.add_sub_assoc, ← mul_sub]
  dip [b, h.deep₂, h.time_bound b, h.spin, h.speed, h.VEnd, h.slope, k.σ_abs,
    h.ripple (w := 0) (by dip) b, h.surface b]

lemma inward_rad :
    |k.measure q f v (k.inward q f v) 0 - Round.cosh (q 3)| ≤ canopy⁻¹ := by
  simpa only [h.inward.2.2, one_mul] using h.radial (u := k.inward q f v) (by dip [h.inward])

lemma launch_col (z : q 3 = 0) (u) :
    k.push (f v) q (k.haul q f v u) = k.bow q *ᵥ pack u 0 := by
  let ℓ := (k.label q).1
  have a := (holRide h.guided)
  rw [← h.col]
  rw [show k.label q = (ℓ, 0) from Prod.ext rfl z] at a ⊢
  have b := (((HasDifZ.id (x := ℓ) (v := u)).pair (.const (0:K))).comp a).fst
  have e : (fun l => ((k.guide (f v)).ride (l, 0)).1) = (k.guide (f v)).q := by
    funext l
    simp only [Guide.ride, Guide.run, sail_zero, Guide.start]
  rw [e] at b
  rw [Keel.bow, ← k.oval_label, ← mulVec_mulVec]
  exact b.uniq (k.launch_has _ _ _)

lemma inward_angle (z : q 3 = 0) :
    |k.measure q f v (k.inward q f v) 1| ≤ canopy⁻¹ := by
  rw [measure, h.launch_col z, hop, time, z, mul_zero, sail_zero]
  change |Round.side _ _ _ ⬝ᵥ Round.dn _ _ _| ≤ _
  rw [h.side, h.dn, arrow, Sky.arrow_dot]
  change |_ * (_ * (_ * k.inward q f v 1 + _ * (_ * k.inward q f v 0))) + _ * (_ * 0)| ≤ _
  rw [mul_zero, mul_zero, add_zero, h.inward.2.1]
  dip [h.skew, h.spin, k.σ_abs, h.inward, h.cos0, h.front_coeff, h.north0]

end Berth

/-! ## Longitude column -/

lemma orbit_speed (x y : KV 3) (t : K)
    (xx : x ⬝ᵥ x = 1) (yy : y ⬝ᵥ y = 1) (xy : x ⬝ᵥ y = 0) :
    let v := (-K.sin t) • x + K.cos t • y
    v ⬝ᵥ v = 1 := by
  simp [dotProduct_smul, add_dotProduct, smul_dotProduct, xx, xy, (dotProduct_comm ..).trans xy,
    yy, ← sq, K.sin_sq_add_cos_sq]

lemma cross_axial (x y : KV 3) (xx : x ⬝ᵥ x = 1) (xy : x ⬝ᵥ y = 0) :
    Sky.cross x y ⬝ᵥ Round.axial x = -y 2 := by
  simp only [dotProduct, Fin.sum_univ_three] at xx xy ⊢
  dsimp [Sky.cross, Round.axial]
  kring +merge [xx, xy]

section
variable (k : Keel K) (l : Ledger K) (q : K4)
def amp := -(k.σ * k.maxZ)
def paceEnd := K.sqrt (k.WEnd l q ⬝ᵥ k.WEnd l q)
def frontEnd := (k.paceEnd l q)⁻¹ • k.WEnd l q
def sideEnd := Sky.cross (k.skyEnd l q) (k.frontEnd l q)
def axialEnd := Round.axial (k.skyEnd l q)
def normalEnd := Sky.north (Sky.mer k.spin (k.plot l q)) (k.plot l q 3)

namespace Wet
variable {k l q} (h : k.Wet l q)
include h

lemma paceEnd : |k.paceEnd l q - 1| ≤ drop^990 := by
  have s := h.start_frame.nn
  have o := h.start_frame.nf
  rw [h.n] at s o
  have a := orbit_speed _ _ (k.σ*q 3) s h.start_frame.ff o
  apply (show ∀ x : K, |x-1| ≤ drop^991 → |K.sqrt x-1| ≤ drop^990 from fun x b => by
    rw [← K.sqrt_one]; dip [b])
  rw [← a, ← sub_add_sub_cancel _ (k.tangent q ⬝ᵥ k.tangent q)]
  dip via [tangent] [h.front_close, h.front0 q, k.spot_bound q, h.W_close]

lemma faceEnd : |k.frontEnd l q 2 - k.maxZ * K.cos (k.spell q)| ≤ drop^989 := by
  rw [frontEnd, Pi.smul_apply, smul_eq_mul, ← h.tangent_vertical,
    ← one_mul (k.tangent q 2), ← inv_one (G := K)]
  dip [h.paceEnd, h.W_close, h.goals]

lemma sideEnd : size (k.sideEnd l q) ≤ 100 := by
  have a : size (k.frontEnd l q) ≤ 4 := by dip via [frontEnd] [h.paceEnd, h.W_close, h.goals]
  apply three; dsimp [threeLe, Keel.sideEnd, Sky.cross]; dip [id a, h.sky_close, h.goals]

lemma cross : k.sideEnd l q ⬝ᵥ k.axialEnd l q = - k.frontEnd l q 2 :=
  cross_axial _ _ h.frame.nn h.frame.nf

lemma normalEnd : size (k.normalEnd l q) ≤ 1 := (Sky.axes ..).2.2

lemma sweeping (v : K4) :
    k.sideEnd l q ⬝ᵥ Round.dn k.spin (k.hop l q).1 (k.push l q v) =
    -(Sky.mer k.spin v * k.frontEnd l q 2) + v 3 * (k.sideEnd l q ⬝ᵥ k.normalEnd l q) := by
  rw [← mul_neg, ← h.cross, h.push_dn, axialEnd, h.end_n, Sky.arrow, Sky.axle, h.lat_cos,
    ← Keel.cosine, dotProduct_add, dotProduct_smul, dotProduct_smul, dotProduct_smul]
  simp only [smul_eq_mul]
  rw [mul_comm (k.cosine l q), mul_assoc]
  rfl

end Wet
end

namespace Berth
variable {k : Keel K} {q : K4} {f : K → Ledger K} {v : K} {w : ℝ} (h : k.Berth q f v w)
include h

lemma back_sweep :
    |Sky.mer k.spin (k.haul q f v (k.aback q)) - k.σ| ≤ drop^990 ∧
    |k.haul q f v (k.aback q) 3| ≤ drop^990 := by
  have u : size (k.aback q) ≤ 10 := by dip [h.aback]
  simp only [haul, Keel.reply, show k.aback q 2 = 0 from rfl, mul_zero, zero_div, zero_smul, add_zero]
  have e : k.surface (k.aback q) 1 = k.σ := mul_one _
  rw [← e, Sky.mer, Round.T, add_sub_right_comm]
  have r (i) : |k.ripple q f v 0 (k.aback q) i - k.surface (k.aback q) i| ≤ 100 * tide 640 := by
    dip [h.ripple (w := 0) (by dip) u]
  dip [r 1, r 0, r 3, h.surface u, h.spin,
    show k.surface (k.aback q) 3 = 0 from rfl]

lemma aback_angle :
    |k.measure q f v (k.aback q) 1 - k.amp * K.cos (k.spell q)| ≤ canopy⁻¹ := by
  change |k.sideEnd _ _ ⬝ᵥ Round.dn _ _ (k.push _ _ _) - _| ≤ _
  rw [h.sweeping, amp, neg_mul, mul_assoc, add_sub_right_comm]
  dip [h.sideEnd, h.normalEnd, h.faceEnd, h.maxZ, h.back_sweep, k.σ_abs]

end Berth

omit [Request] [Design] [Block] [Grain] [Lake] [ArcTheory] [ElemTheory] [AxK.Theory] [Geod.Theory] in
lemma two {x : Vec2 K} {a b r : K} (h : |x 0 - a| ≤ r) (g : |x 1 - b| ≤ r) :
    size (x - ![a, b]) ≤ r := by
  apply BigZ.size_pi_le ((abs_nonneg _).trans h)
  apply atTwo <;> rw [Cart.size_k]
  · exact h
  · exact g

namespace Berth
variable {k : Keel K} {q : K4} {f : K → Ledger K} {v : K} {w : ℝ} (h : k.Berth q f v w)
include h

lemma xu :
    |(k.glass q f v).xu (k.time (f v) q) 0 - Round.cosh (q 3)| ≤ canopy⁻¹ := by
  rw [h.readings.1]
  exact h.inward_rad

lemma xu_zero (z : q 3 = 0) :
    size ((k.glass q f v).xu (k.time (f v) q) - ![1, 0]) ≤ canopy⁻¹ := by
  have a := h.xu
  rw [z, Round.cosh, neg_zero, K.exp_zero, show ((1:K)+1)/2=1 by karith] at a
  apply two a
  rw [h.readings.1, sub_zero]
  exact h.inward_angle z

lemma xn :
    size ((k.glass q f v).xn (k.time (f v) q) - ![0, k.amp * K.cos (k.start + q 3)]) ≤ canopy⁻¹ := by
  rw [h.readings.2]
  refine two ?_ h.aback_angle
  simpa only [show k.aback q 2 = 0 from rfl, zero_mul] using
    h.radial (u := k.aback q) (by dip [h.aback])

lemma stop (t : K) (a : t ∈ Icc 0 0.3) : k.Berth (pause q t) f v w := by
  refine ⟨h.helm.post (q := pause q t) ⟨h.interior.1, ?_⟩ _, h.fleetReady, h.beat⟩
  change |k.start + t| ≤ _
  dip [id a, h.start]

/-- The two-station signal into the calibration test. -/
theorem signal :
    Cal.Signal (k.glass q f v) (q 3) canopy⁻¹ (k.lam (f v) q) k.amp k.start (drop^994) := by
  have z := h.stop 0 (by dip)
  have p := h.stop Cal.peek (by dip via [Cal.peek])
  refine
    { amp_ok := ?_
      start_ok := by dip [h.start]
      span := by dip [h.span]
      scale := ?_
      time := rfl
      weight := rfl
      factor := rfl
      twist := h.twist
      kappa := h.kappa
      tv := h.tv
      central := ?_
      axes := ⟨_, by dip [h.skew], h.lo⟩
      error := by dip
      here := h.station
      zero := ?_
      probe := p.station
      det_price := h.det
      u₀ := ?_
      radial := p.xu
      n₀ := ?_
      n₁ := p.xn }
  · rw [amp, abs_neg, abs_mul, k.σ_abs, one_mul]; dip [h.maxZ]
  · rw [← k.σ_abs]
    exact (abs_abs_sub_abs_le_abs_sub ..).trans (by dip [h.lam])
  · change (k.guide (f v)).j (k.label q).1 0 ∈ _
    rw [h.zeroAxis]; dip [h.ratio]
  · rw [← mul_zero (k.lam (f v) q)]
    exact z.station
  · have a := z.xu_zero rfl
    rw [time_pause, mul_zero] at a; exact a
  · have a := z.xn
    rw [time_pause, mul_zero, show pause q 0 3 = 0 from rfl, add_zero] at a; exact a

end Berth
end Keel

/-! ## Symbol estimate

Use the small positive norm we get from calibration and test
against one timelike vector, a coordinate column.
-/

section
variable [Zoom]

def flash (o : Shaft) (t : K) :=
  (9:K) • o.grad t + o.g t *ᵥ o.L t

def tick : Launch K := Pi.single 0 1

def hand (o : Shaft) (t : K) :=
  difZ o.d.Z (o.ℓ, t) (tick, 0)

lemma grad_col {o : Shaft} {t : K} (j : (o.jac t).det ≠ 0) (i : Fin 4) :
    o.grad t ⬝ᵥ (o.jac t).col i = difZ o.f.tile o.ℓ (Wing.unit i).1 := by
  rw [Shaft.grad, pullDot, ← mulVec_single_one, leftInv j, dotProduct_single, mul_one]

lemma grad_L {o : Shaft} {t : K} (j : (o.jac t).det ≠ 0) : o.grad t ⬝ᵥ o.L t = 0 := by
  change _ ⬝ᵥ (o.jac t).col 3 = _
  rw [grad_col j, show (Wing.unit 3).1 = 0 by apply vecExt3 <;> rfl, difZ_dir_zero]

lemma grad_hand {o : Shaft} {t : K} (j : (o.jac t).det ≠ 0) :
    o.grad t ⬝ᵥ hand o t = difZ o.f.tile o.ℓ tick := by
  change _ ⬝ᵥ (o.jac t).col 0 = _
  rw [grad_col j, show (Wing.unit 0).1 = tick by apply vecExt3 <;> rfl]

lemma flash_hand [ShootAPI] {o : Shaft} {t : K} {w z}
    (v : o.Ready w z t) (j : (o.jac t).det ≠ 0)
    (p : o.g t *ᵥ o.L t = -(o.d.ride (o.ℓ, t)).2) :
    flash o t ⬝ᵥ hand o t =
    9 * difZ o.f.tile o.ℓ tick - o.d.j o.ℓ 0 := by
  rw [flash, add_dotProduct, smul_dotProduct, grad_hand j, p, neg_dotProduct, hand, v.guide.ride_pull]
  simp [tick, sub_eq_add_neg]

lemma flash_norm {o : Shaft} {t : K}
    (v : o.Frame t) (j : (o.jac t).det ≠ 0)
    (d : (o.g t).det ≠ 0) (s : (o.g t).IsSymm) :
    Geod.bil (o.g t)⁻¹ (flash o t) (flash o t) =
    9^2 * Geod.bil (o.g t)⁻¹ (o.grad t) (o.grad t) := by
  have e (w : K4) : (o.g t *ᵥ o.L t) ⬝ᵥ (o.g t)⁻¹ *ᵥ w = w ⬝ᵥ o.L t := by
    nth_rw 1 [← s.eq]
    rw [pullDot, rightInv d, dotProduct_comm]
  rw [Geod.bil, flash, add_dotProduct, e, add_dotProduct, smul_dotProduct]
  have a : (o.g t *ᵥ o.L t) ⬝ᵥ o.L t = 0 := (dotProduct_comm ..).trans v.orth_ll
  rw [smul_dotProduct, a, mulVec_add, leftInv d, dotProduct_add, grad_L j, mulVec_smul,
    dotProduct_smul, Geod.bil]
  simp [sq, mul_assoc]

end

namespace Keel
variable [Zoom] [Request] [Design] [Block] [Grain] [Lake]
variable [GenericTheory] [ArcTheory] [ElemTheory] [AxK.Theory] [Geod.Theory]

-- fixed theories

set_option linter.unusedSectionVars false

def chime (k : Keel K) := k.σ * K.sqrt 27

namespace Berth
variable {k : Keel K} {q : K4} {f : K → Ledger K} {v : K} {w : ℝ} (h : k.Berth q f v w)
include h

lemma chime : |k.chime| ∈ Icc 5 6 := by rw [Keel.chime, abs_mul, k.σ_abs]; dip

lemma g_eq : (k.lever q f v).g (q 3) = (f v).nom (k.hop (f v) q).1 :=
  congrArg _ h.Z

lemma nullmark :
    (k.lever q f v).g (q 3) *ᵥ (k.lever q f v).L (q 3) =
    -((k.guide (f v)).ride (k.label q)).2 := by
  change _ *ᵥ (k.guide (f v)).heading (k.label q) = _
  rw [h.g_eq, h.heading, h.ride, mulVec_smul, Geod.vel, mulVec_neg, rightInv h.frame.regular,
    smul_neg]
  rfl

lemma tick_size : size tick ≤ 10 := by dip via [tick]

lemma tiny_hand (j : ((k.lever q f v).jac (q 3)).det ≠ 0) :
    |flash (k.lever q f v) (q 3) ⬝ᵥ
      (k.chime⁻¹ • hand (k.lever q f v) (q 3))| ≤ canopy⁻¹ ^ 25 := by
  rw [dotProduct_smul, smul_eq_mul, flash_hand h.hub j h.nullmark]
  change |k.chime⁻¹ * (9 * difZ (k.fringe (f v)).tile (k.label q).1 tick -
    (k.guide (f v)).j (k.label q).1 0)| ≤ _
  rw [h.tile, h.zeroAxis,
    show plane k q f v tick = 1 by simp [plane, tick], show tick 1 = 0 from rfl,
    sub_zero, mul_add, mul_one, mul_add, add_sub_right_comm]
  rw [← sub_sub_sub_cancel_right _ _ 9]
  rw [← mul_sub_one]
  dip [h.ratio, h.windage, h.gap_mem, h.chime, h.flap h.tick_size, beta_mem]

lemma near_hand :
    size (k.chime⁻¹ • hand (k.lever q f v) (q 3) - AxK.dt) ≤ 0.01 := by
  let z := k.chime • AxK.dt
  have t : k.surface tick = z := by
    apply ext4 <;>
      dsimp [z, surface, tick, Pi.single, Function.update, AxK.dt, Keel.chime] <;> kring +merge
  have a : size (k.reply q f v 0 (tick, 0) - z) ≤ 100*tide 640 := by
    simp only [← t, Keel.reply, show tick 2 = 0 from rfl, mul_zero, zero_div, zero_smul, add_zero]
    exact h.ripple (by dip) h.tick_size
  let M := AxK.polarJac (physical k.spin (k.plot (f v) q))
  have b : size (bodily k.spin (k.reply q f v 0 (tick, 0)) - z) ≤ 100*tide 640 := by
    apply four; dsimp [fourLe, bodily]
    have d i : |k.reply q f v 0 (tick, 0) i - z i| ≤ 100*tide 640 := by dip [id a]
    dip [h.spin, d 0, d 1, d 2, d 3, show z 2 = 0 by simp [z, AxK.dt]]
  have e : M *ᵥ z = z := by
    unfold mulVec dotProduct
    simp only [Fin.sum_univ_four]
    apply ext4 <;> dsimp [z, AxK.dt, M, AxK.polarJac, rows4] <;> kring
  have u : AxK.dt = k.chime⁻¹ • (M *ᵥ z) := by
    rw [e]; exact (inv_smul_smul₀ (abs_pos.mp (by dip [h.chime])) _).symm
  change size (_ • difZ (k.guide (f v)).Z (k.label q) (tick, 0) - AxK.dt) ≤ _
  rw [u, h.reply, push, Bridge.tangent, ← smul_sub, ← mulVec_sub]
  dip [h.chime, id b, h.polar_bounds]

lemma heng : Heng.Frame k.spin (k.hop (f v) q).1 ((k.lever q f v).g (q 3)) := by
  rw [h.g_eq]
  have a : (k.hop (f v) q).1 ∈ Round.band := show |_ - _| ≤ _ from by dip [h.frame.band]
  have g := h.service.slate _ a
  exact ⟨by dip [h.spin], a, h.frame.symm, g.det, g.norm, g.inv, g.close, g.close_inv⟩

lemma flash_size
    (j : ((k.lever q f v).jac (q 3)).det ≠ 0)
    (low : Geod.bil ((k.lever q f v).g (q 3))⁻¹ ((k.lever q f v).grad (q 3))
      ((k.lever q f v).grad (q 3)) ≤ canopy⁻¹ ^ 55) :
    size (flash (k.lever q f v) (q 3)) ≤ canopy⁻¹ ^ 20 := by
  refine (h.heng.residual h.near_hand (h.tiny_hand j) ?_).trans (by dip)
  rw [flash_norm h.hub.frame j (by rw [h.g_eq]; exact h.frame.regular) h.heng.symm]
  apply (mul_le_mul_of_nonneg_left low (sq_nonneg _)).trans
  dip

/-! ## Lighting the lamp -/

lemma jac_price : Price 0 ((k.guide (f v)).jac (k.label q)) := by
  have a (d : Coord K) (g : Price 0 d) :=
    h.cost (Price.zero.pair g)
  intro i j
  rw [Guide.jac, basis4, of_apply, pack]
  refine Fin.lastCases ?_ (fun j => ?_) j
  · rw [Fin.snoc_last, Guide.heading, ← h.seen_single]
    exact (a _ (by fprice)).apply _
  · rw [Fin.snoc_castSucc, ← h.seen_single]
    refine (a _ (Price.pair ?_ .zero)).apply _
    intro i; rw [Pi.single_apply]; split <;> fprice

lemma exact_heading : ExactPrice 0 ((k.guide (f v)).heading (k.label q) 0) := by
  rw [← h.step_heading, h.push_time, h.col_time h.column]
  have p : ExactPrice 0 (k.speed (f v) q) := by
    have g : 0.9 ≤ k.speed (f v) q ∧ k.speed (f v) q ≤ 2 := by dip [h.speed]
    zprice +sign [g.1, g.2]
  fprice [p, h.lam_exact]; karith

lemma space_Z : Price 0 (Fin.tail ((k.guide (f v)).Z (k.label q))) := by
  rw [h.Z]; exact h.space

variable (s : Spindle K)

lemma token : Token w (k.half (f v) s).shot (k.guide (f v)) (k.fringe (f v)) (k.label q) :=
  ⟨⟨rfl, rfl, rfl, rfl⟩, h.toInlet.here, ⟨_, h.guided⟩, h.fringe⟩

end Berth
end Keel

section
variable [CalTheory]

/-- Needed grain restriction, prior to choosing Lantern's readiness scales. -/
def limit : ℝ := CalTheory.works.choose

lemma limit_pos : 0 < limit := CalTheory.works.choose_spec.1

end

namespace Keel

variable [Zoom] [Request] [Design] [Block] [Grain] [Lake]
variable [GenericTheory] [ArcTheory] [ElemTheory] [AxK.Theory] [Geod.Theory]
variable [CalTheory]

namespace Berth
variable {k : Keel K} {q : K4} {f : K → Ledger K} {v : K} {w : ℝ} (h : k.Berth q f v w)
include h

/-- Calibrate at any label of the slab. Also for getting
sharp price estimates for the wax criteria. -/
theorem bright (g : Grain.p ≤ limit) (s : Spindle K) {r : Gear} {b : ℝ}
    (rc : 0 ≤ r.cost) (rv : 0 ≤ r.η) (hb : 0 ≤ b) :
    Cal.Bright (k.lever q f v) (q 3) (k.half (f v) s).shot r b canopy⁻¹ := by
  have a : Cal.Scene (k.glass q f v).toShaft (q 3) (k.half (f v) s).shot r b :=
    ⟨⟨_, h.token s⟩, rfl, rfl, slit_cast, rc, hb, rv⟩
  exact CalTheory.works.choose_spec.2 a
    ⟨by dip, by rw [← grain_eq]; exact K.real_strictMono.monotone g⟩
    (by rw [← grain_eq]; exact ExactPrice.real Grain.pos.ne') h.signal

end Berth

variable {k : Keel K} {f : K → Ledger K} {s : Spindle K} {r : Gear}

lemma Berth.shot {q v} (h : k.Berth q f v (bid r)) (g : Grain.p ≤ limit)
    (rc : 0 ≤ r.cost) (rv : 0 ≤ r.η) (ra : 0 ≤ ask r) :
    BrightShot (1 / 10^20) r (fun v => k.half (f v) s) v (k.label q) := by
  have a := h.bright g s rc rv ra
  have t := h.token s
  refine
    { seat := {
        pos := t.pos
        guide := t.guide
        fringe := t.fringe
        center := a.center
        time := h.exact_heading.low.mono ra
        square := fun _ => ⟨a.square.1, a.norm.low.mono ra⟩
        space := h.space_Z }
      atSeat :=
        ⟨(h.fleetReady.joint h.toWet).launch, h.fleetReady.fringe_joint _ _⟩
      cost := h.cost
      jac := a.jac
      time := h.exact_heading
      square := a.norm
      rate := a.rate
      speed := by
        rw [map_div₀, map_one, map_pow, map_ofNat, show (1:K)/10^20 = 1e-20 by karith]
        exact a.speed
      separation := a.separation
      symbol := ?_ }
  rw [map_pow, grain_eq, ← Nat.cast_smul_eq_nsmul K, Nat.cast_ofNat]
  exact h.flash_size a.jac.ne_zero a.square.2

/-- The lighting criterion for one family. -/
theorem Armada.light (h : k.Armada f (bid r)) (a : k.Helm f)
    (beat : High 0 (k.gain - 1)) (g : Grain.p ≤ limit)
    (rc : 0 ≤ r.cost) (rv : 0 ≤ r.η) (p : Priced s r) :
    ReadyHalf k.g k.spin k.e r (fun v => k.half (f v) s) := by
  have b : Geod.fee (bid r) + bid r ≤ ask r := by
    have u := h.nonneg
    unfold Geod.fee ask bid at *
    linarith
  refine h.toTuned.readyHalf p (relax h.canvas b)
    ⟨_, show (0:ℝ)<1 / 10^20 by positivity, fun q v => ?_⟩
  exact Berth.shot ⟨a.post q v, h, beat⟩ g rc rv p.ask

end Keel
end

/-!
# Single years on the lake

Use `Month` to package assumptions that give everything for a
single year, with broad analytic width. It also underlies the tests
with further requirements (e.g., sharper widths). In order:

* nominally constant yaw, plus grazing correction;
* `Month.fleet`: the general geometry assumptions have been met;
* glow, lighting, focused and abidance tests;
* weather tests: sharp analytic widths on the pose;
* `voucher`: apply with the scale conditions and stagebill data;
* `paid`: contract.
-/

section

open DSL Ultra ZoomCalc
open Silo Stave Stage
open scoped Matrix ZoomCalc.Fast.Table ZoomCalc.Fast
open Geod

open Lake Set
open ZoomCalc.Cart (size)
attribute [local instance] tube

variable [Zoom] [Request] [Design] [Forecast] [Block] [Grain] [Lake]

/-- The environment of a lantern from one stagebill. -/
structure Month (dw : ℝ) (μ : K) (i : Stick) (b : Brochure) (w : ℝ) : Prop
    extends Aeon.Season dw μ b where
  ready : i.plate.Ready
  date : Date i b.toTicket
  scale_eq : b.hall.d = scale
  mass : b.hall.m = tide 800
  wind : b.hall.s = drop^1000 / K.sqrt (tide 300)
  slow : μ ≤ 1

  lower : dw * s 650 ≤ w
  upper : w ≤ b.slip.year.B0

  profile (v) : Round.Profile drop b.hall.s (tide 295) (b.nom v)
  service (v) : Round.Service ballast drop b.hall.s (tide 295) (b.nom v)
  around (e) : (stick i b.toTicket e).Around b.ledger
  metric : UniformZ w (Function.uncurry b.nom)
  coarse (v) : Keel.Coarse (b.ledger v)
  symm (v x) : (b.nom v x).IsSymm
  jet {v u t z δ} : Keel.Toss v u t z δ →
    Round.jetClose (b.nom v) (pull t z (b.ledger u)).nom (tide 646 * δ)

namespace Month
open scoped ZoomCalc.ZMove
variable {dw w : ℝ} {μ : K} {i : Stick} {b : Brochure} (h : Month dw μ i b w)
include h
local notation "keels" => stick i b.toTicket

lemma scale_price : ExactPrice dw scale := h.scale_eq ▸ h.coins.d.exactPrice
lemma spin_price : ExactPrice (dw * T.sVal) b.hall.s := h.coins.s.exactPrice
lemma pay_spin : dw * T.sVal ≤ w := by eprice [h.dw_nn, h.lower]
lemma nonneg : 0 ≤ w := by eprice [h.dw_nn, h.lower]

lemma wide : feeSpace dw + dw * T.sVal ≤ w := by
  unfold feeSpace; eprice [h.dw_nn, h.lower]

lemma fine : Fine w (Raw.tau i b.print) :=
  ⟨_, _, h.date.tau, h.date.leaflet.knob .., Year.width_pos ..,
    h.upper.trans (Year.width_bounds ..).1⟩

lemma pay [GenericTheory] (v x) : Price (-w) (b.nom v x) := by
  have a : size (b.nom v x) ≤ (tide 650)⁻¹ :=
    h.coarse v x 0 (by decide) 0 (by rw [Cart.size_zero]; exact zero_le_one)
  rw [← Cart.price_size]
  exact ((tide_price h.scale_price 650).inv.price.mono (neg_le_neg h.lower)).of_le
    (Cart.size_nonneg _) a

lemma gain (e) : ExactPrice 0 (keels e).gain := by
  zprice +sign [(h.date.gain_mem e).1, (h.date.gain_mem e).2]

/-! ## The yaw

Separate a constant yaw and a small correction from grazing
data (only switched on for the equatorial lamp).
-/

open Aeon.Season (graze query)

omit h in
def weight (k : Keel K) : K := if k.g = .eq then -k.σ / 3 else 0

omit h in
def ballastYaw (k : Keel K) : K := -k.spin * k.vel / K.sqrt 3

local notation "gust" => Grazing.yaw μ (graze b)

variable (e : Bool)
local notation "sk" => stick i b.toTicket e

omit h [Request] [Design] [Forecast] [Block] [Grain] [Lake] in
lemma weight_bound (k : Keel K) : |weight k| ≤ 1 := by
  unfold weight
  split
  · rw [abs_div, abs_neg, k.σ_abs]; norm_num
  · norm_num

omit h [Request] [Design] [Forecast] [Block] [Grain] [Lake] in
lemma ballast_zero {k : Keel K} (he : k.g = .eq) : ballastYaw k = 0 := by
  rw [ballastYaw, Keel.vel, he]
  change -_ * K.real 0 / _ = _
  rw [map_zero, mul_zero, zero_div]

lemma yaw (v q) : (sk).yaw (b.ledger v) q = ballastYaw sk + weight sk * gust (query μ v q) := by
  rw [Keel.yaw, Keel.angle_label _ _ _ h.date.spin_pos.ne', weight]
  split
  · rename_i he
    rw [ballast_zero he, zero_add]
    change _ = _ * (b.ledger v).graze.ζ (μ * q 0 / μ) (q 2) (q 1)
    rw [mul_div_cancel_left₀ _ h.pos.ne', div_mul_eq_mul_div, neg_mul]
  · rw [zero_mul, add_zero]; rfl

lemma angle (v) (a : Coord K) :
    (sk).angle (b.ledger v) a.1 = (sk).yaw (b.ledger v) ((sk).decode a) := by
  rw [Keel.yaw, Keel.label, Keel.decode, enc_dec (show (sk).spin ≠ 0 from h.date.spin_pos.ne')]

lemma gust_lifts : Lifts gust := h.fair.lifts.snd.fst

lemma gust_hol (x) : HolAt gust x := (Aeon.Edits.hol h.fair x).snd.fst

lemma gust_small (j : ℕ) (hj : j ≤ 3) (x d) (hd : size d ≤ 1) :
    |iterZ j gust x d| ≤ spray :=
  (h.fair.yaw_small j hj x d hd).trans_eq (by rw [h.mass]; rfl)

lemma yaw_lifts :
    Lifts (fun z : K × K4 => (sk).yaw (b.ledger z.1) z.2) := by
  have a : Lifts (fun z : K × K4 => query μ z.1 z.2) := by unfold query; zmove
  simp_rw [h.yaw e]
  exact (LiftsOn.const _).add ((LiftsOn.const _).mul (h.gust_lifts.comp a (fun _ _ => trivial)))

lemma yaw_arc {v} {q : K4} {j : K → K} {r : K → K4} (a : Arc j) (d : Arc r)
    (m : ∀ t ∈ delta,
      High (feeAngle dw) (j t - v) ∧
      High (feeAngle dw) (μ * (r t 0 - q 0)) ∧
      High (feeAngle dw) (r t 1 - q 1) ∧
      High (feeSpace dw) (r t 2 - q 2)) :
    Arc (fun t => (sk).yaw (b.ledger (j t)) (r t)) := by
  have f : Arc (fun t => query μ (j t) (r t)) :=
    arc4 a ((Arc.const _).mul (d.apply 0)) (d.apply 1) (d.apply 2)
  have mv : MapsTo (fun t => query μ (j t) (r t)) delta (Grazing.box dw (query μ v q)) := by
    intro t ht
    obtain ⟨dv, dt, dz, dr⟩ := m t ht
    rw [mul_sub] at dt
    exact ⟨high_pi_iff.mpr (by
      apply atFour
      · exact dv
      · exact dt
      · exact dz
      · exact dr.mono h.angles.2), dr⟩
  simp_rw [h.yaw e]
  exact (Arc.const _).add ((Arc.const _).mul (h.fair.hol _ f mv).snd.fst)

lemma yaw_wide (v q) :
    Hol (fun z : K × K4 => (sk).yaw (b.ledger z.1) z.2) (disc (feeSpace dw) (v, q)) := by
  intro j a m
  apply h.yaw_arc (v := v) (q := q) e a.fst a.snd
  intro t ht
  have r := (mem_disc.mp (m ht)).snd
  exact ⟨(m ht).fst.mono h.angles.2, (h.price.mul_high (r.apply 0)).mono (by simpa using h.angles.2),
    (r.apply 1).mono h.angles.2, r.apply 2⟩

lemma yaw_hol (v q) : HolAt ((sk).yaw (b.ledger v)) q := by
  use feeSpace dw
  intro z a m
  apply h.yaw_wide e v q ((Arc.const v).pair a)
  intro t ht
  exact (show High _ (v-v) from by simp).pair (mem_disc.mp (m ht))

lemma uniform : UniformZ w (fun z : K × Launch K => (sk).angle (b.ledger z.1) z.2) := by
  have a (v l) : (sk).angle (b.ledger v) l = _ := h.angle e v (l, 0)
  simp_rw [a]
  constructor
  · have d : Lifts (fun z : K × Launch K => (z.1, (sk).decode (z.2, 0))) :=
      LiftsOn.id.fst.pair ((sk).decode_lifts.comp
        (LiftsOn.id.snd.pair (.const 0)) (fun _ _ => trivial))
    exact (h.yaw_lifts e).comp d (fun _ _ => trivial)
  · intro x z a m
    apply h.yaw_wide e x.1 ((sk).decode (x.2, 0))
      (a.fst.pair ((sk).decode_arc (a.snd.pair (.const 0))))
    intro t ht
    have g := (mem_disc.mp (m ht)).mono h.wide
    have nn := h.card.motion.1
    exact (g.fst.mono (le_add_of_nonneg_right nn)).pair
      ((sk).decode_high h.spin_price.low nn (g.snd.pair (show High _ ((0:K)-0) by simp)))

variable [GenericTheory]

lemma gust_bound (x) : |gust x| ≤ spray :=
  h.gust_small 0 (by decide) x 0 (by rw [Cart.size_zero]; exact zero_le_one)

lemma yard (v q) :
    |(sk).yaw (b.ledger v) q - ballastYaw sk| ≤ spray := by
  rw [h.yaw, add_sub_cancel_left, abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (weight_bound _)).trans (h.gust_bound _)

lemma turns (eqn : i.plate = .eq) (v) : Porch.Turns sk (b.ledger v) Keel.brace := by
  have g : spray ≤ Keel.brace := by dip via [spray, Keel.brace]
  refine ⟨weight sk, v, μ, gust, (weight_bound _).trans (by dip via [Keel.brace]),
    by dip via [Keel.brace] [h.pos, h.slow], fun x =>
      ⟨(h.gust_bound x).trans g, h.gust_hol _,
        fun j hj d hd => (Cart.size_k _).trans_le ((h.gust_small j hj.2 x d hd).trans g)⟩,
    fun q => ?_⟩
  exact (h.yaw e v q).trans (by rw [ballast_zero (show (sk).g = _ from eqn), zero_add]; rfl)

variable [IntegrationTheory] [ArcTheory]

lemma gust_lip (x y) : |gust x - gust y| ≤ size (x-y)*spray := by
  rw [← Cart.size_k]
  refine segment convex_univ (by dip via [spray]) h.gust_lifts ?_ trivial trivial
  intro z _ d hd
  have r := h.gust_small 1 (by decide) z (fun _ => d)
    (BigZ.size_pi_le zero_le_one (fun _ => hd))
  rw [iterZ_one] at r
  exact ⟨_, (h.gust_hol z).hasDifZ _, (Cart.size_k _).trans_le r⟩

lemma yaw_lip {v u q r δ} (hv : |v-u| ≤ δ) (hq : size (q-r) ≤ δ) :
    |(sk).yaw (b.ledger v) q - (sk).yaw (b.ledger u) r| ≤ spray * δ := by
  rw [h.yaw, h.yaw, add_sub_add_left_eq_sub, ← mul_sub, abs_mul, mul_comm spray]
  refine (mul_le_of_le_one_left (abs_nonneg _) (weight_bound _)).trans ((h.gust_lip ..).trans
    (mul_le_mul_of_nonneg_right ?_ (by dip via [spray])))
  have n i : |q i - r i| ≤ δ := (BigZ.abs_apply_le_size (q-r) i).trans hq
  refine BigZ.size_vector_le ((abs_nonneg _).trans hv) ?_
  apply atFour
  · exact hv
  · change |μ * q 0 - μ * r 0| ≤ δ
    rw [← mul_sub, abs_mul, abs_of_pos h.pos]
    exact (mul_le_of_le_one_left (abs_nonneg _) h.slow).trans (n 0)
  · exact n 1
  · exact n 2

lemma floats (v) : (sk).Floats (b.ledger v) where
  ready := h.ready
  wind := h.wind
  profile := h.profile v
  service := h.service v
  yaw_hol := h.yaw_hol e v
  yard q := (h.yard e v q).trans (by dip via [spray])
  steady q r := (h.yaw_lip e (by rw [sub_self, abs_zero]; exact Cart.size_nonneg _) le_rfl).trans
    (mul_le_mul_of_nonneg_right (by dip via [spray]) (Cart.size_nonneg _))

lemma yaw_shift {v u t z δ} (g : Keel.Toss v u t z δ) (q) :
    |(sk).yaw (b.ledger u) (shift t z q) - (sk).yaw (b.ledger v) q| ≤ tide 646 * δ := by
  rcases g with rfl|⟨dv, dt, dz, _⟩
  · dip via [spray] [h.yard e u (shift t z q), h.yard e v q] with [ballastYaw sk]
  · have n := (abs_nonneg _).trans dv
    refine (h.yaw_lip e dv ?_).trans (mul_le_mul_of_nonneg_right (by dip via [spray]) n)
    rw [shift_eq, add_sub_cancel_left]
    apply BigZ.size_vector_le n
    apply atFour
    · exact dt
    · exact dz
    · simpa using n
    · simpa using n

theorem fleet : (sk).Fleet b.ledger w where
  nonneg := h.nonneg
  exact := h.gain e
  uniform := h.uniform e
  bound v l := by
    rw [show _ = _ from h.angle e v (l, 0)]
    exact Price.one.of_abs_le (((h.floats e v).yaw _).trans (by dip))
  floats := h.floats e
  low := h.spin_price.low.mono h.pay_spin
  metric := h.metric
  pay := h.pay
  symm := h.symm
  around := h.around e
  jet := h.jet
  yaw := h.yaw_shift e

/-! ## Broad geometry and lighting -/

variable [ElemTheory] [AxK.Theory] [Geod.Theory]

lemma berth {q} (s : q ∈ i.plate.slab 0) (v) : (sk).Berth q b.ledger v w :=
  ⟨(h.fleet e).helm.post s v, (h.fleet e).toArmada, h.date.gain_high _⟩

theorem glows : Glows i b w where
  metric _ _ := rfl
  tau _ _ := h.date.spindle_tau
  port _ _ := rfl
  render m e := by
    rw [h.date.bulb]
    exact (h.fleet e).toArmada.render (h.date.link e) m h.date.spindle_link h.fine
  shape e v := by rw [h.date.bulb, h.scale_eq]; exact (h.fleet e).helm.shape v
  pos s e v := by
    rw [h.date.bulb]
    have a := h.berth e s v
    exact a.pos_eq.trans a.toInlet.point
  start s z e v := by rw [h.date.bulb]; exact (h.berth e s v).start_run z
  wide e := by
    rw [h.date.bulb]
    exact Keel.relax (h.fleet e).toArmada.broad (by unfold Lantern.fee Geod.fee; linarith [h.nonneg])
  drift e := by
    rw [h.date.bulb, h.scale_eq]
    exact ⟨fun m s => ((h.fleet e).steady m s).1⟩
  opposite eqn v := by
    simp_rw [h.date.bulb]
    exact ⟨fun s e => (h.berth e (by rw [eqn]; exact s) v).opp eqn,
      fun _ e => (keels e).opp_tune _ eqn h.date.spin_pos.ne' _⟩
  gain _ _ _ _ := rfl
  tuned e _ := h.date.gain_mem e
  pitch := h.date.pitch
  tile_lip e v _ _ s s' := by
    rw [h.date.bulb]
    exact (h.berth e s' v).tune_lip (h.date.gain_mem e) (h.berth e s v).toWet

theorem lit [CalTheory] (g : Grain.p ≤ limit) {t : Toll} (c : 10^99 * w ≤ t.charge)
    (f : 0 ≤ t.fee) (η : 0 ≤ t.η) : Lit i b t := by
  have n : 0 ≤ t.charge := (mul_nonneg (by positivity) h.nonneg).trans c
  have r := h.date.priced t n f
  intro e
  rw [h.date.bulb]
  have m : w ≤ bid (gear i b t) := by
    change w ≤ t.charge / _
    linarith [h.nonneg]
  exact ((h.fleet e).mono m).toArmada.light (h.fleet e).helm (h.date.gain_high e) g f η r

theorem focused [TransferTheory] [FilterTheory] [Porch.Theory] (eqn : i.plate = .eq)
    (sun : SharpSun dw b.hall.s μ b.nom)
    (top : DawnTop dw b.hall.d b.hall.m b.hall.s b.nom) :
    Focused i b dw := by
  rw [h.scale_eq, h.mass] at top
  have a (v) : (keels false).Shoal b.ledger v :=
    ⟨(h.fleet false).helm, eqn, rfl,
      fun q => by
        have r := h.yard false v q
        rwa [ballast_zero (show (keels false).g = _ from eqn), sub_zero] at r,
      fun p hp z => top.equator p hp z v⟩
  have d (v) {q} (s : porch b q) := (a v).crest (q := q) (by rw [porch, h.scale_eq] at s; exact s)
  constructor
  · intro v q s
    rw [h.date.bulb, h.mass]
    exact (d v s).dip_bound
  · rintro rfl v w t z q s
    have m : (keels false).Pale b.ledger :=
      ⟨⟨_, h.fleet _⟩, a, h.scale_price, ⟨μ, sun⟩, top⟩
    rw [h.date.bulb]
    exact m.drift w t z (d v s)
  · intro v j hj q s
    rw [h.date.bulb, h.scale_eq]
    exact (d v s).low (h.coarse v) (h.turns _ eqn _) j hj
  · intro v q s z
    rw [h.date.bulb]
    exact (d v s).launched z

end Month

/-! ## Consecutive years -/

namespace Keel
omit [Forecast]
variable [GenericTheory] [ArcTheory] [AxK.Theory] [Geod.Theory] [ElemTheory]

/-- Even changing gain. -/
lemma compare {k k' : Keel K} {l m q η}
    (g : k.g = k'.g) (e : k.e = k'.e) (i : k.Inlet l q) (j : k'.Inlet m q)
    (c : Calm η) (jets : Round.jetClose l.nom m.nom η)
    (yaw : |k'.yaw m q - k.yaw l q| ≤ η) :
    size (k'.run m q - k.run l q) ≤ η / tide 402 ∧
    |k'.verse m q - k.verse l q| ≤ η ∧
    size (k'.oars m q - k.oars l q) ≤ η / tide 402 := by
  have w := i.wind.trans j.wind.symm
  rcases k with ⟨p, b, s, a⟩
  cases k'
  cases g; cases e; cases w
  have t : Twin ⟨p, b, s, a⟩ l m q η :=
    ⟨i, ⟨⟨⟨j.ready, j.wind, j.profile, j.service, j.yaw_hol, j.yard, j.steady⟩,
       j.slab⟩, j.interior⟩, c, i.echo jets, yaw⟩
  exact ⟨t.run, t.verse, t.oars⟩

end Keel

omit [Request] [Design] [Forecast] [Block] [Grain] [Lake] in
lemma weaker {g g' η δ} (h : Round.jetClose g g' η) (e : η ≤ δ) :
    Round.jetClose g g' δ :=
  fun x b j l v a => (h x b j l v a).trans e

namespace Month
variable {dw w : ℝ} {μ : K} {i : Stick} {b : Brochure} (h : Month dw μ i b w)
include h

omit h in
def bar (dw : ℝ) (b : Brochure) := depth b + dw * s 402

lemma margin : dw * s 646 < bar dw b ∧ bar dw b ≤ b.slip.x * b.slip.page.v 220 := by
  unfold bar depth
  eprice [h.card.x_base, h.dw_nn]

lemma early (a : b.slip.age = 0) (x : b.slip.x = Lane.main.startWt) :
    2 * spray ≤ mon (bar dw b) := by
  have g : bar dw b < dw * s 800 := by
    unfold bar depth
    rw [x, Lane.startWt]
    eprice [h.age a]
  have p := (tide_price h.scale_price 800).price.high g
  exact le_trans (by dip via [spray] : 2 * spray ≤ tide 800) (by zprice +sign [p])

lemma calm : Keel.Calm (mon (bar dw b)) := by
  refine ⟨mon_pos _, ?_⟩
  have p := tide_price h.scale_price 646
  have m := (ExactPrice.mon _).price.high h.margin.1
  zprice +sign [m, p, show 0 < tide 646 from by dip]

lemma norm_eq (e v q) :
    normalized b.hall.s e (bulb i b e v) q = (stick i b.toTicket e).verse (b.ledger v) q := by
  rw [h.date.bulb]
  exact mul_div_cancel_left₀ _ (h.gain e).ne_zero

variable {b' : Brochure} {w' : ℝ} (h' : Month dw μ i b' w')
include h'

variable [GenericTheory]

lemma yaw_compare (x : b.slip.age = 0 → b.slip.x = Lane.main.startWt)
    (c : Change b b') (e v q) :
    |(stick i b'.toTicket e).yaw (b'.ledger v) q - (stick i b.toTicket e).yaw (b.ledger v) q| ≤
    mon (bar dw b) := by
  have same : ballastYaw (stick i b'.toTicket e) = ballastYaw (stick i b.toTicket e) :=
    congrArg (fun s => -s * (stick i b.toTicket e).vel / K.sqrt 3) (h'.wind.trans h.wind.symm)
  by_cases a : b.slip.age = 0
  · refine le_trans ?_ (h.early a (x a))
    have j := h'.yard e v q
    rw [same] at j
    apply abs_le.mpr; constructor <;> karith [abs_le.mp j, abs_le.mp (h.yard e v q)]
  have y : (stick i b'.toTicket e).yaw (b'.ledger v) q = (stick i b.toTicket e).yaw (b.ledger v) q := by
    rw [h'.yaw, h.yaw, same, show Aeon.Season.graze b = Aeon.Season.graze b' from funext (c.graze a)]
    rfl
  rw [y, sub_self, abs_zero]
  exact (mon_pos _).le

variable [IntegrationTheory] [ArcTheory] [ElemTheory] [AxK.Theory] [Geod.Theory]

omit h' in
lemma oars_eq (e v) {q} (s : q ∈ i.plate.slab 0) :
    (bulb i b e v).half.guide.heading (enc b.hall.s e q) =
      (stick i b.toTicket e).oars (b.ledger v) q := by
  rw [h.date.bulb]
  exact (h.berth e s v).oars

theorem abides (x : b.slip.age = 0 → b.slip.x = Lane.main.startWt)
    (c : Change b b') (jets : ∀ v,
      Round.jetClose (b.nom v) (b'.nom v) (mon (b.slip.x * b.slip.page.v 220))) :
    Abides i b b' := by
  have g (e v) {q} (s : q ∈ i.plate.slab 0) :=
    Keel.compare (k := stick i b.toTicket e) (k' := stick i b'.toTicket e) rfl rfl
      (h.berth e s v).toInlet (h'.berth e s v).toInlet h.calm
      (weaker (jets v) (mon_strictAnti.antitone h.margin.2)) (h.yaw_compare h' x c e v q)
  have p : Price (depth b) (mon (bar dw b) / tide 402) := by
    simpa [bar] using (ExactPrice.mon (bar dw b)).price.div (tide_price h.scale_price 402).low
  constructor <;> intro e v q s
  · rw [h.date.bulb, h'.date.bulb]
    exact Cart.price_size.mp (p.of_le (Cart.size_nonneg _) (g e v s).1)
  · rw [h.norm_eq, h'.norm_eq]
    exact (Price.of_mon (g e v s).2.1).mono (by unfold bar; eprice [h.dw_nn])
  · rw [h.oars_eq e v s, h'.oars_eq e v s]
    exact Cart.price_size.mp (p.of_le (Cart.size_nonneg _) (g e v s).2.2)

end Month

/-! ## Wax

First collect some prices at every berth. Then for motion criteria
we want these throughout boxes of the two profiles;
it will remain to check launch holomorphy, the metric width and swing.
-/

open Drizzle (Profile)
open Heel (Step)

namespace Keel
omit [Forecast]

structure Lustre (o : Lens.Shot K) (d : Guide K) (a : Coord K) : Prop where
  pos_b : 0 < (d.target a).b
  pos_delta : 0 < (d.target a).delta
  b : ExactPrice 0 (d.target a).b
  delta : ExactPrice 0 (d.target a).delta
  det : ExactPrice 0 (d.target a).E.det
  screen : Price 0 (o.screen 0 a)
  inv : Price 0 (o.screen 0 a)⁻¹
  ds : Price 0 (difZ (o.screen 0) a (0, 1))
  charge : ExactPrice 0 (o.charge a)
  rate : ExactPrice 0 (o.rate a)
  core : ExactPrice 0 (o.core a).det
  opt : ExactPrice 0 (o.opt 0 a 0)
  ratio : ExactPrice 0 (o.ratio a)

variable [GenericTheory] [AxK.Theory] [ArcTheory]

lemma socket_price {k : Keel K} {l q} (h : k.Wet l q) :
    ExactPrice 0 (k.socket l q).b ∧ ExactPrice 0 (k.socket l q).delta ∧
    ExactPrice 0 (k.socket l q).E.det := by
  have f := k.port l q
  rw [f.b, f.delta, f.det]
  have g : (k.cylinder l q).b ≤ 10^8 ∧ (k.cylinder l q).delta ≤ 10^8 := by
    dip via [Cylinder.b, Cylinder.delta, Cylinder.c] [h.neat.1, h.neat.2.1]
  zprice +sign [g, h.neat.2.2, h.bow_det.1, h.bow_det.2]

omit [Request] [Design] [Block] [Grain] [Lake] [GenericTheory] [AxK.Theory] [ArcTheory] in
lemma ratio_price {b r} {o : Lens.Shot K} {a} (c : Lens.Shot.Center b r o a)
    (p : o.port = 1e-10) :
    ExactPrice 0 (o.ratio a) := by
  have l : 1/10000 ≤ o.ratio a := by
    have g := c.ratio_lower
    rw [p] at g
    karith [g]
  have u : o.ratio a ≤ 10000 := by
    have g := c.ratio_upper
    rw [p] at g
    karith [g]
  zprice +sign [l, u]

variable [ElemTheory] [Geod.Theory]

lemma Berth.lustre [CalTheory] [LensTheory] {k : Keel K} {q f v w}
    (h : k.Berth q f v w) (g : Grain.p ≤ limit) (s : Spindle K) :
    Lustre (k.half (f v) s).shot (k.guide (f v)) (k.label q) := by
  have t := (h.token s).facts
  have j := h.bright g s (r := ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩) le_rfl le_rfl le_rfl
  have c := j.center
  obtain ⟨bp, dp, ep⟩ := socket_price h.toWet
  refine ⟨h.valid.pos_b, h.valid.pos_delta, bp, dp, ep, c.screen.mono (by simp),
    c.screen_inv.mono (by simp), j.ds, j.charge, j.rate, ⟨?_, c.core_low⟩,
    ⟨?_, c.opt_low⟩, ratio_price c slit_cast⟩
  · rw [t.core]
    exact h.jac_price.detZ.mono (by simp)
  · rw [t.opt]
    exact (k.j_price _ (h.fleetReady.bound _ _)).apply 0

omit [ElemTheory] in
lemma Wet.fresh [Drizzle.Theory] {k : Keel K} {l q} (h : k.Wet l q)
    (r : ∃ C : ℝ, ballast = K.real C) {u} (p : Low u k.spin) :
    Drizzle.Fresh u l.nom (k.seed l q) (q 3) := by
  obtain ⟨C, r⟩ := r
  have g := h.fuel
  rw [r] at g
  rw [h.seed, ← mul_div_cancel_left₀ (q 3) h.lam_ne]
  apply Drizzle.Fresh.of_fuel g
  · refine ⟨2, by norm_num, ?_⟩
    rw [map_ofNat]
    dip [h.lam]
  · zprice [p]

end Keel

/-! ## Two profiles -/

structure Climate (dw : ℝ) (μ : K) (b : Brochure) (p : Profile) : Prop
    extends Aeon.Basic dw b p where
  pay : dw * T.sVal ≤ p.T
  gust : p = sunbeam dw b.hall.s μ ∨ ∀ v, (b.ledger v).graze = .blank
  mist (v) {x} : b.hall.R x ∈ Icc 0.08 0.272 → p.Mist b.nom (v, x)

namespace Month
variable [Drizzle.Theory] {dw : ℝ} {μ : K} {b : Brochure}
omit [Grain] [Lake]

lemma sun (h : Aeon.Season dw μ b) (m : SharpSun dw b.hall.s μ b.nom) :
    Climate dw μ b (sunbeam dw b.hall.s μ) where
  toBasic := h.sun
  pay := by rw [h.sun_T]; unfold feeSpace; eprice [h.dw_nn]
  gust := Or.inl rfl
  mist v x r := by
    apply Drizzle.Profile.Mist.of_pull h.sun.valid
    intro a ha g
    let f t := ((a t).2.2.2, (a t).1, μ * (a t).2.1, (a t).2.2.1)
    have b : Arc f := ha.snd.snd.snd.pair
      (ha.fst.pair (((Arc.const μ).mul ha.snd.fst).pair ha.snd.snd.fst))
    have d := m v x ⟨le_trans (by karith) r.1, r.2.trans (by karith)⟩ b (fun t ht => by
      obtain ⟨k, ⟨l, j⟩, w⟩ := g ht
      rw [h.sun_T] at w
      refine ⟨w, k.pair ?_⟩
      change High _ ((f t).2.2 - 0)
      rw [sub_zero]
      exact l.pair j)
    simp only [f, mul_div_cancel_left₀ _ h.pos.ne'] at d
    exact d

lemma morning (h : Aeon.Season 1 μ b)
    (blank : ∀ v, (b.ledger v).graze = .blank)
    (dawn : ∀ x, 0.04 ≤ b.hall.R x → ∀ v, Hol (Function.uncurry b.nom) (disc T.sVal (v, x))) :
    Climate 1 μ b (daybreak b.hall.s) := by
  let r := T.sVal + s 267
  have pos : 0 ≤ r := by unfold r; eprice []
  have pay : 1 * T.sVal ≤ r := by unfold r; eprice []
  have cost : r ≤ 1 * s 500 := by unfold r; eprice []
  refine ⟨⟨⟨pos, h.spin, h.coins.s.ne_zero, Price.one⟩, rfl, cost, fun _ => ExactPrice.one.low⟩,
    pay, Or.inr blank, ?_⟩
  intro v x g
  rw [one_mul] at pay
  exact Drizzle.Profile.Mist.of_hol ((dawn x (le_trans (by karith) g.1) v).mono
    (fun _ a => (mem_disc.mp a).mono pay))

end Month

/-- Pose and weather for a lantern. -/
structure Glaze (dw : ℝ) (μ : K) (i : Stick) (b : Brochure) (w : ℝ)
    (p : Profile) (e : Bool) (x : Step) : Prop extends Month dw μ i b w where
  heat : Aeon.Heated i b e x
  climate : Climate dw μ b p

namespace Glaze
variable {dw : ℝ} {μ : K} {i : Stick} {b : Brochure} {w : ℝ} {p : Profile}
  {e : Bool} {x : Step} (h : Glaze dw μ i b w p e x)
include h

local notation "sk" => stick i b.toTicket e
local notation "loc" => Aeon.decode b e
local notation "rim" => ruler b.hall.s e
local notation "patch" => p.box (ruler b.hall.s e) x

lemma within {y} (hy : y ∈ patch) : loc y ∈ i.plate.slab 0 :=
  h.heat.box h.date.spin_pos.ne' h.climate.valid hy

lemma label (y) : (sk).label (loc y) = y.2 := h.toSeason.enc e y

lemma moves {y y'} (m : p.run rim y y') : Moves p y.1 (loc y) y'.1 (loc y') :=
  (run_iff h.date.spin_pos.ne').mp m

lemma z_price {y y'} (m : p.run rim y y') : Price 0 (y'.2.1 1 - y.2.1 1) := by
  rw [← h.label y', ← h.label y]
  change Price _ ((sk).σ * loc y' 1 - (sk).σ * loc y 1)
  rw [← mul_sub]
  fprice [(sk).σ_exact, (h.moves m).turn.price.mono h.climate.valid.j]

lemma r_price {y y'} (m : p.run rim y y') : Price 0 (y'.2.1 2 - y.2.1 2) := by
  rw [← h.label y', ← h.label y]
  change Price _ (b.hall.s * loc y' 2 / K.sqrt 3 - b.hall.s * loc y 2 / K.sqrt 3)
  rw [← sub_div, ← mul_sub]
  fprice [h.spin, (h.moves m).start.price.mono h.climate.valid.t]
  karith

variable {z : K → Step}

lemma yaw (a : Arc z) (g : MapsTo z delta patch) :
    Arc (fun t => (sk).yaw (b.ledger (z t).1) (loc (z t))) := by
  rcases h.climate.gust with rfl|n
  · apply h.toMonth.yaw_arc (v := x.1) (q := loc x) e a.fst ((sk).decode_arc a.snd)
    intro t ht
    have m := h.moves (g ht)
    have s := m.start
    rw [h.sun_T] at s
    exact ⟨m.spectator, m.time, m.turn, s⟩
  · simp_rw [h.toMonth.yaw e]
    unfold Grazing.yaw Aeon.Season.graze
    simp_rw [n]
    exact Arc.const (Month.ballastYaw sk + Month.weight sk * 0)

omit h [Grain] [Lake] [Block] in
lemma step_run (g : MapsTo z delta patch) {t} (ht : t ∈ delta) : p.run rim (z 0) (z t) :=
  Drizzle.Profile.run.trans (.symm (g zero_mem_delta)) (g ht)

variable [ArcTheory] [ElemTheory]

lemma sings (a : Arc z) (g : MapsTo z delta patch) :
    (sk).Sings (fun t => b.ledger (z t).1) (fun t => (z t).2.1) := by
  refine (sk).sings ?_ a.snd.fst (fun _ ht => h.r_price (step_run g ht))
  simp_rw [h.toMonth.angle e]
  exact h.yaw a g

lemma silk : Drizzle.Silk (fun v => (sk).fringe (b.ledger v)) patch where
  tile := fun _ a g => (h.sings a g).tile
  base := fun _ a g => (h.sings a g).base
  tilt := fun _ a g => (h.sings a g).tilt
  focus := .const _
  bias := .const _

variable [AxK.Theory]

omit [ArcTheory] in
lemma launch (a : Arc z) (g : MapsTo z delta patch) :
    Arc (fun t => ((sk).guide (b.ledger (z t).1)).q (z t).2.1) ∧
    Arc (fun t => ((sk).guide (b.ledger (z t).1)).lead (z t).2.1) :=
  (sk).launch_arcs (fun t => b.ledger (z t).1) a.snd.fst (fun _ ht => h.z_price (step_run g ht))

open Drizzle (pass start duration)
open Keel (pause)

local notation "guides" => fun v => Keel.guide (stick i b.toTicket e) (b.ledger v)

/-! ## Prefix phases and swing -/

omit [ArcTheory] [ElemTheory] [AxK.Theory] in
lemma pass_eq (t y) : pass b.nom (start (guides)) duration t y =
    (sk).wake (b.ledger y.1) (pause (loc y) (loc y 3*t)) := by
  rw [Keel.wake, Keel.label_pause, h.label]
  rfl

variable [GenericTheory] [IntegrationTheory] [Geod.Theory]

omit [IntegrationTheory] in
lemma radial {v q} (d : (sk).Inlet (b.ledger v) q) :
    b.hall.R ((sk).wake (b.ledger v) q).1 = (bulb i b e v).run q 2 := by
  rw [h.date.bulb]
  change (AxK.srad (((sk).guide (b.ledger v)).Z _) - 3) / (sk).spin = (sk).run _ _ 2
  rw [d.point, d.run, cart, AxK.srad_polar d.patch.1]
  rw [show physical _ _ 2 = 3 + (sk).spin * _ from rfl, add_sub_cancel_left,
    mul_div_cancel_left₀ _ d.pos.ne']

lemma prefix_berth {y u} (hy : y ∈ patch) (hu : u ∈ uIcc 0 (loc y 3)) :
    (sk).Berth (pause (loc y) u) b.ledger y.1 w :=
  have d := h.toMonth.berth e (h.within hy) y.1
  ⟨d.toPost.pause hu, d.fleetReady, d.beat⟩

lemma mist (t) (ht : t ∈ Icc (0:K) 1) :
    p.Mist b.nom (x.1, (pass b.nom (start (guides)) duration t x).1) := by
  rw [h.pass_eq]
  apply h.climate.mist
  have g := Keel.reel (loc x 3) t ht
  rw [h.radial (h.prefix_berth (.refl ..) g).toInlet]
  exact h.heat.2 _ g

lemma gust_shift {v v' θ φ q} (dv : High p.J (v'-v)) (g : p.whiff θ φ)
    (s : q ∈ i.plate.slab 0) :
    High p.T ((sk).wake (b.ledger v') (shift θ φ q) - Drizzle.blow θ φ ((sk).wake (b.ledger v) q)) := by
  have tp := (tide_price h.scale_price 640).price
  suffices ∃ δ, Keel.Toss v v' θ φ δ ∧ High p.T (δ * tide 640) by
    obtain ⟨δ, d, l⟩ := this
    rw [← Cart.high_size]
    apply l.of_abs_le
    rw [abs_of_nonneg (Cart.size_nonneg _)]
    exact ((h.toMonth.fleet e).steady d s).2.trans (le_abs_self _)
  rcases h.dw_cases with a|a
  · have m := h.climate.late a
    have r := g.time.div m
    rw [sub_zero, mul_div_cancel_left₀ _ m.ne_zero] at r
    have u : High 0 (|v'-v| + |θ| + |φ|) := ((dv.abs.add r.abs).add g.turn.abs).mono h.climate.valid.j
    refine ⟨_, Or.inr ?_, (u.mul_price tp).mono (by eprice [a, h.climate.cost])⟩
    have j : |v'-v| + |θ| + |φ| ≤ 1 := by zprice +sign [u]
    exact ⟨by karith [abs_nonneg θ, abs_nonneg φ],
      by karith [abs_nonneg (v'-v), abs_nonneg φ],
      by karith [abs_nonneg (v'-v), abs_nonneg θ], j⟩
  · exact ⟨1, Or.inl rfl, by rw [one_mul]; exact tp.high (by eprice [a, h.climate.cost])⟩

lemma wake_high {v q r} (s : q ∈ i.plate.slab 0) (s' : r ∈ i.plate.slab 0)
    (u : High p.T (r - q)) :
    High p.T ((sk).wake (b.ledger v) r - (sk).wake (b.ledger v) q) := by
  have g : Price 0 (canopy ^ 40) := by zprice [canopy_exact]
  have m := (Cart.high_size.mpr u).mul_price g
  rw [add_zero] at m
  rw [← Cart.high_size]
  apply m.of_abs_le
  rw [abs_of_nonneg (Cart.size_nonneg _)]
  exact ((h.toMonth.fleet e).toArmada.wake_lip s s' _).trans (le_abs_self _)

lemma swing {y θ φ} (g : p.Surge rim x y θ φ) (t) (ht : t ∈ Icc (0:K) 1) :
    High p.T (pass b.nom (start (guides)) duration t y -
      Drizzle.blow θ φ (pass b.nom (start (guides)) duration t x)) := by
  rw [h.pass_eq, h.pass_eq]
  have s := (h.prefix_berth (.refl ..) (Keel.reel _ t ht)).interior
  have r := (h.prefix_berth (g.run h.climate.valid) (Keel.reel _ t ht)).interior
  refine High.sub_trans (h.wake_high ?_ r ?_) (h.gust_shift g.dv g.whiff s)
  · exact s
  · have j := surge_location h.date.spin_pos.ne' g
    rw [high_pi_iff]
    apply atFour
    · exact j.apply 0
    · exact j.apply 1
    · exact j.apply 2
    · change High _ (loc y 3 * t - loc x 3 * t)
      rw [← sub_mul]
      exact ((j.apply 3).mul_price (show Price 0 t by zprice +sign [ht.1, ht.2])).mono (by simp)

lemma fresh [Drizzle.Theory] (r : ∃ C : ℝ, ballast = K.real C) {y} (hy : y ∈ patch) :
    Drizzle.Fresh p.T (b.nom y.1) (start (guides) y) (duration y) := by
  have a := h.toMonth.berth e (h.within hy) y.1
  have t := a.fresh r (h.spin_price.low.mono h.climate.pay)
  rw [Keel.seed, h.label] at t
  exact t

/-! ## Weather paid -/

variable [LensTheory] [CalTheory]
variable (g : Grain.p ≤ limit) (s : Spindle K)
include g

local notation "lan" => fun v => Keel.half (stick i b.toTicket e) (b.ledger v) s

lemma rich {y} (hy : y ∈ patch) :
    Keel.Lustre ((lan) y.1).shot ((guides) y.1) y.2 := by
  have a := (h.toMonth.berth e (h.within hy) y.1).lustre g s
  rwa [h.label] at a

lemma richer {y u} (hy : y ∈ patch) (hu : u ∈ uIcc 0 y.2.2) :
    Keel.Lustre ((lan) y.1).shot ((guides) y.1) (y.2.1, u) := by
  have a := (h.prefix_berth hy hu).lustre g s
  rwa [Keel.label_pause, h.label] at a

lemma ablaze [Drizzle.Theory] (r : ∃ C : ℝ, ballast = K.real C) :
    Ablaze p rim (lan) x where
  flies := {
    valid := h.climate.valid
    fresh := h.fresh r
    mist := h.mist
    swing := h.swing
    q := fun _ a m => (h.launch a m).1
    lead := fun _ a m => (h.launch a m).2
    j := fun _ a m => (h.sings a m).j
    pos_b := fun _ hy => (h.rich g s hy).pos_b
    pos_delta := fun _ hy => (h.rich g s hy).pos_delta
    det := ⟨0, fun _ hy => (h.rich g s hy).det⟩
    b := ⟨0, fun _ hy => (h.rich g s hy).b⟩
    delta := ⟨0, fun _ hy => (h.rich g s hy).delta⟩ }
  silk := h.silk
  spry := {
    screen := fun _ hy _ hu => (h.richer g s hy hu).screen
    inv := fun _ hy _ hu => (h.richer g s hy hu).inv
    ds := fun _ hy _ hu => (h.richer g s hy hu).ds
    q := .const _
    p := .const _
    opt := ⟨0, fun _ hy => (h.rich g s hy).opt⟩
    core := ⟨0, fun _ hy => (h.rich g s hy).core⟩
    charge := ⟨0, fun _ hy => (h.rich g s hy).charge⟩
    rate := ⟨0, fun _ hy => (h.rich g s hy).rate⟩
    ratio := fun _ hy => (h.rich g s hy).ratio }

end Glaze

variable [GenericTheory] [IntegrationTheory] [ArcTheory] [ElemTheory]
variable [AxK.Theory] [Geod.Theory] [LensTheory] [CalTheory] [Drizzle.Theory]

theorem Month.wax {dw : ℝ} {μ : K} {i : Stick} {b : Brochure} {w : ℝ}
    (h : Month dw μ i b w) (g : Grain.p ≤ limit) (r : ∃ C : ℝ, ballast = K.real C)
    {p} (climate : Climate dw μ b p) :
    AblazeOn i b p := by
  intro e v q hq
  have a : Glaze dw μ i b w p e (v, enc b.hall.s e q) :=
    ⟨h, by rw [Aeon.Heated, h.toSeason.decode]; exact hq, climate⟩
  rw [h.date.bulb]
  exact a.ablaze g _ r

end

section

open DSL Ultra ZoomCalc
open Silo Stave Stage
open scoped ZoomCalc.Fast
open Geod

attribute [local instance] tube

/-! ## Applying the estimates -/

variable [Request] [Design] [Forecast] [Block]

section
variable [Zoom] [Desk] [Calendar]

lemma slow [Bell] : Calendar.slow ≤ 1 := by
  have h [UIdx] : Bell.slow ≤ 1 :=
    Bell.slow_bounds.2.trans (Real.rpow_le_one m_pos.le m_lt_one.le (by norm_num))
  exact Calendar.read_slow.le Reads.one (.of_forall (fun [_] => @h Calendar.world))

lemma season_spin :
    season.s = season_mh ^ 1000 / K.sqrt (Calendar.scale ^ s 300) := by
  have g : Calendar.scale ^ s 300 = season.pow T.εVal ^ 2 := by
    rw [← season.nat, season.pow_nat]
    congr 1
    rw [T.εVal, Nat.cast_ofNat, div_mul_cancel₀ _ (by norm_num)]
  rw [season.mh_pow, g, K.sqrt_sq (season.pos _).le, eq_div_iff (season.pos _).ne']
  change season.pow (T.hVal - T.εVal) * _ = _
  rw [← season.add, sub_add_cancel]

end

variable [Aperture] [Vista] [Bell] [T.Ridge] [T.Glide.Loop] [T.Glide.Cap] [T.Bridge.Outlook]
variable [Grain] [Rider] [Margin] [RoundTheory] [Province.Trust] [Forecast.Ready]
variable [GenericTheory] [IntegrationTheory] [ArcTheory] [ElemTheory]
variable [AxK.Theory] [Geod.Theory] [LensTheory] [CalTheory] [Drizzle.Theory]
variable [TransferTheory] [FilterTheory] [Porch.Theory]

/-- All the geometry tests and both weather tests. -/
theorem voucher [AlmanacTables] [Zoom] [Desk] [Calendar]
    {p : Province} (hp : p.OK) (i : Stick) (ready : i.plate.Ready)
    (g : Grain.p ≤ limit)
    (f : Arch.Probe.Flare p.hall.d canopy) (load : K.real roundC ≤ canopy) :
    Tests p i ∧ Weather p i := by
  have d := hp.depot
  let : Lake := {
    scale := p.hall.d
    drop := season_mh
    ballast := K.real roundC
    controls := {
      small := ⟨d.toPantry.d_pos, d.d_small.trans (by norm_num)⟩
      pos := season.pos _
      eqn := by rw [d.d_eq, season.mh_pow, ← season.nat] }
    limit := f
    load := ⟨by simpa using K.real_strictMono.monotone roundC_lower, load⟩ }
  have ballast : ∃ C : ℝ, Lake.ballast = K.real C := ⟨roundC, rfl⟩
  have month {a : Stagebill} (h : a.OK p) :
      Month Calendar.dw Calendar.slow i a.b (cost a) := by
    have b := Aeon.season hp h
    have e : p.hall.d ^ s 649 ≤ tide 646 := by
      change Lake.scale ^ s 649 ≤ tide 646
      dip
    have around (v t z) :
        Round.Profile Lake.drop a.b.hall.s (tide 295) (pull t z (a.b.ledger v)).nom := by
      rw [h.hall]
      exact d.round_pull h.taut v z t
    have atSea {g} : Round.Profile Lake.drop a.b.hall.s (tide 295) g →
        Round.Service Lake.ballast Lake.drop a.b.hall.s (tide 295) g := by
      rw [h.hall]
      exact d.service
    have profile (v) : Round.Profile Lake.drop a.b.hall.s (tide 295) (a.b.nom v) := by
      rw [h.hall]
      exact d.round h.taut v
    exact {
      toSeason := b
      ready := ready
      date := date hp.conditions _ h
      scale_eq := by rw [h.hall]; rfl
      mass := by
        change a.b.hall.m = p.hall.d ^ s 800
        rw [h.hall, d.d_eq, d.m_eq]
        rfl
      wind := by
        change _ = season_mh ^ _ / K.sqrt (p.hall.d ^ s 300)
        rw [h.hall, d.d_eq, d.s_eq, season_spin]
      slow := slow
      lower := le_add_of_nonneg_right h.nonneg
      upper := by
        unfold cost
        change _ ≤ a.b.slip.x * c 100
        eprice [b.card.x_base, b.dw_nn, h.width]
      profile := profile
      service v := atSea (profile v)
      around _ := ⟨around, fun v t z => atSea (around v t z)⟩
      metric := Keel.relax h.taut.width (le_add_of_nonneg_left (by eprice [b.dw_nn]))
      coarse v x j hj := d.coarse h.taut v x j (by omega)
      symm := h.taut.symm
      jet := by
        rintro v u t z δ (rfl|⟨dv, dt, dz, s⟩)
        · rw [mul_one]
          exact weaker (d.jet_pull h.taut h.taut v u z t) e
        · exact weaker (d.jet_roll h.taut dv dz dt s)
            (mul_le_mul_of_nonneg_right e ((abs_nonneg _).trans dv)) }
  refine ⟨{
    glows h := (month h).glows
    lit h _ a := (month h).lit g a.1 a.2.1 a.2.2
    chimes h _ := (month h).date.chimes
    abides := ?_
    focused h := (month h).focused }, {
    sunbeam h t := (month h).wax g ballast (Month.sun (month h).toSeason t)
    daybreak := ?_ }⟩
  · intro e h
    by_cases ep : e.pair
    · obtain ⟨y, z, c⟩ := h.pair ep
      have a := h.y
      have b := h.z
      change Event .. at a b
      rw [y] at a
      rw [z] at b
      refine (month h.y).abides (month h.z) ?_ c (d.jet_change a b c)
      have := hp.compact
      rw [a.edition.slip]
      intro age
      rw [Calendar.x_eq Calendar.today (by rw [age]; decide), hp.main, age]
      simp
    · rw [h.solo (by simpa using ep)]
      constructor <;> intro e v q _ <;> rw [sub_self] <;> exact Price.zero
  · intro a h t
    apply (month h).wax g ballast
    have d := (month h).toSeason
    rw [t.dw] at d ⊢
    exact Month.morning d t.blank t.dawn

/-! ## Asking for the grain scale; paying the contract -/

@[instance_reducible] def request : RequestScale :=
  ⟨limit, limit_pos⟩

attribute [local instance] request
variable [RequestScale.Ready] [Shelf]

theorem honor [AlmanacTables] [Zoom] [Desk] [Calendar] {p : Province} (hp : p.OK)
    (i : Stick) (ready : i.plate.Ready) : Tests p i ∧ Weather p i := by
  have n : canopy = K.real (1 / Grain.p) := by rw [one_div, map_inv₀]; rfl
  refine voucher hp i ready RequestScale.Ready.ok.le ?_
    (by rw [n]; exact K.real_strictMono.monotone Shelf.round)
  constructor
  · rw [n]
    have g : (10:ℝ)^400 ≤ 1 / Grain.p :=
      le_trans (pow_le_pow_right₀ (by norm_num) (by decide : 400 ≤ 4096))
        ((le_div_comm₀ (by positivity) Grain.pos).mpr Shelf.p)
    simpa only [map_pow, map_ofNat] using K.real_strictMono.monotone g
  · have hd := hp.depot.toPantry.d_pos
    have b : Grain.p ≤ 1 := Grain.tiny.trans (by norm_num)
    have c : Margin.ceiling ≤ Grain.p :=
      Shelf.ceiling.trans (pow_le_of_le_one Grain.pos.le b (by positivity))
    calc canopy
      _ ≤ p.hall.d⁻¹ :=
        inv_anti₀ hd (hp.margin.trans (K.real_strictMono.monotone c))
      _ ≤ _ := le_self_pow₀ ((one_le_inv₀ hd).mpr (hp.depot.d_small.trans (by norm_num))) (by decide)

theorem paid : PaidLantern where
  ok hp i h := (honor hp i h).1
  wax hp i h := (honor hp i h).2

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Ext.Relay.Bridge.Lantern.request
  SmoothBranching.ADS.Ext.Relay.Bridge.Lantern.paid

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge.Lantern
