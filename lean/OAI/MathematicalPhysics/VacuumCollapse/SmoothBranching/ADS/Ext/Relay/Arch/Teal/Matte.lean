module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Arch.Teal.Shape
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Arch.Jacket
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wallet.FacetHail
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Zinc.Sidewall
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.FacetAlchemy

/-!
# The arch strategy

Here we define what the arch sleeves do on a coupon (plans for
`Zinc`). Recall that a coupon describes one year or a pair of
successive years; we want all the sleeves to satisfy local tests
ensuring the aggregate movement properties.

We verify the local contact inequalities, including joint strict
crossing tests against other arch copies and against the cap layer
(rim). We'll still need to actually apply this, using in particular
geometry and the optical constructions `Green` at the coupon prices.
The assumptions here are collected in `Backdrop`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Arch.Teal

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped KArith
open Ultra Set ZoomCalc AxK Geod DSL
open Stage Silo Zinc
open ZoomCalc.Cart (size)
open scoped Matrix ZoomCalc.Fast

variable [Request] [Design] [Forecast] [Block] [Zoom]

open Room (Pin)

/-! ## Contact tests -/

section Plan

/-! ### Plan -/

section
variable (c : Coupon)

/-- Recover the persistent setting from the first brochure. -/
def province : Province where
  venue := (shadowCard c.y.print).venue
  hall := c.y.hall

def table : Forge K := base (province c)

/-- Recess width. -/
def fee (d : Bool) := (c.day d).slip.width.deep

/-- Clearance. -/
def stamp (i : Beam) (d : Bool) (x : Pin) :=
  (table c).dust i ((c.day d).nom x.1) x.2

def answer (i : Beam) (x : Pin) : Reply where
  D := stamp c i
  E d _ := fee c d
  test := {τ | ∃ d a n, (table c).reads i ((c.day d).nom x.1) x.2 a ∧
    Course (table c) i x.2 a τ n}
  tag := none

/-- The walks that get support: moving at pace n away from
the hinge on that day's chart line. -/
structure Stroke (i : Beam) (w : Walk) (l : Launch K) (t n : K) : Prop where
  low : 30 * fee c w.day ≤ (table c).border i (l 2)
  high : w.swing → 43 * fee c w.day ≤ (table c).border i (l 2)
  board {u} : u ∈ w.span → t + u*n ∈ (table c).board
  sense {u} : u ∈ w.span → Sense i (t + u*n) n
  line {u} : u ∈ w.span →
    w.run =ᶠ[nhdsZ u] fun s =>
      (table c).lineAt i ((c.day w.day).nom w.v) (l, t + s*n)

def plan (i : Beam) : Plan where
  solid q := margin (table c) ≤ stamp c i false q.x
  flag d x := 43 * fee c d ≤ stamp c i d x
  reply q := answer c i q.x
  onFoot w := ∃ l t n, Stroke c i w l t n

end

def token (i : Beam) : Token := ⟨.arc, i.num⟩

@[instance_reducible]
def arcIron : ArcIron where
  plan c n := plan c (beam n)

class Scheme [Iron] : Prop where
  eq [Zoom] (c : Coupon) (i : Beam) : Iron.get c (token i) = plan c i

omit [Zoom] in
theorem scheme [RimIron] [FlyIron] [BridgeIron] [MateIron] [WallIron] [PoleIron]
    [Iron] [@IronCast _ _ _ _ _ arcIron _ _ _ _ _] : Scheme := by
  let := arcIron
  constructor
  intro _ c i
  exact (IronCast.arc c i.num).trans (congrArg (plan c) (beam_num i))

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Ext.Relay.Arch.Teal.arcIron
  SmoothBranching.ADS.Ext.Relay.Arch.Teal.scheme

/-! ### Geometry on the coupon -/

/-- Geometry and stamp assumptions we'll use, in particular in
showing that clearance generates a well-behaved exposure score.
Later we get them from validity of the whole ensemble. -/
structure Exhibit (c : Coupon) extends Frame (table c) where
  card (d) : shadowCard (c.day d).print = ⟨c.y.hall, (c.day d).slip.toAlmanac, (province c).venue⟩
  cycle (d) : (table c).Cycle C E (c.day d).nom
  meets {i g x a} : Pose toFrame i g x a →
    (table c).Meets c.y.hall i (a.1 2) a.2 x
  place {i g x a} : Pose toFrame i g x a → Place (province c) i x
  folds (i x) : (table c).folds i x = (sign i * lat x, c.y.hall.R x)
  stamp_lifts (i d) : Lifts (stamp c i d)
  stamp_hol (i d x) : HolAt (stamp c i d) x
  price (d) : fee c d ∈ Ioc 0 ((table c).d ^ s 639)
  solo : c.pair = false → c.day true = c.day false
  shrink : c.pair → High 0 (fee c true / fee c false)
  drift (i x) : High 0 ((stamp c i true x - stamp c i false x) / fee c false)

namespace Exhibit
variable {c : Coupon} (H : Exhibit c)
include H

theorem season (d v) : (table c).Season H.C H.E ((c.day d).nom v) :=
  (H.cycle d).at_each v

/-- Read at a pin, accounting for metric choice. -/
abbrev Read (i : Beam) (d : Bool) (x : Pin) (a : Coord K) :=
  Pose H.toFrame i ((c.day d).nom x.1) x.2 a

variable {i : Beam} {d : Bool} {x : Pin}

theorem read_stamp (h : -(table c).w ≤ stamp c i d x) :
    ∃ a, H.Read i d x a :=
  H.pose (H.season ..) h

theorem near_stamp (i : Beam) (d e : Bool) {x y : Pin}
    (h : size (x.2 - y.2) ≤ (table c).d ^ s 650) :
    |stamp c i d x - stamp c i e y| ≤ (table c).d ^ s 646 :=
  (H.tickets.shift (H.season ..) (H.season ..)).near h

/-! ### Differentiation in space(-time)

The ingredient `D` for the reply is the stamp and `E` is constant,
so all slopes (at all heights) can be tested just on clearance.
-/

section
variable [ArcTheory]

theorem hol_dust (i : Beam) (d : Bool) (x : Pin) :
    HolAt ((table c).dust i ((c.day d).nom x.1)) x.2 :=
  (H.stamp_hol i d (x.1, x.2)).comp (.pair (.const _) .id)

theorem stamp_dif (i : Beam) (d : Bool) (x : Pin) (τ : K4) :
    difZ (stamp c i d) x (0, τ) =
      difZ ((table c).dust i ((c.day d).nom x.1)) x.2 τ :=
  (((HasDifZ.const (x := x.2) (v := τ) x.1).pair .id).comp (H.stamp_hol i d x)).difZ.symm

theorem slope (i d y α x τ) :
    (answer c i y).slope d α x τ =
      difZ ((table c).dust i ((c.day d).nom x.1)) x.2 τ := by
  rw [← H.stamp_dif]
  have h := ((H.stamp_hol i d x).hasDifZ (0, τ)).sub (.const (α * fee c d))
  exact h.difZ.trans (sub_zero _)

end

end Exhibit

/-! ### Stamp to score -/

section
omit [Request] [Design] [Forecast] [Block]

theorem score_mem (e z : K) : score e z ∈ Icc (-70) 30 :=
  ⟨le_min (by karith) (le_max_left ..), min_le_left ..⟩

theorem le_score {e z t : K} (he : 0 < e) (hl : -70 < t) (hu : t ≤ 30) :
    t ≤ score e z ↔ (50+t) * e ≤ z := by
  rw [score, le_min_iff, and_iff_right hu, le_max_iff, or_iff_right hl.not_ge,
    le_sub_iff_add_le, le_div_iff₀ he, add_comm t]

theorem score_le {e z t : K} (he : 0 < e) (hl : -70 ≤ t) (hu : t < 30) :
    score e z ≤ t ↔ z ≤ (50+t) * e := by
  rw [score, min_le_iff, or_iff_right hu.not_ge, max_le_iff, and_iff_right hl,
    sub_le_iff_le_add, div_le_iff₀ he, add_comm t]

theorem score_high {e z w : K} {r : ℝ} (he : 0 < e) (h : High r ((z - w) / e)) :
    High r (score e z - score e w) := by
  refine h.of_abs_le ?_
  rw [abs_div, abs_of_pos he]
  exact score_diff _ _ he

end

section Sleeve
variable [PiecerAll] [Fit]

omit [Zoom] in
theorem token_valid (i : Beam) : (token i).Valid := by
  change i.num ∈ (Piecer.piece .arc).slots
  rw [Fit.slots]
  exact i.slot

omit [Zoom] in
theorem token_of {X : Zinc.Token} (hr : X.role = .arc) (h : X.Valid) :
    ∃ i, X = token i := by
  obtain ⟨r, n⟩ := X
  change r = .arc at hr
  subst r
  change n ∈ (Piecer.piece .arc).slots at h
  rw [Fit.slots] at h
  exact ⟨beam n, congrArg (Zinc.Token.mk .arc) (num_beam h).symm⟩

namespace Exhibit
variable {c : Coupon} (H : Exhibit c)
include H

theorem sleeve_eq (i : Beam) (d v) :
    Zinc.sleeve c (token i) d v = Arch.sleeve (fee c d) (fun x => stamp c i d (v, x)) := by
  exact (Arch.sleeve_eq (p := province c) (H.card d) i.num v).trans
    (by rw [beam_num]; rfl)

theorem value_eq (i : Beam) (d w x) :
    value c (token i) d w x = score (fee c d) (stamp c i d x) := by
  rw [value, H.sleeve_eq]
  rfl

theorem le_value {t : K} {i : Beam} {d w x} (hl : -70 < t) (hu : t ≤ 30) :
    t ≤ value c (token i) d w x ↔ (50+t) * fee c d ≤ stamp c i d x := by
  rw [H.value_eq, le_score (H.price d).1 hl hu]

theorem value_le {t : K} {i : Beam} {d w x} (hl : -70 ≤ t) (hu : t < 30) :
    value c (token i) d w x ≤ t ↔ stamp c i d x ≤ (50+t) * fee c d := by
  rw [H.value_eq, score_le (H.price d).1 hl hu]

theorem value_lifts (i : Beam) (d w) : Lifts (value c (token i) d w) := by
  rw [funext (H.value_eq i d w)]
  exact (LiftsOn.const _).min ((LiftsOn.const _).max
    (((H.stamp_lifts i d).div (.const _) (fun _ _ => (H.price d).1.ne')).sub (.const _)))

theorem current [Grain] [Peaks] (i : Beam) (q) :
    Current c (token i) q (answer c i q.x) where
  pos d _ _ := (H.price d).1
  value d w _ _ _ := Filter.Eventually.of_forall fun x => by
    rw [H.value_eq]
    cases w <;> rfl
  depth_lift d := (H.stamp_lifts i d).mono (subset_univ _)
  retreat_lift _ := LiftsOn.const _
  depth d _ _ := H.stamp_hol i d _
  retreat _ _ _ := HolAt.const _
  shrink hp _ := H.shrink hp
  drift _ _ := H.drift i _
  solo hp := by
    change stamp c i true = stamp c i false ∧ (fun _ : Pin => fee c true) =
      (fun _ => fee c false)
    unfold stamp fee
    rw [H.solo hp]
    exact ⟨rfl, rfl⟩

end Exhibit
end Sleeve

/-! ### The plan under the assembled strategies -/

variable {c : Coupon} {i : Beam}

section
variable [Iron] [Scheme]

theorem solid_iff {q} :
    (Iron.get c (token i)).solid q ↔ margin (table c) ≤ stamp c i false q.x := by
  rw [Scheme.eq]; rfl

theorem flag_iff {d x} :
    (Iron.get c (token i)).flag d x ↔ 43 * fee c d ≤ stamp c i d x := by
  rw [Scheme.eq]; rfl

theorem reply_eq (c : Coupon) (i : Beam) (q) :
    reply c (token i) q = answer c i q.x := by
  rw [reply, Scheme.eq]; rfl

theorem walk_iff {w} :
    (Iron.get c (token i)).onFoot w ↔ ∃ l t n, Stroke c i w l t n := by
  rw [Scheme.eq]; rfl

end

/-! ### Along walks

In the part of the sleeve in use, dust is just border. Hence the
score is fixed along a walk, and even the first-day score along
a second-day walk is effectively fixed.
-/

theorem Exhibit.line_lifts (H : Exhibit c) (i : Beam) (d v) :
    LiftsOn ((table c).lineAt i ((c.day d).nom v)) {a | (table c).runs a} := by
  exact (((H.usable i.copy i.south).lifts (H.cycle d)).fst.comp
    ((LiftsOn.const v).pair .id) (fun _ h => h))

namespace Stroke
variable {w : Walk} {l : Launch K} {t n : K}
variable (P : Stroke c i w l t n) (H : Exhibit c)
include P H

theorem border : 0 < (table c).border i (l 2) :=
  lt_of_lt_of_le (by karith [(H.price w.day).1]) P.low

theorem read {u} (hu : u ∈ w.span) :
    H.Read i w.day (w.trace u) (l, t+u*n) :=
  ⟨H.season .., H.tiny.runs (P.border H) (P.board hu),
    (of_eventually_nhdsZ (P.line hu)).symm⟩

theorem stamp_eq {u} (hu : u ∈ w.span) :
    stamp c i w.day (w.trace u) = (table c).border i (l 2) :=
  (P.read H hu).dust_eq (P.board hu) (.inr ((neg_nonpos.mpr H.strung.w_pos.le).trans (P.border H).le))

theorem lifts : LiftsOn w.run w.span :=
  ((H.line_lifts i w.day w.v).comp
    ((LiftsOn.const l).pair ((LiftsOn.const t).add (.mul .id (.const n))))
    (fun _ hu => (P.read H hu).runs)).congr
      (fun _ hu => (of_eventually_nhdsZ (P.line hu)).symm)

section
variable [ArcTheory]

theorem hol {u} (hu : u ∈ w.span) : HolAt w.run u :=
  ((P.read H hu).hol.comp (f := fun s => (l, t+s*n))
    ((HolAt.const l).pair ((HolAt.const t).add (.mul .id (.const n))))).congr (P.line hu).symm

theorem velocity {u} (hu : u ∈ w.span) :
    w.velocity u = n • (table c).lineVelAt i ((c.day w.day).nom w.v) (l, t+u*n) := by
  have h : HasDifZ (fun s => (l, t+s*n)) u 1 (n • ((0, 1) : Coord K)) :=
    ((HasDifZ.const l).pair
      ((HasDifZ.const t).add (.mul .id (.const n)))).congr_value
        (by simp)
  have q := P.read H hu
  have d := ((h.comp q.hol).congr (P.line hu).symm).difZ
  rwa [q.hol.difZ_dir_smul, q.velocity] at d

variable [GenericTheory]

theorem course {u} (hu : u ∈ w.span) :
    Course (table c) i (w.run u) (l, t+u*n) (w.velocity u) n := by
  rw [P.velocity H hu]
  exact (P.read H hu).course (P.sense hu)

end

variable [ArcTheory] [GenericTheory] [Grain] [Peaks] [PiecerAll]
variable [Fit] [Iron] [Scheme]

theorem walks : Walks c (token i) w where
  regular := P.lifts H
  hol := P.hol H
  flag {_} swing hu := by rw [flag_iff, P.stamp_eq H hu]; exact P.high swing
  scan {_ _} on := by
    refine ⟨_, .inl rfl, w.day, .inl ⟨false, by simp, ?_⟩⟩
    rw [on.pos, H.le_value (by karith) (by karith), P.stamp_eq H on.time]
    exact le_trans (by karith [(H.price w.day).1]) P.low
  tangent {_ _} on := by
    refine ⟨1, zero_lt_one, fun _ => rfl, ?_⟩
    rw [one_smul, reply_eq, on.pos]
    exact ⟨w.day, _, n, (P.read H on.time).reads, P.course H on.time⟩
  wafer := by
    refine ⟨score (fee c false) ((table c).border i (l 2)), fun {q u} on => ?_⟩
    rw [on.pos, H.value_eq, ← P.stamp_eq H on.time]
    cases eq : w.day with
    | false =>
      rw [sub_self]
      exact High.zero
    | true =>
      rw [← neg_sub]
      exact (score_high (H.price _).1 (H.drift i _)).neg

end Stroke

/-! ### Recognizing exposures -/

/-- Wet, at sufficiently high annulus level for the cap penetration test. -/
def Splash (c : Coupon) (x : K4) :=
  Rim.Wet c.y.hall x ∧ c.y.hall.d ^ s 611 ≤ c.y.hall.level x

theorem Exhibit.time_of_dry (H : Exhibit c) {d x a} (P : H.Read i d x a)
    (dry : ¬ Splash c x.2) : a.2 ∈ Green.card (table c) 1 := by
  have m := H.meets P
  have t := mt m.wet (fun wet => dry ⟨wet, m.level⟩)
  push Not at t
  rw [Green.card, one_mul]
  exact ⟨t.1.le, t.2.le⟩

/-! ### Location

These beams are well away from the cut and the poles; we need
this for the contact tests as well as placing the sleeves for
the path uses.
-/

omit [Request] [Design] [Forecast] [Block] in
theorem lat_eq {x : K4} (h : 2 ≤ srad x) : lat x = Zinc.lat x := by
  rw [Zinc.lat, max_eq_right (show 2 ≤ Hall.radius x from h)]
  rfl

section
variable [Grain]
omit [Request] [Design] [Forecast] [Block]

theorem grain : Zinc.p ∈ Ioc (0:K) 0.001 := by
  have b := K.real_strictMono.monotone
    (Grain.tiny.trans (by karith : _ ≤ (1:ℝ)/1000))
  rw [map_div₀, map_one, map_ofNat] at b
  exact ⟨by simpa only [map_zero] using K.real_strictMono Grain.pos, b.trans (by karith)⟩

variable [Peaks]

theorem peakK_bound (z : K) : 0.1 ≤ Peaks.peakK z := by
  have b : (1:ℝ)/10 ≤ 0.116 + 0.46 * Grain.ep := by karith [Grain.ep_pos]
  have e := K.real_strictMono.monotone b
  rw [map_div₀, map_one, map_ofNat] at e
  exact le_trans (by karith) (le_trans e (le_max_right ..))

private theorem peak_bound (x : K4) : 0.1 ≤ peak x := peakK_bound _

end

namespace Exhibit
variable (H : Exhibit c)
include H
variable {d : Bool} {x : Pin} {a : Coord K}

/-- Readability from a not-too-low value. -/
theorem read_value [PiecerAll] [Fit] [Iron] [Scheme] {w}
    (lit : -60 ≤ value c (token i) d w x ∨ (Iron.get c (token i)).flag d x) :
    ∃ a, H.Read i d x a := by
  rw [H.le_value (by karith) (by karith), flag_iff] at lit
  apply H.read_stamp
  rcases lit with h | h <;> exact le_trans (by teal H.toFrame [H.price d]) h

theorem level (P : H.Read i d x a) :
    (table c).d ^ s 611 ≤ c.y.hall.level x.2 := (H.meets P).level

theorem floor (P : H.Read i d x a) :
    c.y.hall.floor x.2 ≤ 0 :=
  max_le (show |srad x.2 - 3| * 4 - 1 ≤ 0 by karith [P.radius])
    ((H.meets P).off.trans (by karith))

theorem R_band (P : H.Read i d x a) :
    c.y.hall.R x.2 ∈ Icc 0.004 0.051 := (H.place P).R

theorem region (P : H.Read i d x a) : Role.arc.region c.y.hall x.2 :=
  ⟨(show 2 * (table c).d ^ s 612 < c.y.hall.level x.2 from
      lt_of_lt_of_le (by teal H.toFrame) (H.level P)).not_ge,
    (H.R_band P).2.trans (by karith)⟩

theorem axial_bound (P : H.Read i d x a) : |x.2 3| ≤ 2.996 := by
  have r : srad x.2 ≠ 0 := (show 0 < srad x.2 by teal H.toFrame [P.radius]).ne'
  have e : lat x.2 * srad x.2 = x.2 3 := div_mul_cancel₀ _ r
  rw [← e, abs_mul]
  have b := (H.place P).lat
  change |((table c).folds i x.2).1| ≤ _ at b
  rw [H.folds] at b
  dsimp only at b
  rw [abs_mul, abs_sign, one_mul] at b
  teal H.toFrame [b, P.radius]

variable [Grain] [Peaks]

private theorem clearance {y : K4} (n : |y 3| ≤ 2.997)
    (r : c.y.hall.R y ∈ Icc 0 0.06) :
    1 ≤ Zinc.u y ∧ ¬ Zinc.crown c.y.hall y := by
  have ry : 3 ≤ srad y := by
    have b : 0 ≤ (srad y - 3) / (table c).S := r.1
    rwa [le_div_iff₀ (by teal H.toFrame [H.scale_S]), zero_mul, sub_nonneg] at b
  have e : Zinc.lat y = y 3 / srad y := (lat_eq (le_trans (by karith) ry)).symm
  have off : 0.001 ≤ 1 - Zinc.lat y ^ 2 := by rw [e]; teal H.toFrame [n, ry]
  constructor
  · have a : Room.Zones.ray y 3 = Zinc.lat y := by rw [e, div_eq_inv_mul]; rfl
    rw [Zinc.u, a, le_div_iff₀ grain.1]
    apply le_of_sq_le_sq _ (K.sqrt_nonneg _)
    rw [K.sq_sqrt (by karith [off])]
    exact le_trans (by teal H.toFrame [grain]) off
  · have cut : peak y - Zinc.p ^ 30 = Zinc.cut y := by
      unfold Zinc.cut Zinc.shape
      dsimp only
      rw [min_eq_left, max_eq_right zero_le_one, sub_self, mul_zero, mul_one, zero_add]
      · rfl
      · rw [le_div_iff₀ (by karith), le_sub_iff_add_le, le_div_iff₀ (pow_pos grain.1 _)]
        exact le_trans (by teal H.toFrame [grain]) off
    apply not_le.mpr
    rw [← cut]
    change _ < _ - 2 * (table c).d ^ s 272
    have g30 : Zinc.p ^ 30 ≤ Zinc.p := pow_le_of_le_one grain.1.le
      (grain.2.trans (by karith)) (by decide)
    teal H.toFrame [r, g30.trans grain.2, peak_bound y]

/-- Thus no high query sees us, even in the nudge zone. -/
theorem low [GenericTheory] {q} (domain : Domain c q) (P : H.Read i d x a)
    (nudge : size (Hall.spatialPart (x.2 - q.x.2)) ≤ (table c).d ^ s 255)
    (rad : |c.y.hall.R x.2 - c.y.hall.R q.x.2| ≤ (table c).d ^ s 255) :
    q.high = false := by
  rw [abs_sub_comm] at rad
  have n : |q.x.2 3 - x.2 3| ≤ (table c).d ^ s 255 := by
    rw [abs_sub_comm]
    exact (BigZ.abs_apply_le_size (Hall.spatialPart (x.2 - q.x.2)) 2).trans nudge
  obtain ⟨axis, cut⟩ := H.clearance (y := q.x.2)
    (by teal H.toFrame [n, H.axial_bound P]) (by teal H.toFrame [rad, H.R_band P])
  apply Bool.eq_false_iff.mpr
  intro hi
  rcases domain.high hi with top | ⟨_, _, pole⟩
  · exact cut top.2
  · karith [axis, pole]

theorem below (P : H.Read i d x a) :
    c.y.hall.R x.2 < peak x.2 - (table c).d ^ s 262 := by
  teal H.toFrame [H.R_band P, peak_bound x.2]

variable [PiecerAll] [Fit] [Iron] [Scheme]

theorem located (i : Beam) : Located c (token i) := by
  intro d w x lit
  obtain ⟨_, P⟩ := H.read_value lit
  constructor
  · teal H.toFrame [H.R_band P]
  · exact (H.meets P).off.trans (by karith)
  · intro _
    change _ < _ + (table c).d ^ s 271.7
    teal H.toFrame [H.R_band P, peak_bound x.2]
  · exact fun _ => (H.R_band P).2.trans_lt (by karith)

theorem hail : Wallet.Hail c .arc := by
  intro X role valid
  obtain ⟨i, rfl⟩ := token_of role valid
  constructor
  · rintro x ⟨d, lit⟩
    obtain ⟨_, P⟩ := H.read_value lit.symm
    exact lt_of_lt_of_le (by karith) (H.clearance
      ((H.axial_bound P).trans (by karith)) (by teal H.toFrame [H.R_band P])).1
  · rintro x ⟨d, lit⟩
    obtain ⟨_, P⟩ := H.read_value lit.symm
    exact H.below P

end Exhibit

/-! ### Exposure in the presence of the cap layer -/

variable [Grain] [Peaks] [PiecerAll] [Iron]

/-- Also supplied: the preceding cap layer. -/
structure Backdrop (c : Coupon) extends Exhibit c where
  spray : Rim.Spray c
  diam (d) : 0.6 * (c.day d).slip.dial.Hdiam ≤ (table c).d^s 611

namespace Backdrop
variable (H : Backdrop c)
include H

/-- The cap acquires our end region, well inside its exposure. -/
theorem bury (e : Bool) {x : Pin} (w : Splash c x.2) :
    ∃ X : Zinc.Token, X.role = .rim ∧ X.Valid ∧ (∀ b, 19 ≤ value c X e b x) ∧
      ∀ q, q.x = x → (Iron.get c X).solid q :=
  H.spray.wet e x w.1 ((H.diam e).trans w.2)

theorem in_card {d q a} (D : Due c q (token i)) (P : H.Read i d q.x a) :
    a.2 ∈ Green.card (table c) 1 := by
  apply H.time_of_dry P
  intro wet
  obtain ⟨X, hX, v, -, bury⟩ := H.bury false (x := q.x) wet
  apply D.anchor.void v _ (bury q rfl)
  exact le_trans (by unfold Zinc.Token.rank; rw [hX]; exact (by decide : (3 : ℤ) ≤ 5)) D.rank

variable [Fit] [Scheme]

private theorem scan {q} (D : Due c q (token i)) :
    ∃ x ∈ nudge c.y.hall q, ∃ d,
      -((table c).d ^ s 638) ≤ stamp c i d x := by
  obtain ⟨x, hx, d, sc⟩ := D.scan
  refine ⟨x, hx, d, ?_⟩
  rcases sc with ⟨w, -, h⟩ | ⟨-, p, h⟩ | h
  · rw [H.le_value (by karith) (by karith)] at h
    exact le_trans (by teal H.toFrame [H.price d]) h
  · rw [H.sleeve_eq] at h
    change 0.3 ≤ (0 : K) at h
    karith [h]
  · rw [flag_iff] at h
    exact le_trans (by teal H.toFrame [H.price d]) h

variable [GenericTheory] {q : Query}

theorem due_lower (D : Due c q (token i)) (d : Bool) :
    -((table c).d ^ s 637) ≤ stamp c i d q.x := by
  obtain ⟨x, hx, e, sx⟩ := H.scan D
  have near : size (x.2 - q.x.2) ≤ (table c).d ^ s 650 := by
    rcases hx with rfl | ⟨-, h⟩ | ⟨high, h₁, h₂⟩
    · rw [sub_self, Cart.size_zero]
      teal H.toFrame
    · exact h
    · obtain ⟨a, P⟩ := H.read_stamp (le_trans (by teal H.toFrame) sx)
      have low := H.low D.anchor.toDomain P h₁ h₂
      simp [low] at high
  teal H.toFrame [H.near_stamp i e d near, sx]

theorem due_read (D : Due c q (token i)) (d : Bool) :
    ∃ a, H.Read i d q.x a :=
  H.read_stamp (le_trans (by teal H.toFrame) (H.due_lower D d))

theorem due_low (D : Due c q (token i)) : q.high = false := by
  obtain ⟨a, P⟩ := H.due_read D false
  apply H.low D.anchor.toDomain P
  · rw [sub_self, show Hall.spatialPart (0 : K4) = 0 from rfl, Cart.size_zero]
    teal H.toFrame
  · rw [sub_self, abs_zero]
    teal H.toFrame

omit [GenericTheory] in
theorem shallow (D : Due c q (token i)) (j : Beam) (d : Bool) {y : Pin}
    (hy : y ∈ box c.y.hall q) :
    stamp c j d y ≤ 2 * margin (table c) := by
  have h : stamp c j false q.x ≤ margin (table c) :=
    le_of_not_ge (mt solid_iff.mpr (D.anchor.void (token_valid j) (show
      (token i).rank ≤ _ from D.rank)))
  teal H.toFrame [h, H.near_stamp j d false hy.2]

omit [Fit] [Scheme] in
theorem center (q) : q.x ∈ box c.y.hall q := by
  refine ⟨rfl, ?_⟩
  rw [sub_self, Cart.size_zero]
  exact show 0 ≤ (table c).d ^ s 650 by teal H.toFrame

abbrev EdgeAt (i : Beam) (d : Bool) (y : Pin) (a : Coord K) :=
  Edge H.toFrame i ((c.day d).nom y.1) y.2 a

theorem due_edge (D : Due c q (token i)) {d a} (P : H.Read i d q.x a) :
    H.EdgeAt i d q.x a :=
  ⟨P, H.card_board (H.in_card D P), abs_le.mpr
    ⟨le_trans (by teal H.toFrame) (H.due_lower D d),
      H.shallow D i d (H.center _)⟩⟩

theorem period (D : Due c q (token i)) {d a} (P : H.Read i d q.x a) :
    Period (table c) i a :=
  (H.due_edge D P).period (H.in_card D P) fun j => H.shallow D j d (H.center _)

/-- Exposed placement at the center read extends to an edge
across the box; we also record the near equality in labels. -/
theorem edge_box (D : Due c q (token i)) {d a} (P : H.Read i d q.x a)
    {y : Pin} (hy : y ∈ box c.y.hall q) :
    ∃ b, H.EdgeAt i d y b ∧ size (a-b) ≤ (table c).d ^ s 649 := by
  have h : size (y.2 - (table c).lineAt i ((c.day d).nom q.x.1) a) ≤ (table c).d ^ s 650 :=
    by rw [P.reads.2]; exact hy.2
  obtain ⟨b, Q, near⟩ := P.plain.onto (H.due_edge D P).apron (le_trans h (by teal H.toFrame))
  have close : size (a-b) ≤ (table c).d ^ s 649 := by teal H.toFrame [h, near]
  have t : |b.2 - a.2| ≤ (table c).d ^ s 649 := by
    rw [abs_sub_comm]
    exact (Cart.size_k _).symm.le.trans ((BigZ.size_snd_le (a-b)).trans close)
  have lo := H.near_stamp i d d hy.2
  refine ⟨b, ⟨⟨H.season .., by rw [hy.1]; exact Q⟩,
    H.near_board (H.in_card D P) (le_trans t (by teal H.toFrame)),
    abs_le.mpr ⟨?_, H.shallow D i d hy⟩⟩, close⟩
  change _ ≤ stamp c i d y
  teal H.toFrame [lo, H.due_lower D d]

theorem edge_over (D : Due c q (token i)) (d : Bool)
    {y : Pin} (hy : y ∈ box c.y.hall q) :
    ∃ b, H.EdgeAt i d y b := by
  obtain ⟨_, P⟩ := H.due_read D d
  obtain ⟨b, E, -⟩ := H.edge_box D P hy
  exact ⟨b, E⟩

variable [ArcTheory]

/-- One slope check suffices: it works throughout the box
and for both days. -/
theorem biting (D : Due c q (token i)) (e : Bool) {τ} (hτ : size τ ≤ 100)
    (h : margin (table c) ≤ difZ ((table c).dust i ((c.day e).nom q.x.1)) q.x.2 τ)
    (d α) {y} (hy : y ∈ box c.y.hall q) :
    bite c.y.hall ≤ (reply c (token i) q).slope d α y τ := by
  obtain ⟨a, A⟩ := H.edge_over D e (H.center _)
  obtain ⟨b, B⟩ := H.edge_over D d hy
  have lo : -3 * (table c).w ≤ -(table c).w := by teal H.toFrame
  have near := (H.tickets.shift B.season A.season).rate
    B.reads (lo.trans B.alive) B.board A.reads (lo.trans A.alive) A.board hy.2 hτ
  rw [reply_eq, H.slope]
  change (table c).d ^ s 655 ≤ _
  teal H.toFrame [near, h]

theorem corner (D : Due c q (token i)) :
    CurrentCorner c.y.hall q (reply c (token i) q) where
  lip := by
    intro d α y τ _ hy ht
    rw [reply_eq, H.slope]
    obtain ⟨_, E⟩ := H.edge_over D d hy
    change _ ≤ ((table c).d ^ s 655)⁻¹
    exact (E.slope_bound (ht.trans (by karith))).trans (by teal H.toFrame)
  trial := by
    obtain ⟨a, E⟩ := H.edge_over D false (H.center _)
    obtain ⟨τ, n, t, h, r⟩ := E.trial
    refine ⟨τ, ?_, h, fun d α _ _ hy => H.biting D false t.small r d α hy⟩
    rw [reply_eq]
    exact ⟨false, a, n, E.reads, t⟩

theorem earns (i : Beam) : Earns c (token i) where
  value_lifts := H.value_lifts i
  value_mem d w x := by rw [H.value_eq]; exact score_mem ..
  solid := by
    intro q _ _ T
    rw [solid_iff] at T
    rw [H.le_value (by karith) (by karith)]
    teal H.toFrame [H.near_stamp i q.base false (H.center q).2, T, H.price q.base]
  current := by
    intro q _
    rw [reply_eq]
    exact H.current i q
  corner D _ := H.corner D
  high D h := by simp [H.due_low D] at h
  flag := by
    intro _ d y _ _ h
    rw [reply_eq]
    change 42 * fee c d ≤ stamp c i d y
    karith [flag_iff.mp h, (H.price d).1]
  walk S := by
    obtain ⟨_, _, _, P⟩ := walk_iff.mp S.onFoot
    exact P.walks H.toExhibit

end Backdrop

/-! ### Crossings -/

omit [Request] [Design] [Forecast] [Block] [Zoom] [Grain] [Peaks] [PiecerAll] [Iron] in
theorem earlier {i j : Beam} (h : i.num < j.num) (s : i.south = j.south) : Earlier i j := by
  obtain ⟨k, e⟩ := i; obtain ⟨k', e'⟩ := j
  change e = e' at s
  subst e'
  cases k <;> cases k' <;>
    first | exact .inl ⟨rfl, rfl⟩ | exact .inr (.inl ⟨rfl, rfl⟩) | exact .inr (.inr ⟨rfl, rfl⟩)
          | cases e <;> exact False.elim (not_lt_of_ge (by decide) h)

namespace Backdrop
variable (H : Backdrop c)
include H

theorem bite_pos : 0 < bite c.y.hall := by
  change 0 < (table c).d ^ s 655
  teal H.toFrame

variable {q : Query} [GenericTheory]

private theorem cross_if {X Y : Zinc.Token} (lo : q.high = false)
    (h : ∀ τ ∈ (reply c X q).test, ∀ d, ∀ α ∈ heights, ∀ y ∈ box c.y.hall q,
      bite c.y.hall ≤ (reply c Y q).slope d α y τ) :
    Cross c.y.hall q X Y (reply c X q) (reply c Y q) where
  strict := fun d _ _ _ τ α => H.bite_pos.trans_le (h _ τ d _ α _ (H.center q))
  high := by simp [lo]
  corner := fun d _ _ _ _ τ α => h _ τ d _ α _
  distinct := by simp [lo]

variable [Fit] [Scheme] [ArcTheory]

theorem cross_arch {j : Beam} (ne : token i ≠ token j)
    (D : Due c q (token i)) (D' : Due c q (token j)) :
    Cross c.y.hall q (token i) (token j) (reply c (token i) q) (reply c (token j) q) := by
  apply H.cross_if (H.due_low D)
  intro τ h d α _ y hy
  rw [reply_eq] at h
  obtain ⟨e, a, n, p, t⟩ := h
  obtain ⟨b, p'⟩ := H.due_read D' e
  apply H.biting D' e t.small _ d α hy
  have P : H.Read i e q.x a := ⟨H.season .., p⟩
  have A := H.due_edge D P
  have B := H.due_edge D' p'
  have side := (P.compare p').1
  refine le_trans (b := (table c).d ^ s 624) (by teal H.toFrame) ?_
  rcases lt_trichotomy i.num j.num with l | eq | l
  · exact B.inward_from_earlier A (earlier l side) (H.period D P).lead t
  · exact (ne (by unfold token; rw [eq])).elim
  · exact B.inward_from_later A (earlier l side.symm) (H.period D' p').lead t

variable {Y : Zinc.Token}

omit [Fit] [Scheme] [GenericTheory] [ArcTheory] in
private theorem enter_rim (r : Y.role = .rim) (D' : Due c q Y)
    {e a τ n} (P : H.Read i e q.x a) (t : Course (table c) i q.x.2 a τ n) :
    ∀ d, ∀ α ∈ heights, ∀ y ∈ box c.y.hall q,
      bite c.y.hall ≤ (reply c Y q).slope d α y τ := by
  have B := (H.meets P).contact rfl (H.spray.response r D')
  refine B.positive ⟨le_trans (by karith) t.range.1, t.range.2⟩ ?_ t.small
    (le_trans t.near (by teal H.toFrame))
  have l := i.copy.hinge_range
  rcases le_abs.mp B.time with ge | ge
  · exact mul_pos (by karith [ge]) (t.forward (by karith [ge, l.2]))
  · exact mul_pos_of_neg_of_neg (by karith [ge]) (t.backward (by karith [ge, l.1]))

omit [ArcTheory] in
theorem cross_rim (r : Y.role = .rim) (D : Due c q (token i)) (D' : Due c q Y) :
    Cross c.y.hall q (token i) Y (reply c (token i) q) (reply c Y q) := by
  apply H.cross_if (H.due_low D)
  intro τ h
  rw [reply_eq] at h
  obtain ⟨e, a, n, p, t⟩ := h
  exact H.enter_rim r D' (e := e) ⟨H.season .., p⟩ t

theorem from_rim (r : Y.role = .rim) (D : Due c q (token i)) (D' : Due c q Y) :
    Cross c.y.hall q Y (token i) (reply c Y q) (reply c (token i) q) := by
  apply H.cross_if (H.due_low D)
  intro τ h d α _ y hy
  obtain ⟨a, P⟩ := H.due_read D d
  have A := H.due_edge D P
  have B := (H.meets P).contact rfl (H.spray.response r D')
  obtain ⟨b, hb, speed, u, l⟩ := B.across h (by teal H.toFrame [A.outer])
  have v := speed.trans (by karith : (1:K) ≤ 100)
  apply (mul_le_mul_iff_right₀ hb.1).mp
  have sm :
      b * (reply c (token i) q).slope d α y τ =
      (reply c (token i) q).slope d α y (b • τ) := by
    rw [reply_eq, H.slope, H.slope]
    exact ((H.hol_dust i d y).difZ_dir_smul b τ).symm
  rw [sm]
  refine le_trans (mul_le_of_le_one_left H.bite_pos.le hb.2) (H.biting D d v ?_ d α hy)
  refine le_trans (b := (table c).d ^ s 624) (by teal H.toFrame) ?_
  rcases le_total 0 (a.1 2) with z | z
  · exact A.inward_upper v z ((u (by teal H.toFrame [A.upper_far z])).trans (by teal H.toFrame))
  · exact A.inward_lower v z (le_trans (by teal H.toFrame) (l (by teal H.toFrame [A.lower_far z])))

omit [Fit] in
theorem ahead_rim (r : Y.role = .rim) (earn : Earns c Y) :
    Ahead c (token i) Y := by
  intro _ w S _ j _ t ht D' _
  obtain ⟨l, _, _, P⟩ := walk_iff.mp S.onFoot
  have k := H.enter_rim r D' (P.read H.toExhibit ht) (P.course H.toExhibit ht)
  exact .inl fun α h => div_pos
    (H.bite_pos.trans_le (k false α h _ (H.center _)))
    ((earn.current D').pos false (.inl rfl))

/-! ### Aggregating the slot payments -/

omit [ArcTheory] in
theorem locality : Local c .arc where
  due role d := by
    obtain ⟨i, rfl⟩ := token_of role d.valid
    obtain ⟨_, P⟩ := H.due_read d false
    exact H.region P
  score role v score := by
    obtain ⟨i, rfl⟩ := token_of role v
    obtain ⟨_, P⟩ := H.read_value (.inl (le_trans (by karith) score))
    exact H.region P

/-- Arch funding: it remains to check hops on actual pens. -/
theorem funded (rim : Funded c .rim) (fly : Local c .fly) (hops : Hops c .arc) :
    Funded c .arc where
  slot role v := by obtain ⟨i, rfl⟩ := token_of role v; exact H.earns i
  located role v := by obtain ⟨i, rfl⟩ := token_of role v; exact H.located i
  pair := by
    intro X Y arc rank v vy ne
    obtain ⟨i, rfl⟩ := token_of arc v
    have kinds : Y.role = .rim ∨ Y.role = .fly ∨ Y.role = .arc := by
      unfold Zinc.Token.rank at rank
      revert rank
      change (Y.role.rank.val : ℤ) ≤ 5 → _
      cases Y.role <;> decide
    rcases kinds with r | f | a
    · exact
        ⟨⟨H.cross_rim r, H.ahead_rim r (rim.slot r vy), fun h => by cases h⟩,
         ⟨fun y x => H.from_rim r x y, ahead_of_le_rank rank, fun _ h => by cases h⟩⟩
    · refine fly.disjoint f (by decide) (by decide) rank
        (fun _ d => (H.locality.due rfl d).1) ?_
      intro w step _ t ht
      obtain ⟨_, _, _, P⟩ := walk_iff.mp step.onFoot
      exact (H.region (P.read H.toExhibit ht)).1
    · obtain ⟨j, rfl⟩ := token_of a vy
      exact
        ⟨⟨H.cross_arch ne, ahead_of_le_rank (show (5 : ℤ) ≤ 5 from le_rfl), fun h => by cases h⟩,
         ⟨H.cross_arch ne.symm, ahead_of_le_rank rank, fun h => by cases h⟩⟩
  roof owner := by
    unfold Zinc.owner at owner
    split at owner
    · cases owner
    · split at owner <;> cases owner
  hops := hops

end Backdrop

end Plan

/-!
## Walk support and local matching

Walk constructors use line time and read at a hinge.
When a common-zone hypothesis is given, movement along those
walks lets us recover agreement of poses and hence of scores.
-/

open Green (card)

section
omit [Request] [Design] [Forecast] [Block]

/-- Orientation persists moving forward. -/
theorem Sense.continue {i : Beam} {t n u : K} (h : Sense i t n) (hu : 0 ≤ u) :
    Sense i (t+u*n) n where
  range := h.range
  forward e := lt_of_not_ge fun g =>
    (h.forward (by karith [e, mul_nonpos_of_nonneg_of_nonpos hu g])).not_ge g
  backward e := lt_of_not_ge fun g =>
    (h.backward (by karith [e, mul_nonneg hu g])).not_ge g

private theorem segment {u v : K} (hu : u ∈ Icc 0 v) (t n : K) :
    t+u*n ∈ uIcc t (t+v*n) := by
  rcases le_total 0 n with g|g
  · exact mem_uIcc_of_le (le_add_of_nonneg_right (mul_nonneg hu.1 g))
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right hu.2 g))
  · rw [uIcc_comm]
    exact mem_uIcc_of_le (add_le_add le_rfl (mul_le_mul_of_nonpos_right hu.2 g))
      (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hu.1 g))

private def step (s t p : K) := if s < t then p else -p

private theorem step_end (s t p : K) : p*s + |t-s| * step s t p = p*t := by
  unfold step
  split
  · rw [abs_of_pos (sub_pos.mpr ‹_›)]
    karith
  · rw [abs_of_nonpos (sub_nonpos.mpr (le_of_not_gt ‹_›))]
    karith

private theorem step_sense (i : Beam) {s t p : K}
    (pace : p ∈ Icc 0.5 1) (turn : if s < t then -0.001 ≤ s else s ≤ 0.001) :
    Sense i (i.copy.hinge + p*s) (step s t p) := by
  have pos : 0 < p := by karith [pace.1]
  have range : |p| ∈ Icc (0.01:K) 2 := by
    rw [abs_of_pos pos]
    exact ⟨by karith [pace.1], by karith [pace.2]⟩
  unfold step
  split at turn
  · rw [ite_eq_left ‹_›]
    refine ⟨range, fun _ => pos, fun e => False.elim ?_⟩
    karith [mul_le_mul_of_nonneg_left turn pos.le, e, pace.2]
  · rw [ite_eq_right ‹_›]
    refine ⟨by rwa [abs_neg], fun e => False.elim ?_, fun _ => neg_neg_of_pos pos⟩
    karith [mul_le_mul_of_nonneg_left turn pos.le, e, pace.2]

end

variable {c : Coupon} {i : Beam} {d : Bool} {x : Pin} {a : Coord K}

namespace Exhibit
variable (H : Exhibit c)
include H

private theorem nearby {r u n} (t : r + u*n ∈ Green.card (table c) 1.2) (small : |n| ≤ 2) :
    ∀ᶠ z in nhdsZ u, r + z*n ∈ Green.card (table c) 1.3 := by
  have q := H.strung.toe_pos
  have h : 0 < 0.04 * (table c).toe := by karith [q]
  obtain ⟨p, low⟩ := exists_low h.ne'
  refine mem_nhdsZ.mpr ⟨p, fun z hz => ?_⟩
  have close := (mem_disc.mp hz).abs_lt low
  rw [abs_of_pos h] at close
  have err := mul_le_mul small close.le (abs_nonneg _) (by karith)
  rw [← abs_mul, abs_le] at err
  exact ⟨by karith [err.1, t.1, q], by karith [err.2, t.2, q]⟩

/-- Walk support criterion for visible points of a pen aligned with
the pose: start and end inside the board, and positional agreement on
the line up to the ends of the next time card. -/
theorem march [Iron] [Scheme] {s t p v l g} (pace : p ∈ Icc (0.5:K) 1)
    (turn : if s < t then -0.001 ≤ s else s ≤ 0.001)
    (paid : 43 * fee c d ≤ (table c).border i (l 2))
    (start : i.copy.hinge + p*s ∈ Green.card (table c) 1.2)
    (stop : i.copy.hinge + p*t ∈ Green.card (table c) 1.2)
    (line : ∀ r, i.copy.hinge + p*r ∈ Green.card (table c) 1.3 →
      g (l, r) = (table c).lineAt i ((c.day d).nom v) (l, i.copy.hinge + p*r)) :
    (Iron.get c (token i)).onFoot (marching d v g l s t) := by
  let z := i.copy.hinge + p*s
  let n := step s t p
  have sense : Sense i z n := step_sense _ pace turn
  have along {u} (hu : u ∈ Icc 0 |t-s|) : z + u*n ∈ Green.card (table c) 1.2 := by
    refine uIcc_subset_Icc start ?_ (segment hu z n)
    unfold z n
    rw [add_assoc, step_end]
    exact stop
  refine walk_iff.mpr ⟨l, z, n, ?_, fun _ => paid, fun hu =>
    H.strung.card_mono (by karith : (1.2:K) ≤ 1.4) (along hu), fun hu => sense.continue hu.1, ?_⟩
  · exact (show 30 * fee c d ≤ 43 * fee c d by karith [(H.price d).1]).trans paid
  · intro u hu
    refine (H.nearby (along hu) sense.range.2).mono (fun r hr => ?_)
    have step_time : z + r*n = i.copy.hinge + p*(if s < t then s+r else s-r) := by
      unfold z n step
      split <;> karith
    rw [step_time] at hr
    beta_reduce
    rw [step_time]
    exact line _ hr

end Exhibit

/-! ### Retrieval from a mask

If the position of a pose is in the mask, we want to go back
along the line to the hinge while staying in the mask. For this
we use the movement result, with a stroke in the direction from
an arbitrary intermediate time out to that pose.
-/

variable [GenericTheory]

omit [Forecast] in
theorem Frame.hinge {f : Forge K} (F : Frame f) (j : Copy) :
    j.hinge ∈ card f 1 := by
  exact F.strung.center (Icc_subset_Icc (by karith) (by karith) j.hinge_range)

variable [PiecerAll] [Fit] [Grain] [Peaks] [Iron] [Scheme] [Loom]
open Wallet (Silvering mask)

variable {panel : Panel} {level : ℝ}

theorem Exhibit.retrieve (H : Exhibit c) (g : Glaze c x.1 panel level)
    (P : H.Read i d x a)
    (time : a.2 ∈ (table c).board) (hx : x.2 ∈ mask c.y x.1 panel level)
    (paid : 30 * fee c d ≤ (table c).border i (a.1 2))
    {s} (hs : s ∈ uIcc i.copy.hinge a.2) :
    (table c).lineAt i ((c.day d).nom x.1) (a.1, s) ∈ mask c.y x.1 panel level := by
  by_cases e : a.2 = s
  · subst s
    rw [P.reads.2]
    exact hx
  let n := step s a.2 1
  have sense : Sense i s n := by
    rcases le_total i.copy.hinge a.2 with le|le
    · rw [uIcc_of_le le] at hs
      unfold n step
      rw [ite_eq_left (lt_of_le_of_ne hs.2 (Ne.symm e))]
      refine ⟨?_, fun _ => zero_lt_one, fun h => False.elim (by karith [h, hs.1])⟩
      rw [abs_one]
      exact ⟨by karith, by karith⟩
    · rw [uIcc_of_ge le] at hs
      unfold n step
      rw [ite_eq_right (not_lt_of_ge hs.1)]
      refine ⟨?_, fun h => False.elim (by karith [h, hs.2]), fun _ => neg_neg_of_pos zero_lt_one⟩
      rw [abs_neg, abs_one]
      exact ⟨by karith, by karith⟩
  have stop : s + |a.2-s| * n = a.2 := by simpa only [one_mul] using step_end s a.2 1
  let w : Walk := {
    run u := (table c).lineAt i ((c.day d).nom x.1) (a.1, s + u*n)
    length := |a.2-s|
    day := d
    v := x.1
    swing := false
  }
  have good : Step c (token i) w := by
    refine ⟨token_valid i, abs_pos.mpr (sub_ne_zero.mpr e), walk_iff.mpr
      ⟨a.1, s, n, paid, (by simp [w]), ?_, fun h => sense.continue h.1,
        fun _ => Filter.EventuallyEq.rfl⟩⟩
    intro u hu
    have start := uIcc_subset_Icc (H.card_board (H.hinge i.copy)) time hs
    exact uIcc_subset_Icc start (stop.symm ▸ time) (segment hu s n)
  have final : w.run w.length = x.2 := by
    dsimp only [w]
    rw [stop, P.reads.2]
  have back := g.back good rfl (final.symm ▸ hx) 0 (left_mem_Icc.mpr good.length.le)
  simpa only [w, zero_mul, add_zero] using back

variable {f : Coupon} {w : K}

/-- Recover a pose knowing agreement on a glazed mask. -/
theorem Exhibit.replay (H : Exhibit c) (g : Glaze c x.1 panel level)
    (swap : Silvering c f x.1 w panel level)
    (season : (table c).Season H.C H.E ((f.day d).nom w))
    (P : H.Read i d x a)
    (time : a.2 ∈ (table c).board) (hx : x.2 ∈ mask c.y x.1 panel level)
    (paid : 30 * fee c d ≤ (table c).border i (a.1 2)) :
    Pose H.toFrame i ((f.day d).nom w) x.2 a := by
  have track : (table c).Tracks i.copy i.south ((c.day d).nom x.1) ((f.day d).nom w) a 0 := by
    intro t ht j jle v _
    have nom := g.nom swap d (H.retrieve g P time hx paid ht)
    have e : ((c.day d).nom x.1 - (f.day d).nom w)
        =ᶠ[nhdsZ ((table c).fly i.copy i.south ((c.day d).nom x.1) (a.1, t)).1] fun _ => 0 :=
      nom.mono (fun _ => sub_eq_zero.mpr)
    rw [iterZ_congr e]
    interval_cases j
    · rw [iterZ_zero, Cart.size_zero]
    · rw [iterZ_succ]
      simp only [iterZ_zero, difZ_const, Cart.size_zero, le_refl]
  have eq := (H.usable ..).move P.season season P.runs track
  rw [zero_div] at eq
  have same := sub_eq_zero.mp (Cart.size_eq_zero.mp (eq.antisymm (Cart.size_nonneg _)))
  exact ⟨season, P.runs, (congrArg (fun z => z.1.1) same.symm).trans P.reads.2⟩

namespace Backdrop
variable (H : Backdrop c)
include H

omit [Scheme] [Fit] [Loom] [GenericTheory] in
/-- A toe is acquired already through the cap layer. -/
theorem wet_cost {j : ℤ} (low : 3 ≤ j) (d w : Bool) (wet : Splash c x.2) :
    19 ≤ Zinc.cost c j d w x :=
  let ⟨_, r, v, max, _⟩ := H.bury d (x := x) wet
  le_through_iff.mpr
    ⟨by karith, .inr ⟨_, v, by unfold Zinc.Token.rank; rw [r]; exact low, max w⟩⟩

/-- High sleeves on a glazed mask have matching scores. -/
theorem silver (g : Glaze c x.1 panel level) (swap : Silvering c f x.1 w panel level)
    (season : (table c).Season H.C H.E ((f.day d).nom w)) (H' : Exhibit f)
    (hx : x.2 ∈ mask c.y x.1 panel level) (hi : -12 ≤ value c (token i) d false x) :
    value c (token i) d false x = value f (token i) d false (w, x.2) := by
  have pos := (H.price d).1
  have wide := (H.le_value (by karith) (by karith)).mp hi
  have read : -(table c).w ≤ stamp c i d x := by karith [H.strung.w_pos, pos, wide]
  obtain ⟨a, P⟩ := H.read_stamp read
  have dry : ¬ Splash c x.2 := by
    intro wet
    have cheap := ((g.mem _).mp hx).2.2 10 (lt_of_le_of_lt swap.level.2 (by norm_num))
    rw [map_ofNat] at cheap
    exact (by karith : ¬ (19:K) ≤ 10)
      ((H.wet_cost (x := x) (by decide : (3:ℤ) ≤ 9) false false wet).trans cheap)
  have time := H.card_board (H.time_of_dry P dry)
  have e : stamp c i d x = _ := P.dust_eq time (.inl read)
  have Q := H.replay g swap season P time hx
    ((show 30 * fee c d ≤ stamp c i d x by karith [pos, wide]).trans_eq e)
  have again := Q.dust_eq time (.inr (read.trans_eq e))
  have ticket : c.y.toTicket = f.y.toTicket := swap.ticket false
  have table_eq : table c = table f := by
    rw [table, table, province, province, ticket]
  have same : stamp c i d x = stamp f i d (w, x.2) := by
    rw [e, stamp, ← table_eq]
    exact again.symm
  rw [H.value_eq, H'.value_eq, same, fee, fee, swap.ticket]

end Backdrop

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Arch.Teal
