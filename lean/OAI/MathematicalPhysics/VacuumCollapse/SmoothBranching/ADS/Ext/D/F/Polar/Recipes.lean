module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Polar.Target
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.LayoutCounters
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.SolveFees
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ExteriorDFWaveEDSlate

/-!
# Frozen coefficients and polarization recipes
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Polar

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped XPay

/-!
## The offer: normalized pole tensor

At a payment we can group all legs. This is the same grouping
for twisting the phase and evaluating the return.
-/

section
open ZoomCalc Spool Stress EE Matrix

variable [Request] [Design] [Forecast] [Zoom]
variable {f : Gateway}

open scoped ComplexConjugate

/-- Dyad of one leg (independent of orientation). -/
def dyad (f : Gateway) (l : f.Leaf) (z : Place) : KM :=
  vecMulVec (baton f true l z) (baton f true l z)

/-- Normalized sum at a transaction (positive sign). -/
def offer (t : Ticket f) (τ : f.Txn) (z : Place) : KM :=
  Pole.S f.c.dSlope (fun i => baton f true (τ,i) z) (cv (target t z))

theorem offer_eq (t : Ticket f) (τ z) :
    offer t τ z = ((f.c.dSlope : KC)^3)⁻¹ •
      ∑ i, (divisor t true (τ,i) z)⁻¹ • dyad f (τ,i) z :=
  rfl

theorem outer_eq (f : Gateway) (a l z) :
    vecMulVec (baton f a l z) (baton f a l z) = dyad f l z := by
  cases a
  · rw [baton_orient, dyad]
    simp only [orient, Bool.false_eq_true, ↓reduceIte, Int.cast_neg, Int.cast_one, neg_one_smul]
    ext1 i j; simp
  · rfl

theorem dyad_price [Geo.MeridianTheory] (u : f.Usable) {l z} (p : Pawn f l z) :
    Price 0 (dyad f l z) :=
  fun i j => ((p.price u true i).mul (p.price u true j)).mono (zero_add _).ge

theorem pair_dyad (e : KM) (f : Gateway) (l z) :
    pair e (dyad f l z) = baton f true l z ⬝ᵥ (e *ᵥ baton f true l z) := by
  rw [pair_comm, dyad, Pit.pair_square]

theorem star_dyad (e : KM) (f : Gateway) (l z) :
    pair (star e) (dyad f l z) = conj (pair e (dyad f l z)) := by
  simp only [pair, map_sum, map_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [star_apply]
  change conj _ * (KC.ofK _ * KC.ofK _) = _ * conj (KC.ofK _ * KC.ofK _)
  rw [map_mul, KC.conj_ofK, KC.conj_ofK, mul_comm (KC.ofK _)]

theorem star_offer (e : KM) (t : Ticket f) (τ z) :
    pair (star e) (offer t τ z) = conj (pair e (offer t τ z)) := by
  simp only [offer_eq, pair_smul, pair_sum, star_dyad, map_mul, map_inv₀, map_pow, KC.conj_ofK,
    map_sum, divisor_real]

omit [Request] [Design] [Forecast] in
theorem price_star {p : ℝ} {e : KM} (h : Price p e) : Price p (star e) :=
  fun i j => (h j i).conj

theorem gap (t : Ticket f) : 4 * tax t < f.c.dWidth := by
  xpay f.c.y.pos [tax_range t]

variable [Geo.MeridianTheory]
  (u : f.Usable) {z : Place} {t : Ticket f} {τ : f.Txn}
include u

theorem View.signal (v : View t z) :
    Pole.Signal (tax t) (Pole.inFrame (frameC (f.c.gp z)) (cv (target t z))) :=
  (v.sees u).signal (lens u v.act)

theorem peek_price (v : View t z) (m : market f τ z) :
    Price (-23 * tax t) (offer t τ z) :=
  (paid u m).cost (gap t) (v.signal u).toOK (lens u v.act).frame_cost

end

/-!
## Return at a primary

The nonzero glint is precisely the cubic coefficient detected against the wave.
-/

section
open ZoomCalc Spool Stress Glider EE

variable [Request] [Design] [Forecast] [Zoom]
variable {f : Gateway}

/-- Frozen glint at the angular reference y. -/
def flash (q : Book f) (j : f.Glider) (y : K) : KC :=
  let w := point f j.1 y
  twinkle (f.c.gp w) (target (.det j) w) (q.pol j y)

variable [Geo.MeridianTheory]
variable (u : f.Usable) {q : Book f} (h : q.Pilot)
local notation "ε" => f.c.gleamFee

include u h

theorem flash_price (j y) : Price (-14 * ε) (flash q j y) :=
  let v := point_view u j y
  twinkle_price (v.sees u) (lens u v.act) ((h.column j).price y)

theorem flash_low (j y) : Low (80 * ε) (flash q j y) :=
  ((point_view u j y).twinkle u).2 ((h.column j).polar rfl) ((h.column j).price y)

omit [Geo.MeridianTheory] h in
theorem lift_point : Lifts (Function.uncurry (point f)) :=
  (LiftsOn.const _).pair ((LiftsOn.id.fst.post u.won.good.lift_x).pair LiftsOn.id.snd)

omit [Geo.MeridianTheory] h in
theorem lift_frameC : LiftsOn (fun z => frameC (f.c.gp z)) {z | active f z} :=
  lift_cm ((u.rig.rock.frame true).lifts.mono (fun _ g => active_rock g))

attribute [local irreducible] Road.momentum

theorem lift_flash : Lifts (Function.uncurry (flash q)) := by
  let Z (x : f.Glider × K) := point f x.1.1 x.2
  have l : Lifts Z := (LiftsOn.id.fst.fst.pair LiftsOn.id.snd).post (lift_point u)
  have a x : View (.det x.1) (Z x) := point_view u ..
  have fm : Lifts (fun x => frameC (f.c.gp (Z x))) :=
    (lift_frameC u).comp l (fun x _ => (a x).act)
  have g : Lifts (fun x => target (.det x.1) (Z x)) := by
    unfold target
    apply (LiftsOn.const _).smul
    simp only [Ticket.label]
    exact u.rig.solo.primary_lift.comp (LiftsOn.id.fst.pair l) (fun x _ => active_glow (a x).act)
  exact lift_twinkle fm g (fun x _ => ((a x).signal u).low.ne_zero) h.lift_pol

theorem peek_det [ArcTheory] {j : f.Glider} {y z} {τ : f.Txn}
    (m : market f τ z) (c : Color f j.1 z) (a : Near f z (point f j.1 y)) :
    Couple (acuity f.c) (-24 * ε)
      (pair (q.wave j z.2) (offer (.det j) τ z))
      ((third f τ : KC) * (streak q j y z.2.1 * flash q j y)) := by
  have v := (call_det (j := j) u c).view u
  obtain ⟨d, hd, dn⟩ := a.angle
  rw [show -24 * ε = -ε - 23 * ε by ring]
  exact (paid u m).circular (gap (.det j)) (v.both u (point_view u ..) a) (a.frame u)
    ((h.column j).price _) (streak_price u.geometry h ..)
    (frozen_wave u.geometry h hd dn c)

end

/-!
## Transverse ticket test

Polar pair and radial-speed quarter factor. Evaluation in the
units where the weak polarization counts as one power of slope.
-/

section
open ZoomCalc Spool Stress EE ED

variable [Request] [Design] [Forecast] [Zoom]
variable {f : Gateway}

def polar (t : Ticket f) (z : Place) :=
  (gauge f.c false z).pols (mom f.road t.label z)

def scale : KC := EE.half / (-2 * KC.I)

/-- Radial propagation factor, excluding volume. -/
def quarter (t : Ticket f) (z : Place) : KC :=
  scale / wheel t z

/-- Normalized pair test, applied to stress stripped of volume. -/
def hear (t : Ticket f) (z : Place) (i : Fin 2) : KM :=
  (quarter t z / mon (hue f.c i)) • polar t z i

/-- Tone at this place. -/
def timbre (t : Ticket f) (z : Place) (i : Fin 2) : KC :=
  let k := refC (f.c.gp z) (target t z)
  quarter t z * if i = 0 then Pole.minor k else Pole.major k

theorem wheel_eq (t : Ticket f) (z : Place) :
    (wheel t z : KC) = mon f.c.ω * ED.rad f.road t.label z := by
  rw [wheel, target, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, KC.ofK_mul]
  exact congrArg _ (congrFun (mv_cm ..).symm 2)

omit [Request] [Design] [Forecast] in
theorem scale_exact : ExactPrice 0 scale := by
  simp only [scale, EE.half, map_inv₀, map_ofNat]
  zprice []

theorem ear_eq (t : Ticket f) (z : Place) (S : KM) (i : Fin 2) :
    (gauge f.c false z).ears (mom f.road t.label z) (ED.rad f.road t.label z) S i =
      mon (f.c.ω + hue f.c i) * pair (hear t z i) ((f.c.volume z)⁻¹ • S) := by
  change EE.half / (-2 * KC.I * f.c.volume z * _) * pair (polar t z i) S = _
  rw [pair_smul, hear, smul_pair, quarter, wheel_eq, mon_add, KC.ofK_mul]
  simp only [scale, div_eq_mul_inv, mul_inv_rev]
  have a := ((ExactPrice.mon f.c.ω).ofK.low).ne_zero
  have b := ((ExactPrice.mon (hue f.c i)).ofK.low).ne_zero
  field_simp

variable [Geo.MeridianTheory] {j : f.Target} {n : Fin f.c.banner} {z z' : Place}
local notation "η" => f.c.η

namespace View
variable (u : f.Usable) (v : View (.emit j n) z)
local notation "t" => Ticket.emit j n
include u v

theorem eyes :
    Pole.Eyes (frameC (f.c.gp z)) (gauge f.c false z).E (gauge f.c false z).g
      (cv (target t z)) (mom f.road (t).label z) :=
  (lens u v.act).eyes (mon_pos _).ne' rfl

theorem wheel_price : Price (-η) (wheel t z) :=
  (((lens u v.act).inverse.mulVec (v.sees u).price) 2).mono (zero_add _).ge

theorem quarter_price : Price (-η) (quarter t z) :=
  (scale_exact.price.div (v.pitch u).low.ofK).mono (by price [])

theorem quarter_low : Low η (quarter t z) :=
  (scale_exact.low.div (v.wheel_price u).ofK (v.pitch u).low.ofK.ne_zero).mono (by price [])

theorem polar_price (i) : Price (-8 * η) (polar t z i) :=
  let l := lens u v.act
  (v.eyes u).cost (v.signal u).toOK l.frame_cost (price_cm l.metric) i

theorem hear_price (i) : Price (-10 * η - hue f.c i) (hear t z i) :=
  (((v.quarter_price u).div (ExactPrice.mon _).ofK.low).smul (v.polar_price u i)).mono
    (by price [eta_pos f.c])

theorem timbre_low (i) : Low (6 * η) (timbre t z i) := by
  have s := v.signal u
  rw [timbre]
  split
  · refine ((v.quarter_low u).mul (s.minor_low ?_)).mono ?_
    · rw [(lens u v.act).basis.defect_eq s.low.ne_zero, mv_cm, dot_cv]
      exact ((v.pitch u).defect.ofK.div (s.low.pow 2)).high (by rw [tax]; xpay f.c.y.pos [])
    · rw [tax]; price []
  · exact ((v.quarter_low u).mul s.major_low).mono (by rw [tax]; xpay f.c.y.pos [])

theorem quarter_freeze [ArcTheory] (v' : View t z') (a : Near f z z') :
    Couple (acuity f.c) (-3 * η) (quarter t z) (quarter t z') := by
  have h := (wheel_freeze u v v' a).ofK.inv (v.pitch u).low.ofK (v'.pitch u).low.ofK
  simp only [quarter, div_eq_mul_inv]
  exact ((Couple.refl scale_exact.price).mul h).mono (by rw [tax]; price [eta_pos f.c])

variable {τ : f.Txn} (m : market f τ z)
include m

theorem hear_dyad (i r) : Price (-10 * η) (pair (hear t z i) (dyad f (τ,r) z)) := by
  by_cases e : i = 0
  · subst i
    rw [hear, smul_pair, hue, ite_eq_left rfl]
    exact (((v.quarter_price u).div (ExactPrice.mon _).ofK.low).mul
      ((paid u m).each (v.eyes u) (v.signal u).toOK r)).mono
      (by rw [tax]; price [eta_pos f.c])
  · exact (Pole.price_pair (v.hear_price u i) (dyad_price u (market_pawn u m _))).mono
      (by rw [hue, ite_eq_right e]; price [])

theorem peek_emit [ArcTheory] (v' : View t z') (a : Near f z z') (i) :
    Couple (acuity f.c) (-34 * η)
      (pair (hear t z i) (offer t τ z))
      (third f τ * (timbre t z' i * (if i = 0 then (ratio f τ : KC) else 1))) := by
  have h := (paid u m).eyes (gap t) (v.eyes u) (v.both u v' a)
  have q := v.quarter_freeze u v' a
  rw [hear, smul_pair, div_mul_eq_mul_div, mul_div_assoc, timbre]
  rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
  · rw [hue, ite_eq_left rfl, ite_eq_left rfl, ite_eq_left rfl,
      mul_comm _ (ratio f τ : KC), ← mul_assoc (third f τ : KC),
      ratio, KC.ofK_div, mul_div_cancel₀ _ (Moment.third_cost u.won τ).ofK.low.ne_zero,
      mul_left_comm (fourth f τ : KC)]
    exact (q.mul h.2).mono (by rw [tax]; price [])
  · rw [hue, ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
      mon_zero, KC.ofK_one, div_one, mul_one, mul_left_comm (third f τ : KC)]
    exact (q.mul h.1).mono (by rw [tax]; price [])

end View
end

/-!
## Seated emitter

Liftability of frozen coefficients and eligibility of the seat.
-/

section
open ZoomCalc Spool Stress

variable [Request] [Design] [Forecast] [Zoom]
variable {f : Gateway}

/-- Ticket of an emitter. -/
def voucher (f : Gateway) (a : f.Cell) : Ticket f :=
  .emit (f.target a) (f.aim a).2

def stool (f : Gateway) (a : f.Cell) :=
  f.seat (.inr (a,true))

def center (f : Gateway) (a : f.Cell) :=
  point f (f.portAt a).1 (stool f a)

def sound (f : Gateway) (a : f.Cell) :=
  timbre (voucher f a) (center f a)

variable (u : f.Usable)
include u

theorem center_view (a) : View (voucher f a) (center f a) := by
  have c : active f (center f a) := (point_color ..).act u
  refine ⟨c, active_rock c, _, u.won.seat_flag a true, ?_⟩
  change Price _ (stool f a - stool f a)
  rw [sub_self]; exact Price.zero

theorem near_center {z a b} (m : market f (.inr (a,b)) z) : Near f z (center f a) := by
  apply near_meet u m (y := stool f a)
  rw [stool]; cases b
  · rw [(u.won.seed.twins a).1, sub_self]; exact Price.zero
  · rw [sub_self]; exact Price.zero

theorem lift_stool : Lifts (stool f) :=
  (LiftsOn.id.pair (.const true)).inr.post u.won.portable.seat

theorem lift_center : Lifts (center f) :=
  ((Press.lift_portAt u.won.good u.won.portable.aim).fst.pair (lift_stool u)).post (lift_point u)

attribute [local irreducible] Road.momentum

theorem lift_target : Lifts (fun a => target (voucher f a) (center f a)) := by
  have t := Press.lift_carrierAt u.won.portable.aim
  let m a := f.road.momentum (.note (f.carrierAt a) 1) (center f a)
  have h : Lifts m :=
    u.rig.solo.note_lift.comp (t.pair (lift_center u)) (fun a _ => (center_view u a).stage)
  have k : Lifts (fun a => (f.times a : K)) :=
    (Press.lift_times u.won.portable.aim).standard _
  unfold target
  apply (LiftsOn.const _).smul
  refine (k.smul h).congr fun a _ => ?_
  let z := center f a
  change _ • f.road.momentum (.note (f.carrierAt a) 1) z =
    f.road.momentum (.note (f.carrierAt a) (f.times a)) z
  obtain ⟨_,_,g⟩ := u.rig.solo.note (f.carrierAt a)
  have b := (g z (center_view u a).stage)
  rw [b.bridge 1 (tail_mid z), b.bridge _ (tail_mid z), one_smul, natCast_zsmul, Nat.cast_smul_eq_nsmul]

variable [Geo.MeridianTheory]

theorem lift_sound : Lifts (sound f) := by
  have v := center_view u
  have k := lift_target u
  have l := lift_center u
  have A : Lifts (fun a => wheel (voucher f a) (center f a)) :=
    ((u.rig.rock.gp_inv.lifts.comp l (fun a _ => active_rock (v a).act)).mulVec k).apply 2
  have Q : Lifts (fun a => quarter (voucher f a) (center f a)) :=
    (LiftsOn.const _).div A.ofK (fun a _ => ((v a).pitch u).low.ofK.ne_zero)
  have p := lift_refC ((lift_frameC u).comp l (fun a _ => (v a).act)) k
  unfold sound timbre
  refine LiftsOn.pi (fun i => Q.mul ?_)
  by_cases e : i = 0
  · simp only [ite_eq_left e]
    exact Pole.lift_minor p (fun a _ => ((v a).signal u).low.ne_zero)
  · simp only [ite_eq_right e]
    exact Pole.lift_major p (fun a _ => ((v a).signal u).low.ne_zero)

end

/-!
## Crew divided powers

With repeated insertions it is important that prices do not grow.
Products through any payable harmonic of a port.
-/

section
open ZoomCalc Spool

variable [Request] [Design] [Forecast] [Zoom]
variable {f : Gateway}

/-- Crew divided power for a signed return. -/
def chorus (f : Gateway) (p : f.Port) (n : ℕ) (b : f.Glider → KC) : KC :=
  ∏ j ∈ (f.crew p).support, b j ^ n / n.factorial

/-- Cumulative width. -/
def curtain (f : Gateway) (p : f.Port) (n : ℕ) (b : f.Glider → KC) : KC :=
  ∑ j ∈ (f.crew p).support, n • b j

section
variable {p : f.Port} {n : ℕ} {b : f.Glider → KC}

theorem singer {j} (h : j ∈ (f.crew p).support) : j.1 = p.1 :=
  ((f.crew_ne ..).mp (Finsupp.mem_support_iff.mp h)).1

theorem crew_nonempty (f : Gateway) (p : f.Port) : (f.crew p).support.Nonempty := by
  by_cases e : p.2 = 1
  · exact ⟨(p.1, 1, 0), Finsupp.mem_support_iff.mpr ((f.crew_ne ..).mpr
      ⟨rfl, .inl (by rw [e]; decide), .inr rfl⟩)⟩
  · exact ⟨(p.1, 0, 0), Finsupp.mem_support_iff.mpr ((f.crew_ne ..).mpr
      ⟨rfl, .inr rfl, .inl e⟩)⟩

private def attach (f : Gateway) (p : f.Port) : Fin 2 × Fin f.c.singers ↪ f.Glider :=
  ⟨(p.1, ·), fun _ _ e => (Prod.mk.inj e).2⟩

private def tunes (f : Gateway) (i : Fin 3) : Finset (Fin 2 × Fin f.c.singers) :=
  Finset.univ.filter fun j => (i ≠ 0 ∨ j.1 = 0) ∧ (i ≠ 1 ∨ j.1 = 1)

private theorem riders (f : Gateway) (p : f.Port) :
    (f.crew p).support = (tunes f p.2).map (attach f p) := by
  ext j
  rw [Finsupp.mem_support_iff, f.crew_ne, Finset.mem_map]
  exact ⟨fun h => ⟨j.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.2⟩, Prod.ext h.1.symm rfl⟩,
    by rintro ⟨k,m,rfl⟩; exact ⟨rfl, (Finset.mem_filter.mp m).2⟩⟩

private theorem size (f : Gateway) (p : f.Port) : (f.crew p).support.card ≤ 2 * f.c.singers := by
  rw [riders, Finset.card_map]
  apply (Finset.card_le_univ _).trans
  simp

omit [Request] [Design] [Forecast] in
theorem fact (n : ℕ) : ExactPrice 0 (n.factorial : KC) := by
  simpa using (ExactPrice.real (show (n.factorial : ℝ) ≠ 0 by exact_mod_cast n.factorial_ne_zero)).ofK

theorem chorus_price (h : ∀ j ∈ (f.crew p).support, Price 0 (b j)) :
    Price 0 (chorus f p n b) := by
  simpa only [mul_zero, sub_zero, Finset.sum_const_zero, chorus] using Price.prod (fun j hj => ((h j hj).pow n).div (fact n).low)

theorem chorus_couple {b' : f.Glider → KC}
    (h : ∀ j ∈ (f.crew p).support, Couple (acuity f.c) 0 (b j) (b' j)) :
    Couple (acuity f.c) 0 (chorus f p n b) (chorus f p n b') := by
  simpa only [mul_zero, Finset.sum_const_zero, chorus] using
    Couple.prod (fun j hj => ((h j hj).pow n).div_unit (fact n).low)

theorem chorus_zero (hn : 0 < n) (h : ∀ j ∈ (f.crew p).support, b j = 0) :
    chorus f p n b = 0 := by
  obtain ⟨j,hj⟩ := crew_nonempty f p
  apply Finset.prod_eq_zero hj
  rw [h j hj, zero_pow hn.ne', zero_div]

omit [Request] [Design] [Forecast] in
private theorem low_prod {I : Type} {s : Finset I} {g : I → KC} {p : ℝ}
    (h : ∀ i ∈ s, Low p (g i)) :
    Low (s.card * p) (∏ i ∈ s, g i) := by
  induction s using Finset.cons_induction with
  | empty => simp; zprice []
  | cons i s ne ih =>
    rw [Finset.card_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm,
      Finset.prod_cons]
    exact (h i (Finset.mem_cons_self ..)).mul (ih fun j hj => h j (Finset.mem_cons_of_mem hj))

theorem chorus_low (hn : n ≤ f.c.banner)
    (h : ∀ j ∈ (f.crew p).support, Low (2 * f.c.twistFee) (b j)) :
    Low f.c.η (chorus f p n b) := by
  have m := fact n
  apply (low_prod fun j hj => ((h j hj).pow n).div m.price m.low.ne_zero).mono
  rw [sub_zero]
  have n' : 0 ≤ (n : ℝ) ∧ (n : ℝ) ≤ f.c.banner := ⟨by positivity, by exact_mod_cast hn⟩
  have d : 0 ≤ ((f.crew p).support.card : ℝ) ∧
      ((f.crew p).support.card : ℝ) ≤ 2 * (f.c.m.v 232.5 : ℝ) :=
    ⟨by positivity, by exact_mod_cast size f p⟩
  xpay f.c.y.pos [n',d]

end

section
variable {A B : Type} [Reps A B]

omit [Request] [Design] [Forecast] in
private theorem prod_lift {I : Type} {s : Finset I} {g : I → A → KC}
    (h : ∀ i ∈ s, Lifts (g i)) : Lifts (fun a => ∏ i ∈ s, g i a) := by
  induction s using Finset.cons_induction with
  | empty => simp only [Finset.prod_empty]; exact .const _
  | cons i s ne ih =>
    simp only [Finset.prod_cons]
    exact (h i (Finset.mem_cons_self ..)).mul (ih fun j hj => h j (Finset.mem_cons_of_mem hj))

variable {q : A → f.Port} {k : A → ℕ} {w : A → f.Glider → KC}
  (p : Lifts q) (n : Lifts k) (g : Lifts (Function.uncurry w))
include p g

private theorem lift_attach (j) : Lifts (fun a => w a (attach f (q a) j)) :=
  (LiftsOn.id.pair (p.fst.pair (.const j))).post g

include n

theorem lift_chorus : Lifts (fun a => chorus f (q a) (k a) (w a)) := by
  apply LiftsOn.glue (fun r a => ((q a).2, k a) = r)
    (fun r => ((p.snd.pair n).eq (.const r)).detect) (fun _ _ => ⟨_,rfl⟩)
  rintro ⟨s,m⟩
  have h := prod_lift (s := tunes f s) fun j _ =>
    ((lift_attach p g j).pow m).div (.const (m.factorial : KC)) (fun _ _ => (fact m).low.ne_zero)
  refine (h.mono (Set.subset_univ _)).congr fun a ha => ?_
  rw [chorus, riders, Finset.prod_map, (Prod.mk.inj ha.2).1, (Prod.mk.inj ha.2).2]

theorem lift_curtain : Lifts (fun a => curtain f (q a) (k a) (w a)) := by
  apply LiftsOn.glue (fun r a => ((q a).2, k a) = r)
    (fun r => ((p.snd.pair n).eq (.const r)).detect) (fun _ _ => ⟨_,rfl⟩)
  rintro ⟨s,m⟩
  have h := LiftsOn.sum (s := tunes f s) fun j _ =>
    (LiftsOn.const (m : KC)).mul (lift_attach p g j)
  refine (h.mono (Set.subset_univ _)).congr fun a ha => ?_
  rw [curtain, riders, Finset.sum_map, (Prod.mk.inj ha.2).1, (Prod.mk.inj ha.2).2]
  simp only [nsmul_eq_mul]

end
end

/-!
## Profile recipes

Construction of the kit. Invert local responses; keep all costs
small compared with the eventual ink fee.
-/

open ZoomCalc Spool Stress Glider

variable [Request] [Design] [Forecast] [Zoom]
variable {f : Gateway}

/-- Small saving at each twist; covers cubic-glint fees.
We include a factor 1/2 from the phase equation. -/
def dropFee (f : Gateway) : K := mon f.c.twistFee / 2

/-- Leading factor of i times the twist sum, apart from Gaussian. -/
def spark (q : Book f) (τ : f.Txn) (y : K) (j : f.Glider) : KC :=
  dropFee f * (third f τ * flash q j y)

/-- Two-column response at each seat. -/
def music (q : Book f) : Stereo f where
  tone := sound f
  gain d :=
    t0 f.toFoundry (.inr d) *
      chorus f (f.portAt d.1) (f.times d.1) (spark q (.inr d) (stool f d.1)) *
      third f (.inr d)

/-- Real coefficient of detuning response. -/
def light (q : Book f) (j : f.Glider) : K :=
  2 * (f.c.volume (point f j.1 f.hole)).re * dropFee f *
    (flash q j f.hole).normSq

/-- The recipe book, independent of the launch and of any
small displacement of the primary-wave normalization. -/
def recipes (q : Book f) : Kit f where
  pot d := (t0 f.toFoundry (.inl d) * third f (.inl d)^2)⁻¹
  boost := light q
  widthD j := 2 * (dye q j f.hole).re
  ink := (music q).row (mon (inkFee f.c))
  widthE a := curtain f (f.portAt a) (f.times a) (fun j => dye q j (stool f a))

theorem drop_exact (f : Gateway) : ExactPrice f.c.twistFee (dropFee f) := by
  unfold dropFee; zprice []

theorem real_volume (c : Chance) (z : Place) : ((c.volume z).re : KC) = c.volume z := by
  rw [Chance.volume, KC.ofK_re]

variable [Geo.MeridianTheory]
variable (u : f.Usable) {q : Book f} (h : q.Pilot)
include u h

theorem spark_low (τ y j) : Low (2 * f.c.twistFee) (spark q τ y j) :=
  ((drop_exact f).ofK.low.mul ((Moment.third_cost u.won τ).ofK.low.mul
    (flash_low u h j y))).mono (by xpay f.c.y.pos [])

theorem music_ready : (music q).Ready (6 * f.c.η) where
  gain d :=
    (((exact_t0 u.won.seed _).ofK.low.mul (chorus_low (f.times_le d.1)
      (fun j _ => spark_low u h (.inr d) _ j))).mul (Moment.third_cost u.won _).ofK.low).mono
      (by xpay f.c.y.pos [])
  tone a i := (center_view u a).timbre_low u i
  tone_lift := lift_sound u
  gain_lift := by
    have t := lifts_t0 u.won.portable
    have m : Lifts (third f) := Moment.lifts u.won _
    unfold music
    apply LiftsOn.mul _ (LiftsOn.id.inr.post m).ofK
    apply (LiftsOn.id.inr.post t).ofK.mul
    apply lift_chorus (LiftsOn.id.fst.post (Press.lift_portAt u.won.good u.won.portable.aim))
      (LiftsOn.id.fst.post (Press.lift_times u.won.portable.aim))
    exact (LiftsOn.const _).mul ((LiftsOn.id.fst.inr.post m).ofK.mul
      ((LiftsOn.id.snd.pair (LiftsOn.id.fst.fst.post (lift_stool u))).post (lift_flash u h)))

private theorem light_cost (j) :
    Price (-(toll f.c)) (light q j) ∧ Low (toll f.c) (light q j) := by
  let z := point f j.1 f.hole
  have v := volume_exact u (z := z) ((point_color ..).act u)
  have v' : ExactPrice 0 (f.c.volume z).re := by zprice [v, real_volume f.c z]
  have t : ExactPrice 0 (2 : K) := by zprice []
  have e := (t.mul v').mul (drop_exact f)
  exact ⟨(e.price.mul (flash_price u h j _).normSq).mono (by xpay f.c.y.pos []),
    (e.low.mul (flash_low u h j _).normSq).mono (by xpay f.c.y.pos [])⟩

omit u h [Request] [Design] [Forecast] [Geo.MeridianTheory] in
private theorem bright_two : Bright 2 :=
  Bright.of_shadow (by simpa only [map_ofNat] using Shadows.real (2 : ℝ)) (show (2 : ℝ) ≠ 0 from two_ne_zero)

omit h [Geo.MeridianTheory] in
theorem pot_exact (q : Book f) (d) : ExactPrice 0 ((recipes q).pot d) := by
  simpa [recipes] using ((exact_t0 u.won.seed (.inl d)).mul ((Moment.third_cost u.won (.inl d)).pow 2)).inv

omit [Geo.MeridianTheory] in
theorem emit_gold (a) : Gold ((recipes q).widthE a) :=
  Gold.sum (crew_nonempty ..) fun _ _ => (dye_gold u.geometry h ..).pos_nsmul (f.times_pos a)

theorem recipes_good : (recipes q).Good where
  lift_pot := by
    apply ((LiftsOn.id.inl.post (lifts_t0 u.won.portable)).mul
      ((LiftsOn.id.inl.post (Moment.lifts u.won 3)).pow 2)).inv
    intro d _
    exact mul_ne_zero (exact_t0 u.won.seed _).low.ne_zero
      (pow_ne_zero _ (Moment.third_cost u.won _).low.ne_zero)
  lift_boost := by
    let y (j : f.Glider) := point f j.1 f.hole
    have v : Lifts (fun j => f.c.volume (y j)) :=
      u.rig.rock.vol.lifts.comp ((LiftsOn.id.fst.pair (.const _)).post (lift_point u))
        (fun _ _ => active_rock ((point_color ..).act u))
    exact (((LiftsOn.const _).mul v.re).mul (.const _)).mul
      ((LiftsOn.id.pair (.const _)).post (lift_flash u h)).normSq
  lift_widthD :=
    (LiftsOn.const _).mul ((LiftsOn.id.pair (.const _)).post (dye_lift u.geometry h)).re
  lift_ink := Stereo.row_lift _ u.won (music_ready u h) _
  lift_widthE :=
    lift_curtain (Press.lift_portAt u.won.good u.won.portable.aim)
      (Press.lift_times u.won.portable.aim)
      ((LiftsOn.id.snd.pair (LiftsOn.id.fst.post (lift_stool u))).post (dye_lift u.geometry h))
  pot d := (pot_exact u q d).price
  boost j := (light_cost u h j).1
  low j := (light_cost u h j).2
  det j :=
    let g := dye_gold u.geometry h j f.hole
    ⟨mul_pos zero_lt_two g.pos, bright_two.mul g.bright⟩
  gap n e := by
    simp only [recipes, ← mul_sub]
    exact bright_two.mul (dye_gap u.geometry h n e _)
  ink := Stereo.cost _ u.won (music_ready u h)
    ((Price.mon (inkFee f.c)).ofK.mono (by xpay f.c.y.pos []))
  limited a := (emit_gold u h a).limited
  emit a := ⟨(emit_gold u h a).pos, (emit_gold u h a).bright⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Polar
