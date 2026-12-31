module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.LayoutStations
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.LayoutRide
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith

/-!
# Working at a scheduled site

D geometry at a transaction, then a scheduled site with
invoices, then the site in operation, reducing commissioning
to a parabolic clearance criterion.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Layout

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped DPrice KArith

/-!
# Meeting and marking

Two beams in the same transaction meet only near the meeting seat;
both a price-localization and a bound in units of the beam width
are used. This gives margin schedules in which such a meeting
activates the entire transaction at the next larger margin.

Also predict the angle at a meeting from launch depth for the
purpose of marking. This uses a linearized formula and can be
fixed before the precise eikonals.
-/

section

open ZoomCalc Set Pencil RoadRates
open Geo (MeridianTheory Short)

variable [Zoom] [Request] [Design] [Forecast] {c : Chance}

local notation "δ" => c.dSlope
local notation "W" => mon c.beamWidth
local macro "pay" : tactic => `(tactic| eprice [c.y.pos])

theorem dy_width : δ * mon c.bellWidth = W := by
  rw [← mon_add,show c.dWidth + c.bellWidth = c.beamWidth by pay]

structure Rule where
  factor : ℝ
  enough : 1 ≤ factor

namespace Rule
variable (r : Rule)

/-- Radius of successive tube margins, in beam widths. -/
def width (n : ℕ) := 10000 * (1000*r.factor)^n

def band (c : Chance) (n : ℕ) := K.real (r.width n) * mon c.beamWidth

def cush : K := K.real r.factor

section
omit [Zoom] [Request] [Design] [Forecast]

theorem mono : Monotone r.width :=
  fun _ _ h => mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by karith [r.enough]) h) (by norm_num)

theorem width_lower (n) : 10000 ≤ r.width n := by
  simpa [width] using r.mono (Nat.zero_le n)

end

theorem step (n) : r.band c (n+1) = (1000*r.cush)*r.band c n := by
  unfold band width cush
  rw [pow_succ]
  simp only [map_mul,map_pow,map_ofNat]
  karith

theorem band_mono : Monotone (r.band c) :=
  fun _ _ h => mul_le_mul_of_nonneg_right (K.real_strictMono.monotone (r.mono h)) (mon_pos _).le

theorem band_lower (n) : 10000*W ≤ r.band c n :=
  mul_le_mul_of_nonneg_right
    (by simpa only [map_ofNat] using K.real_strictMono.monotone (r.width_lower n)) (mon_pos _).le

theorem pos (n) : 0 < r.band c n :=
  (mul_pos (by norm_num) (mon_pos _)).trans_le (r.band_lower n)

theorem exact (n) : ExactPrice c.beamWidth (r.band c n) := by
  have e : 0 < r.width n := (by norm_num : (0:ℝ)<10000).trans_le (r.width_lower n)
  simpa [band] using (ExactPrice.real e.ne').mul (ExactPrice.mon c.beamWidth)

omit [Request] [Design] [Forecast] in
theorem cush_ge : 1 ≤ r.cush := by
  simpa [cush] using K.real_strictMono.monotone r.enough

end Rule

namespace Launch
variable (l : Launch c)

def crest := l.d.seat 2 + l.top
def gradient := l.d.k * (δ*l.u)
def fan (x) := l.d.seat 3 + (x - l.crest)*l.gradient⁻¹
def shade (x) := bump (1000*W) (x-l.crest)

theorem shade_price (x) : Price 0 (l.shade x) := bump_price ..

theorem fan_hol {S} : Hol l.fan S :=
  (Hol.const _).add ((Hol.id.sub (.const _)).mul (.const _))

theorem shade_hol [ElemTheory] (r : c.Room) (x) :
    Hol l.shade (disc c.loWidth x) :=
  (bump_hol ((show Low c.beamWidth (1000*W) by zprice []).mono r.beam_lo.le)
    (x-l.crest)).comp (Hol.id.sub (.const _)) (fun y e =>
      by rw [mem_disc,sub_sub_sub_cancel_right]; exact e)

namespace Family
variable {I T : Type} [Reps I T] {S : Set I} {L : I → Launch c} (F : Family S L)
include F

theorem start : LiftsOn (fun i => (L i).start) S :=
  (F.frame.seat.apply 3).sub ((LiftsOn.const δ).mul F.u)

variable [MeridianTheory] [Short] [ArcTheory] [GenericTheory] [TransferTheory] [FilterTheory]

theorem crest : LiftsOn (fun i => (L i).crest) S :=
  (F.frame.seat.apply 2).add F.top

theorem gradient : LiftsOn (fun i => (L i).gradient) S :=
  F.frame.k.mul ((LiftsOn.const δ).mul F.u)

theorem shade {x} (hx : LiftsOn x S) : LiftsOn (fun i => (L i).shade (x i)) S :=
  (hx.sub F.crest).post (lifts_bump _)

theorem fan (e : ∀ i ∈ S, (L i).gradient ≠ 0) {x} (hx : LiftsOn x S) :
    LiftsOn (fun i => (L i).fan (x i)) S :=
  (F.frame.seat.apply 3).add ((hx.sub F.crest).mul (F.gradient.inv e))

end Family
end Launch

namespace Load.Safe
variable {l : Load c} (h : l.Safe)
include h

theorem u_exact : ExactPrice 0 l.u :=
  ⟨h.price_u,ExactPrice.one.low.of_abs_le
    (by rw [abs_one]; exact h.lower.trans (le_abs_self _))⟩

theorem start_gap : Price (0.19*c.ω) (l.start-l.d.seat 3) := by
  rw [Launch.start,sub_sub_cancel_left]
  dprice c.y.pos [h.price_u]

theorem gradient : ExactPrice c.dWidth l.gradient := by
  unfold Launch.gradient; zprice [h.k,h.u_exact]

theorem fan_maps (x) : MapsTo l.fan (disc c.loWidth x) (disc c.yCore (l.fan x)) := by
  intro y e
  rw [mem_disc,Launch.fan,Launch.fan,add_sub_add_left_eq_sub,
    ← sub_mul,sub_sub_sub_cancel_right]
  zprice [show High (c.yCore+c.dWidth) (y-x) from e,h.gradient]

omit h in
theorem shade_support {x} (a : l.shade x ≠ 0) :
    |x-l.crest| < 2*(1000*W) :=
  bump_support (mul_pos (by norm_num) (mon_pos _)) a

omit h in
theorem shade_price {x} (a : l.shade x ≠ 0) :
    Price c.beamWidth (x-l.crest) :=
  Price.of_abs_le (by zprice []) ((shade_support a).le.trans (le_abs_self _))

theorem shade_seat {x} (a : l.shade x ≠ 0) :
    Price c.bellWidth (l.fan x-l.d.seat 3) := by
  rw [Launch.fan,add_sub_cancel_left]
  dprice c.y.pos [shade_price a,h.gradient]

theorem entry (r : Rule) {x} (a : l.shade x ≠ 0) :
    c.Bed x ∧ (l.arrow (r.band c)).tube 1 (x,l.start) := by
  have b : c.Bed x := by
    have d := shade_price a
    rw [Launch.crest,← sub_sub] at d
    exact c.bed_zero.step (by rw [sub_zero]; dprice c.y.pos [d,h.centered,h.top_price])
  let z := (x-l.d.seat 2, -(δ*l.u))
  have e : l.E z = x-l.crest := by
    rw [l.E_top,Launch.turn,Launch.crest]
    simp [z,sub_sub]
  refine ⟨b,0,deck_zero,z,⟨?_,?_⟩,?_⟩
  · change Price _ (-(δ*l.u))
    dprice c.y.pos [h.price_u]
  · rw [e]
    refine .of_le ((shade_support a).le.trans (le_trans ?_ (r.band_lower 1)))
    karith [show 0 < W from mon_pos _]
  · simp [Bench.scene,Bench.base,z,Launch.start,sub_eq_add_neg]

variable {z : Plane}

theorem linearE (px : Price (0.45*c.ω) z.1) (py : Price c.bellWidth z.2) :
    Price (2*c.bellWidth) (l.E z - z.2*l.gradient) := by
  rw [Launch.E,Launch.gradient]
  convert px.mono (by pay) |>.add
    (show Price (2*c.bellWidth) (l.d.k*(z.2^2*2⁻¹)) by zprice [h.k,py]) using 1
  karith

end Load.Safe

def Hit (c : Chance) (z : Plane) :=
  Price (0.45*c.ω) z.1 ∧ |z.2| ≤ 10*mon c.bellWidth

theorem Hit.y {z} (m : Hit c z) : Price c.bellWidth z.2 :=
  Price.of_abs_le (by zprice []) (m.2.trans (le_abs_self _))

namespace Load
variable {l : Load c} {k : K} {z : Plane}

theorem Safe.k_bound (h : l.Safe) : |l.d.k| ≤ 2 := by
  rw [abs_le]
  constructor <;> karith [abs_le.mp h.curve]

theorem Safe.hit (h : l.Safe) (u : l.u ≤ 20) (m : Hit c z) :
    |l.E z| ≤ 500*W := by
  have d := ((h.linearE m.1 m.y).high (by pay)).abs_lt (ExactPrice.mon c.beamWidth).low
  rw [abs_of_pos (mon_pos _)] at d
  have a : |z.2*l.gradient| ≤ 400*W := by
    rw [Launch.gradient,abs_mul,abs_mul,abs_mul,abs_of_pos (mon_pos _),
      abs_of_pos (zero_lt_one.trans_le h.lower),← dy_width]
    rw [show 400*(δ*mon c.bellWidth) = (10*mon c.bellWidth)*(2*(δ*20)) by karith]
    have dy := mon_pos c.bellWidth
    have dx := mon_pos c.dWidth
    have du := h.lower
    gcongr
    · exact m.2
    · exact h.k_bound
  rw [abs_le]
  constructor <;>
    karith [abs_lt.mp d,abs_le.mp a,show 0 < W from mon_pos _]

namespace View
variable [MeridianTheory] [ArcTheory] [Short] [ElemTheory]
variable (w : l.View k z) (ρ : ℕ → K)
include w

theorem foot_gap :
    Price (drift c) ((l.arrow ρ).foot (l.d.scene k z)-l.crest - l.E z) := by
  have d := w.ticket_drift (w.back_mem 0)
  rw [w.back_label,l.E_top] at d
  change Price _ (_ - (_ + _ * (l.v (l.back z 0))^2 / _)) at d
  rw [(w.w_zero (w.back_mem 0)).mp w.launch_zero,zero_pow (by decide),mul_zero,
    zero_div,add_zero] at d
  rw [Arrow.foot,w.path ρ,Launch.crest,Bench.scene]
  change Price _ (l.d.seat 2+_-(l.d.seat 2+_)-_)
  rw [add_sub_add_left_eq_sub]
  exact d.sub_symm.sub_trans (w.ticket_drift w.mem)

theorem prediction (px : Price (0.45*c.ω) z.1) (py : Price c.bellWidth z.2) :
    Price (c.yCore+1.9*κ*c.ω)
      ((l.d.scene k z).2 - l.fan ((l.arrow ρ).foot (l.d.scene k z)) - k) := by
  rw [Bench.scene,Prod.snd_add,Bench.base,Launch.fan,sub_right_comm,
    add_sub_right_comm]
  dsimp only
  rw [add_sub_cancel_right,add_sub_add_left_eq_sub]
  have d := ((w.foot_gap ρ).mono (by pay)).sub_trans (w.linearE px py)
  have p := d.sub_symm.div w.gradient.low
  rw [div_eq_mul_inv,sub_mul,mul_inv_cancel_right₀ w.gradient.low.ne_zero] at p
  exact p.mono (by eprice [c.y.pos,w.room.2])

end View

theorem Safe.marked [MeridianTheory] [ArcTheory] [Short] [ElemTheory]
    (h : l.Safe) (r : Rule) (u : l.u ≤ 20) (hk : c.DeckY k) (m : Hit c z) :
    (l.arrow (r.band c)).tube 1 (l.d.scene k z) ∧
    l.shade ((l.arrow (r.band c)).foot (l.d.scene k z)) = 1 := by
  have d := h.hit u m
  have p : 0 < W := mon_pos _
  have a : l.Line (r.band c 1) z :=
    ⟨m.y.mono (by pay), Fuzzy.of_le (by karith [d,p,r.band_lower (c := c) 1])⟩
  have w := h.line_view (r.exact _) hk a
  refine ⟨⟨k,hk,z,a,rfl⟩,bump_plateau (by positivity) ?_⟩
  have f := ((w.foot_gap (r.band c)).high (by pay)).abs_lt (ExactPrice.mon c.beamWidth).low
  rw [abs_of_pos p,abs_lt] at f
  rw [abs_le]
  constructor <;> karith [p,f,abs_le.mp d]

end Load

/-! ## Meet two, find all -/

namespace Bill
variable (b : Bill c)

structure Sent (r : Rule) : Prop extends b.Good where
  centered : Price c.threshold (b.d.seat 2-center c)
  lower (i) : 1 ≤ b.u i
  upper (i) : b.u i ≤ 20
  gap {i j} : i ≠ j → 1 ≤ r.cush * |b.u i - b.u j|

def arrow (r : Rule) (i : Index) := (b.load i).arrow (r.band c)
abbrev err (i) := (b.load i).E

theorem err_diff (z : Plane) (i j) :
    b.err i z - b.err j z = (b.u i - b.u j)*(b.d.k*δ*z.2) := by
  simp only [err,Launch.E,load]; karith

def Near (c : Chance) (z : Plane) :=
  Price c.beamWidth z.1 ∧ Price c.bellWidth z.2

theorem Near.form {z} (p : Near c z) : High (form c) z :=
  (p.1.high (by pay)).pair (p.2.high (by pay))

variable [MeridianTheory] [ArcTheory] [Short]

namespace Sent
variable {b} {r} (h : b.Sent r)
include h

theorem safe (i) : (b.load i).Safe :=
  ⟨h.load i,h.lower i,h.centered⟩

variable {q : Plane} {i j : Index} {n : ℕ}

theorem local_pair {z} (ne : i ≠ j)
    (a : (b.load i).Line (r.band c n) z)
    (d : (b.load j).Line (r.band c n) z) :
    Near c z ∧ ∀ l, (b.load l).Line (r.band c (n+1)) z := by
  have x : Price c.beamWidth (b.err i z) := a.price (r.exact n)
  have y : Price c.beamWidth (b.err j z) := d.price (r.exact n)
  constructor
  · have k : ExactPrice 0 b.d.k := (h.safe i).k
    have u : Price 0 (b.u i) := (h.safe i).price_u
    have e := x.sub y
    rw [b.err_diff] at e
    have ang : Price c.bellWidth z.2 := by
      rw [← mul_assoc] at e
      have cl := (h.sep ne).mul (k.low.mul (ExactPrice.mon c.dWidth).low)
      have r := e.div cl
      rw [mul_div_cancel_left₀ _ cl.ne_zero] at r
      exact r.mono (by pay)
    refine ⟨?_,ang⟩
    change Price _ (z.1 + b.d.k * (δ*b.u i*z.2+z.2^2 * 2⁻¹)) at x
    dprice c.y.pos [x,ang,u,k]
  intro l
  refine ⟨a.narrow_y,Fuzzy.of_le ?_⟩
  have p : 0 ≤ r.cush := zero_le_one.trans r.cush_ge
  have i₀ : |b.err i z| ≤ 2*r.band c n := a.margin.two_mul (r.pos n).le
  have j₀ : |b.err j z| ≤ 2*r.band c n := d.margin.two_mul (r.pos n).le
  have e := mul_le_mul_of_nonneg_left
    ((abs_sub (b.err i z) (b.err j z)).trans (add_le_add i₀ j₀)) p
  rw [b.err_diff,abs_mul,← mul_assoc] at e
  have t := (le_mul_of_one_le_left (abs_nonneg _) (h.gap ne)).trans e
  have s : |b.u l - b.u i| ≤ 20 := by
    rw [abs_le]; constructor <;> karith [h.upper l,h.upper i,h.lower i,h.lower l]
  have f := (abs_add_le (b.err l z - b.err i z) (b.err i z))
  rw [sub_add_cancel,b.err_diff,abs_mul] at f
  refine (f.trans (add_le_add (mul_le_mul s t (abs_nonneg _) (by norm_num)) i₀)).trans ?_
  rw [r.step]
  have p₀ : 0 < r.band c n := r.pos n
  karith [le_mul_of_one_le_left p₀.le r.cush_ge,p₀]

theorem unpack (a : (b.arrow r i).tube n q) :
    (b.load i).Line (r.band c n) (b.d.localize q) ∧
      ∃ k, c.DeckY k ∧ q = b.d.scene k (b.d.localize q) := by
  obtain ⟨k,hk,z,u,rfl⟩ := a
  have e := h.safe i
  rw [show b.d = (b.load i).d from rfl,
    (b.load i).d.localize_scene e.valid hk (e.short (e.line_mem (r.exact n) u))]
  exact ⟨u,k,hk,rfl⟩

theorem crossing (ne : i ≠ j)
    (a : (b.arrow r i).tube n q) (d : (b.arrow r j).tube n q) :
    Near c (b.d.localize q) ∧ ∀ l, (b.arrow r l).tube (n+1) q := by
  obtain ⟨u,k,p,t⟩ := h.unpack a
  obtain ⟨s,g⟩ := h.local_pair ne u (h.unpack d).1
  exact ⟨s,fun l => ⟨k,p,b.d.localize q,g l,t⟩⟩

end Sent

omit [MeridianTheory] [ArcTheory] [Short] in
theorem tube_mono (r i) {q n m} (e : n ≤ m) (a : (b.arrow r i).tube n q) :
    (b.arrow r i).tube m q :=
  Load.tube_mono a (r.band_mono e)

end Bill
end

/-!
# The plan of the layout site

The pieces that do not require the precise D rays: the building
site and schedule of transactions and their launches and weights.
We show how to fill in arrows using the single-transaction theory.
-/

section

open ZoomCalc Set RoadRates
open J hiding Plane
open Pencil (Plane)
open Geo (MeridianTheory Short)
open scoped Matrix

variable [Zoom] [Request] [Design] [Forecast]

section
variable {c : Chance} {t y z : K}

theorem ap_step (a : c.d.Ap c.b t y) (e : Price c.η (z-y)) : c.d.Ap c.b t z :=
  a.perturb (mon_pos _).le (ExactPrice.mon _).low
    (e.high (show c.f * Dial.room c.m < c.η by eprice [c.y.pos]))

theorem ap_deck (a : c.d.Ap c.b t y) (h : c.DeckY z) : c.d.Ap c.b t (y+z) := by
  obtain ⟨w,e,rfl⟩ := h; exact a.turn e

end

structure Site extends Press where
  key : StampKey toPress.register
  inside : toPress.Inside → Front
  hole : K
  peak : toPress.Inside → K
  pip : toPress.Inside → K → K
  seat : toPress.Txn → K
  bell : toPress.Txn → K → K
  vel : Index → ℝ
  weight : Index → ℝ
  size : toPress.Txn → K
  shift : toPress.Txn → K
  rule : Rule

namespace Site
variable (s : Site)

abbrev front : s.Carrier → Front := Sum.elim s.outside.front s.inside
abbrev choir : Choir := ⟨.of s.Carrier,s.front⟩

abbrev x (τ : s.Txn) := s.xSlot (s.stop τ)
abbrev loc (τ : s.Txn) : Plane := (s.x τ,s.seat τ)
def point (τ : s.Txn) := ![0,0,s.x τ,s.seat τ]
abbrev d (τ : s.Txn) := Bench.spot s.c (s.point τ)

def u τ i := K.real (s.vel i)+s.shift τ
def w τ i := s.size τ*K.real (s.weight i)

abbrev launch (l : s.Leaf) : Launch s.c := ⟨s.d l.1,s.u l.1 l.2⟩

def bids : s.Leaf → K := Classical.epsilon fun t =>
  Lifts t ∧ ∀ l, IntK (t l / s.c.y.time.coarse) ∧
    Price s.c.ω (heft s.c (t l) - s.w l.1 l.2)

variable (g : s.Needles)

def owed (τ : s.Txn) := s.bill (fun i => (s.front i).tone) (fun i => (g i).tone) τ

/-- Invoice in spatial phase, in absolute coordinates. -/
def fee (τ) (q : Plane) :=
  s.bill (fun i => (s.front i).space q) (fun i => (g i).space q) τ + s.whistle τ q.1

abbrev ask (τ : s.Txn) : Bill s.c where
  d := s.d τ
  u := s.u τ
  w := s.w τ
  approx i := s.bids (τ,i)
  owed := s.owed g τ
  target z := s.fee g τ (s.loc τ + z)

abbrev load (l : s.Leaf) := (s.ask g l.1).load l.2

def dummy : s.Needles := fun _ => ⟨0,0,0⟩

abbrev foundry : Foundry where
  toPress := s.toPress
  key := s.key
  inside := s.inside
  hole := s.hole
  peak := s.peak
  pip := s.pip
  seat := s.seat
  bell := s.bell
  shade l := (s.launch l).shade
  fan l := (s.launch l).fan
  vel := s.vel
  weight := s.weight
  size := s.size
  stretch τ := (s.d τ).stretch
  shift := s.shift
  start l := (s.launch l).start
  first i := (s.ask s.dummy (.inl i)).arrow s.rule

abbrev gate : Gateway where
  toFoundry := s.foundry
  g := g
  more i := (s.ask g (.inr i)).arrow s.rule

theorem arrow (l) : (s.gate g).arrow l = (s.ask g l.1).arrow s.rule l.2 := by
  rcases l with ⟨i|i,j⟩
  · change (s.ask s.dummy (.inl i)).arrow _ j = (s.ask g (.inl i)).arrow _ j
    simp only [ask,owed,fee,Press.bill_inl]
  · rfl

theorem use_load (l) :
    (s.gate g).arrow l = (s.load g l).arrow (s.rule.band s.c) :=
  s.arrow g l

theorem ripple (τ q) : (s.gate g).ripple τ q =
    (∑ i, ((s.gate g).arrow (τ,i)).chirp.space q) - s.fee g τ q := by
  rw [Gateway.ripple,Road.space,s.read_cost,neg_sub,fee,sub_sub]
  rfl

/-- First checks on a site (excluding clearance). -/
structure Open : Prop where
  valid : s.c.Valid
  outside : s.outside.External s.c
  good : s.Good 0
  sound : s.choir.Sound s.c
  key : s.key.Good s.c.wall
  pins : s.foundry.Pins
  banners : s.foundry.Banners
  reach {τ y} : s.bell τ y ≠ 0 → ∃ z, s.c.DeckY z ∧
    |y-s.seat τ-z| ≤ 10*mon s.c.bellWidth
  seat_flag (a b) : (s.front (s.carrierAt a)).flag (s.seat (.inr (a,b))) ≠ 0
  pocket (τ) : s.c.d.Ap s.c.b 520 (s.seat τ)
  physical : Gen.Physical s.vel s.weight {b | ∀ i, (b i).natAbs ≤ s.c.m.v 241.49}
  cubic : ∑ i, s.weight i * s.vel i ^ 3 ≠ 0
  size (τ) : ExactPrice 0 (s.size τ)
  shift (τ) : Price 0 (s.shift τ)
  lower (τ i) : 1 ≤ s.u τ i
  upper (τ i) : s.u τ i ≤ 20
  gap {i j} : i ≠ j → 1 ≤ s.rule.factor * |s.vel i - s.vel j|
  twins (a) : s.seat (.inr (a,true)) = s.seat (.inr (a,false)) ∧
    Low 0 (s.shift (.inr (a,true)) - s.shift (.inr (a,false)))
  lift_aim : Lifts s.aim
  lift_peak : Lifts s.peak
  lift_pip : Lifts (Function.uncurry s.pip)
  lift_seat : Lifts s.seat
  lift_bell : Lifts (Function.uncurry s.bell)
  lift_size : Lifts s.size
  lift_shift : Lifts s.shift

theorem tone (g) : (s.gate g).road.toneS.Balanced s.pay := by
  intro τ
  rw [s.read_cost]
  change s.owed g τ - ∑ i, ((s.gate g).arrow (τ,i)).chirp.tone = 0
  simp only [s.arrow]
  exact sub_eq_zero.mpr (s.ask g τ).tone_sum.symm

open ZoomCalc.LiftsOn renaming id → lid

namespace Open
variable {s} (o : s.Open)
include o

theorem middle (τ) : s.Middle (s.x τ) := o.good.middle _

theorem lift_loc : Lifts s.loc :=
  ((Press.lift_stop o.good o.lift_aim).post o.good.lift_x).pair o.lift_seat

theorem quote : Lifts s.bids ∧ ∀ l, IntK (s.bids l / s.c.y.time.coarse) ∧
    Price s.c.ω (heft s.c (s.bids l) - s.w l.1 l.2) :=
  Classical.epsilon_spec (quote_family o.valid ((lid.fst.post o.lift_size).mul
    (lid.snd.standard (fun i => K.real (s.weight i)))))

theorem u (τ i) : Price 0 (s.u τ i) :=
  (Price.real _).add (o.shift _)

theorem w (τ i) : ExactPrice 0 (s.w τ i) := by
  simpa only [add_zero,Site.w] using (o.size τ).mul (ExactPrice.real (o.physical.nonzero i))

theorem sep (τ) {i j} (e : i ≠ j) : Low 0 (s.u τ i - s.u τ j) := by
  rw [Site.u,Site.u,add_sub_add_right_eq_sub, ← map_sub]
  exact (ExactPrice.real (sub_ne_zero.mpr (o.physical.distinct.ne e))).low

theorem cush (τ) {i j} (e : i ≠ j) :
    1 ≤ s.rule.cush * |s.u τ i - s.u τ j| := by
  rw [Site.u,Site.u,add_sub_add_right_eq_sub, ← map_sub,abs_eq_max_neg,
    ← map_neg, ← K.real_strictMono.monotone.map_max]
  simpa only [Rule.cush,map_mul,map_one,abs_eq_max_neg] using
    K.real_strictMono.monotone (o.gap e)

theorem moments (τ) : ∑ i, s.w τ i = 0 ∧ ∑ i, s.w τ i * s.u τ i = 0 ∧
    ∑ i, s.w τ i * s.u τ i ^ 2 = 0 := by
  unfold Site.w Site.u
  simp only [mul_assoc, ← Finset.mul_sum]
  simp only [add_sq, mul_add, show ∀ x y z : K, x*(2*y*z)=x*y*(2*z) from
    fun _ _ _ => by karith, Finset.sum_add_distrib, ← Finset.sum_mul,
    ← map_pow, ← map_mul, ← map_sum,o.physical.first,o.physical.mass,
    o.physical.second,map_zero,zero_mul,add_zero,mul_zero,and_self]

theorem sc (τ) : Bench.Scoped s.c (s.point τ) :=
  (o.middle τ).exactPrice.price.high (by eprice [s.c.y.pos])

theorem family [MeridianTheory] : Bench.Family univ s.d := by
  refine Bench.family_focus o.valid ?_ (fun τ _ => o.sc τ) true (.const 0) (by norm_num)
  exact .pi fun i => by
    fin_cases i
    · exact .const 0
    · exact .const 0
    · exact o.lift_loc.fst
    · exact o.lift_seat

theorem ap (l) {k y} (hk : s.c.DeckY k) (e : Price (narrow s.c) y) :
    s.c.d.Ap s.c.b 520 ((s.launch l).d.seat 3 + k + y) := by
  change s.c.d.Ap _ _ (s.seat l.1 + k + y)
  refine ap_step (ap_deck (o.pocket l.1) hk) ?_
  rw [add_sub_cancel_left]; exact e.mono (by eprice [s.c.y.pos])

theorem valid_front (i) : (s.front i).Sound s.c := o.sound.valid i

variable [MeridianTheory] [ArcTheory]

theorem sized (i) : (s.front i).Sized s.c := by
  have r (j : s.Carrier) : ∃ t, (s.front j).freq = s.c.mz * s.circuit.qty (t,1) := by
    rcases j with j | j
    · exact ⟨_,o.pins.freq (.inl j)⟩
    · exact ⟨_,o.pins.freq (.inr (j,.wire))⟩
  refine (o.valid_front i).sized o.valid ?_
  obtain ⟨t,e⟩ := r i
  rw [e,mul_div_cancel_left₀ _ o.valid.mz_pos.ne']
  exact o.good.qty_ratio o.valid _

theorem launch (l) : (s.launch l).Good := by
  have h := Bench.tangent o.valid (o.sc l.1)
  exact ⟨h,(h.curve ((o.pocket l.1).pocket_of_one_le o.valid.regular
    (mon_pos _).le (by norm_num))).trans (by norm_num),o.u _ _⟩

theorem seed : s.foundry.Seed where
  physical := o.physical
  cubic := o.cubic
  size := o.size
  stretch τ := by
    let l := s.launch (τ,lead)
    have h : l.Good := o.launch _
    change ExactPrice _ l.d.stretch
    unfold Bench.stretch
    zprice [h.h_exact,h.k,h.ruler_exact]
  shift := o.shift
  twins a := by
    have e := o.twins a
    refine ⟨e.1,?_,e.2⟩
    apply congrArg (fun u => (Bench.spot s.c u).stretch)
    rw [Site.point,Site.point,e.1]
    rfl

variable [Short] [GenericTheory] [TransferTheory] [FilterTheory]

theorem lift_stretch : Lifts s.foundry.stretch :=
  o.family.k.neg.mul (o.family.h.div (o.family.axes.entry 2 3)
    (fun i h => (o.family.good i h).ruler_exact.low.ne_zero))

end Open

/-! ## Sending the invoices -/

end Site
open T.Glide (Turn)

section
omit [Request] [Design] [Forecast]

variable {I : Type} (w : Word I)

theorem dot_price {f} {p : ℝ} (h : ∀ i, w i ≠ 0 → Price p (f i : K)) :
    Price p (w.dot f) :=
  Price.sum fun i hi => by
    simp only [zsmul_eq_mul]
    exact ((Price.intCast _).mul (h i (Finsupp.mem_support_iff.mp hi))).mono (by simp)

theorem dot_turn {f} (h : ∀ i, Turn (f i)) : Turn (w.dot f) := by
  rw [Turn, map_dot (fun x => x / (2*K.pi)) (fun _ _ => add_div ..)]
  exact Gateway.word_int w h

theorem dot_hol {S : Set Plane} {f : I → Plane → K}
    (h : ∀ i, w i ≠ 0 → Hol (f i) S) :
    Hol (fun x => w.dot (f · x)) S :=
  Hol.sum fun i hi => by
    simp only [zsmul_eq_mul]
    exact (Hol.const _).mul (h i (Finsupp.mem_support_iff.mp hi))

end

namespace Site

structure Order (s : Site) (g : s.Needles) : Prop extends s.Open where
  nails : s.Nails g

abbrev range (s : Site) (τ : s.Txn) := disc (form s.c) (s.loc τ)

theorem mem_range (s : Site) (τ) {z} (p : High (form s.c) z) : s.loc τ + z ∈ s.range τ := by
  rwa [range,mem_disc,add_sub_cancel_left]

namespace Order
variable {s : Site} {g} (o : s.Order g)
include o
variable {τ : s.Txn}

local macro "rate" : tactic => `(tactic|eprice [s.c.y.pos])

theorem mild {q} (e : q ∈ s.range τ) : Price (0.01*s.c.ω) q.1 := by
  have m : Price (s.c.ω*0.275) (s.loc τ).1 := (o.middle τ).exactPrice.price
  dprice s.c.y.pos [m,show Price (form s.c) (q.1 - (s.loc τ).1)
    from (mem_disc.mp e).price.1]

theorem deck (τ) {z} (d : s.c.DeckY z) :
    ∃ k, Turn k ∧ ∀ q ∈ s.range τ, s.fee g τ (q+(0,z)) = s.fee g τ q + k := by
  choose t h e using (fun i => o.nails.deck i _ d)
  obtain ⟨z,d,rfl⟩ := d
  refine ⟨_,dot_turn (s.pay.coin τ) h,?_⟩
  rintro ⟨x,y⟩ m
  simp only [fee, Press.bill, fun i => (o.valid_front i).space_deck d]
  have p : Price _ x := o.mild m
  simp only [Prod.mk_add_mk,add_zero,fun i => e i x y p]
  rw [add_right_comm _ (s.whistle _ _),add_assoc _ _ ((s.pay.coin τ).dot t),
    ← Word.dot_add]
  rfl

theorem footprint {i} (hi : s.pay.coupon τ i ≠ 0) {q} (p : q ∈ s.range τ) :
    (s.front i).Footprint s.c q := by
  have d := (o.mild p).mono (show s.c.flagFee ≤ _ by rate)
  have y : Price s.c.flagFee (q.2-s.seat τ) := (mem_disc.mp p).price.2.mono (by rate)
  rcases τ with τ|⟨a,b⟩
  · exact (hi rfl).elim
  rw [s.coupon_ne] at hi
  subst i
  exact ⟨d,_,o.seat_flag a b,y⟩

theorem front_hol {i} (h : s.pay.coupon τ i ≠ 0) :
    Hol (s.front i).space (s.range τ) :=
  ((o.valid_front i).space_hol (o.footprint h (mem_disc_self ..))).mono
    fun _ p => mem_disc.mpr ((mem_disc.mp p).mono (by rate))

theorem glider_hol (τ i) : Hol (g i).space (s.range τ) :=
  (o.nails.hol i _ _ (o.mild (τ := τ) (mem_disc_self ..))).mono
    fun _ p => mem_disc.mpr ((mem_disc.mp p).mono (by rate))

theorem fee_hol (τ) : Hol (s.fee g τ) (s.range τ) := by
  refine ((dot_hol _ (fun _ => o.front_hol)).add
    (dot_hol _ (fun i _ => o.glider_hol τ i))).add ?_
  rcases τ with i | i
  · simp only [Press.whistle,Kiosk.signal,div_eq_mul_inv]
    exact ((Hol.const _).mul (Hol.id.fst.sub (.const _))).mul (.const _)
  · exact .const _

theorem whistle {q} (p : q ∈ s.range τ) :
    Price (-3*s.c.ω) (s.whistle τ q.1 - s.whistle τ (s.loc τ).1) := by
  rcases τ with i | i
  · rw [Press.whistle,Kiosk.signal,Kiosk.signal, ← sub_div, ← mul_sub,
      sub_sub_sub_cancel_right]
    have lo := o.valid.annFee_exact.low.mono o.valid.annFee_hi
    have slim := lo.mono (show _ ≤ s.c.ω by rate)
    exact ((((Price.natCast _).add Price.one).sqrt.mul (mem_disc.mp p).price.1).div
      (slim.mul (ExactPrice.mon _).low)).mono (by rate)
  · simp only [Press.whistle,Pi.zero_apply,sub_self]; exact .zero

variable [MeridianTheory] [ArcTheory]

theorem drift {q} (p : q ∈ s.range τ) :
    Price (-3*s.c.ω) (s.fee g τ q - s.fee g τ (s.loc τ)) := by
  rw [fee,fee,add_sub_add_comm,Press.bill,Press.bill,add_sub_add_comm,
    ← Word.dot_sub, ← Word.dot_sub]
  refine ((dot_price _ ?_).add (dot_price _ ?_)).add (o.whistle p)
  · intro i hi
    exact ((o.front_hol hi).price_sub_of_difZ
      (fun _ m _ => (o.sized i).space (o.footprint hi m))
      p (mem_disc_self ..) (mem_disc.mp p).price).mono (by rate)
  · intro i _
    exact ((o.glider_hol τ i).price_sub_of_difZ
      (fun _ m v => o.nails.speed i _ _ v (o.mild m))
      p (mem_disc_self ..) (mem_disc.mp p).price).mono (by rate)

theorem cheap (τ) : Price (-3*s.c.ω) (s.owed g τ) :=
  (dot_price _ (fun i _ => (o.sized i).tone_price.mono (by
    have t : s.c.db ≤ s.c.ω := by rate
    have e : geo s.c.y ≤ s.c.ω := by rate
    karith [t,e,Layout.rate s.c]))).add
    (dot_price _ (fun i _ => (o.nails.pitch i).mono (by rate)))

theorem sent (τ) : (s.ask g τ).Sent s.rule where
  leg i := o.launch (τ,i)
  sep := o.sep τ
  unit := o.w τ
  sum := (o.moments τ).1
  first := (o.moments τ).2.1
  second := (o.moments τ).2.2
  approx i := (o.quote.2 (τ,i)).1
  round i := (o.quote.2 (τ,i)).2
  mesh := Press.bill_coarse o.valid (fun i => (o.valid_front i).tone_int) o.nails τ
  cheap := o.cheap τ
  hol := (o.fee_hol τ).comp ((Hol.const _).add Hol.id) (fun _ => s.mem_range τ)
  drift := fun h => by
    simp only [add_zero]
    exact o.drift (s.mem_range τ h)
  centered := o.middle τ
  lower := o.lower τ
  upper := o.upper τ
  gap := o.cush τ

end Order

open ZoomCalc.LiftsOn renaming id → lid

namespace Order
variable {s : Site} {g} (o : s.Order g)
include o

theorem pay : s.pay.Portable := Press.pay_portable o.good o.lift_aim

theorem owed : Lifts (s.owed g) :=
  (o.pay.coupon.word_dot (lid.snd.post o.sound.tone)).add
    (o.pay.coin.word_dot (lid.snd.post o.nails.tone))

theorem fee : Lifts (Function.uncurry (s.fee g)) :=
  (((lid.fst.post o.pay.coupon).word_dot
    ((lid.snd.pair lid.fst.snd).post o.sound.space)).add
    ((lid.fst.post o.pay.coin).word_dot
      ((lid.snd.pair lid.fst.snd).post o.nails.space))).add
      ((lid.fst.pair lid.snd.fst).post (Press.lift_whistle o.good))

variable [MeridianTheory] [ArcTheory]

theorem family : Bill.Family univ (s.ask g) where
  good τ _ := (o.sent τ).toGood
  frame := o.toOpen.family
  u := .pi fun _ => (LiftsOn.const _).add o.lift_shift
  approx := .pi fun _ => (lid.pair (.const _)).post o.quote.1
  owed := o.owed
  target := (lid.fst.pair ((lid.fst.post o.lift_loc).add lid.snd)).post o.fee

variable [Short]

theorem safe (l) : (s.load g l).Safe := (o.sent l.1).safe _

theorem rays [ElemTheory] [T.Glide.PocketTheory] (l) :
    ((s.gate g).arrow l).Ready (s.gate g).road (s.foundry.start l) := by
  rw [s.use_load]
  exact (o.safe l).ready _ (fun _ d _ => o.ap l d) s.rule.exact _ rfl rfl

theorem shades [ElemTheory] : s.foundry.Shades where
  start l := (o.safe l).start_gap
  shade l := (s.launch l).shade_price
  hol l := (s.launch l).shade_hol o.valid.room
  fan l _ := (s.launch l).fan_hol
  maps l := (o.safe l).fan_maps
  seat := fun {l} => (o.safe l).shade_seat

variable [GenericTheory] [TransferTheory] [FilterTheory]

theorem loads {I T : Type} [Reps I T] {l : I → s.Leaf} (p : Lifts l) :
    Load.Family univ (s.load g ∘ l) :=
  (o.family.reindex p.fst (mapsTo_univ ..)).load p.snd

theorem portable : s.foundry.Portable where
  aim := o.lift_aim
  peak := o.lift_peak
  pip := o.lift_pip
  seat := o.lift_seat
  bell := o.lift_bell
  shade := (o.loads lid.fst).launch.shade lid.snd
  fan := (o.loads lid.fst).launch.fan (fun q _ => (o.safe q.1).gradient.low.ne_zero) lid.snd
  size := o.lift_size
  stretch := o.lift_stretch
  shift := o.lift_shift
  start := (o.loads lid).launch.start

theorem travel [ElemTheory] : (s.gate g).Portable := by
  constructor <;> simp only [s.use_load]
  · exact (o.loads lid).tone
  · exact (o.loads lid.fst).space lid.snd _
  · exact (o.loads lid.fst).bell lid.snd _
  · exact (o.loads lid.fst).path lid.snd.fst _ lid.snd.snd
  · exact (o.loads lid.fst).cadence lid.snd _
  · exact (o.loads lid.fst).badge lid.snd _

end Order
end Site

end

/-!
# The site in operation

Meeting clearance and delivering payments.
-/

open ZoomCalc Set RoadRates
open J hiding Plane
open Pencil (Plane)
open Geo (MeridianTheory Short)
open scoped Matrix

variable [Zoom] [Request] [Design] [Forecast]

namespace Site
open T.Glide (Turn PocketTheory)
variable (s : Site) (g : s.Needles)

abbrev scene (τ) := (s.d τ).scene

theorem scene_x (τ k z) : (s.scene τ k z).1 - s.x τ = z.1 := add_sub_cancel_left ..

theorem scene_y (τ k z) : (s.scene τ k z).2 - s.seat τ - k = z.2 := by
  rw [sub_sub]; exact add_sub_cancel_left ..

theorem scene_loc (τ k z) :
    s.scene τ k z = s.loc τ + z + (0,k) :=
  Prod.ext (add_zero _).symm (add_right_comm ..)

theorem two : ∃ i j : s.Leg, i ≠ j := by
  have h := s.register.three
  exact ⟨⟨0,by omega⟩,⟨1,by omega⟩,fun e => Nat.zero_ne_add_one _ (congrArg Fin.val e)⟩

structure Snap (τ : s.Txn) (k : K) (z : Plane) : Prop extends s.Order g where
  deckY : s.c.DeckY k
  line (i : s.Leg) : (s.load g (τ,i)).Line (s.rule.band s.c s.c.wall) z

theorem tube (l) {n m q} (h : n ≤ m) :
    ((s.gate g).arrow l).tube n q → ((s.gate g).arrow l).tube m q := by
  rw [s.arrow]; exact Bill.tube_mono _ _ _ h

variable [MeridianTheory] [ArcTheory] [Short]
variable {s} {g}

namespace Order
variable (o : s.Order g)
include o

theorem braided (t x y) : (s.gate g).road.Braided s.c.wall t x y where
  solo := o.sound.solo
  mono := fun _ => s.tube g _
  clears := by
    intro n τ _ h
    obtain ⟨a,b,e,r,u,tr,tu,eq,p,q⟩ := h.pair
    have pa := s.tube g _ (show r ≤ n-1 by omega) p
    have pb := s.tube g _ (show u ≤ n-1 by omega) q
    rw [s.arrow] at pa pb
    obtain ⟨m,d⟩ := (o.sent τ).crossing e pa pb
    refine Gateway.clears_of_halo o.good o.valid.room (o.valid.room.beam_halo m.1) ?_
    intro i
    rw [s.arrow]
    rw [show n-1+1 = n by omega] at d
    exact d i

theorem snap {τ q} (h : (s.gate g).Cross τ q) :
    ∃ k z, q = s.scene τ k z ∧ s.Snap g τ k z := by
  have e (i) := h i
  simp only [s.arrow] at e
  obtain ⟨k,d,r⟩ := ((o.sent τ).unpack (e lead)).2
  exact ⟨_,_,r,o,d,fun i => ((o.sent τ).unpack (e i)).1⟩

theorem entry {l x} (h : s.foundry.shade l x ≠ 0) :
    s.c.Bed x ∧ ((s.gate g).arrow l).tube 1 (x,s.foundry.start l) := by
  rw [s.use_load]; exact (o.safe l).entry s.rule h

variable [ElemTheory]

theorem marked (τ i) {k z} (d : s.c.DeckY k) (p : Hit s.c z) :
    ((s.gate g).arrow (τ,i)).tube 1 (s.scene τ k z) ∧
      s.foundry.shade (τ,i) (((s.gate g).arrow (τ,i)).foot (s.scene τ k z)) = 1 := by
  rw [s.use_load]; exact (o.safe _).marked s.rule (o.upper τ i) d p

theorem back {τ q} (p : (s.gate g).Precise τ (q : Plane).1) (e : s.bell τ q.2 ≠ 0) (i) :
    ((s.gate g).arrow (τ,i)).tube 1 q ∧
      s.foundry.shade (τ,i) (((s.gate g).arrow (τ,i)).foot q) = 1 := by
  obtain ⟨k,d,h⟩ := o.reach e
  obtain ⟨z,rfl⟩ : ∃ z, q = s.scene τ k z := ⟨_,(add_sub_cancel ..).symm⟩
  rw [s.scene_y] at h
  refine o.marked τ i d ⟨?_,h⟩
  rw [← s.scene_x τ k z]; exact p

theorem seat_cross (τ) : (s.gate g).Cross τ (s.loc τ) := by
  have e : Hit s.c 0 := ⟨.zero,by
    rw [Prod.snd_zero,abs_zero]
    exact mul_nonneg (by norm_num) (mon_pos _).le⟩
  intro i
  have p := (o.marked τ i deck_zero e).1
  rw [s.scene_loc,add_zero,show (0,0) = (0:Plane) from rfl,add_zero] at p
  exact s.tube g _ (s.c.m.pos (by decide +kernel)) p

end Order

namespace Snap
variable {τ k z} (h : s.Snap g τ k z)
include h

theorem near : Bill.Near s.c z := by
  obtain ⟨i,j,e⟩ := s.two
  exact ((h.sent τ).local_pair e (h.line i) (h.line j)).1

theorem step {w r}
    (m : s.scene τ k r ∈ (s.gate g).road.cellXY w (s.scene τ k z)) :
    s.Snap g τ k r :=
  ⟨h.toOrder,h.deckY,fun i =>
    (h.safe _).line_cell (s.rule.exact _) (h.line i)
      ((Load.scene_cell (s.gate g).road rfl rfl w).mp m)⟩

theorem view (i) : (s.load g (τ,i)).View k z :=
  (h.safe _).line_view (s.rule.exact _) h.deckY (h.line i)

theorem sees {u} (p : tailXY u = s.scene τ k z) (i) :
    (s.load g (τ,i)).Sees k z u :=
  (h.safe _).sees (s.rule.exact _) h.deckY (h.line i) p

theorem space (i) :
    ((s.gate g).arrow (τ,i)).chirp.space (s.scene τ k z) =
      (s.load g (τ,i)).phase z := by
  rw [s.use_load]; exact (h.view i).space _

theorem delivery (w) : ∃ b, Turn b ∧
    Hol ((s.gate g).ripple τ) ((s.gate g).road.cellXY w (s.scene τ k z)) ∧
    ∀ q ∈ (s.gate g).road.cellXY w (s.scene τ k z),
      Price (10*s.c.ω) ((s.gate g).ripple τ q - b) := by
  obtain ⟨b,t,d⟩ := h.deck τ h.deckY
  let invoice := s.ask g τ
  let U := {r | s.Snap g τ k r}
  let P := fun r => (∑ i, (invoice.load i).phase r) - invoice.target r - b
  have HP : Hol P U :=
    ((Hol.sum (fun i _ => (h.safe (τ,i)).phase_hol.mono
      (fun _ e => (e.view i).mem))).sub
        ((h.sent τ).hol.mono (fun _ e => e.near.form))).sub (.const _)
  let pull := fun q => q - (s.d τ).base k
  have sc (q) : s.scene τ k (pull q) = q := add_sub_cancel ..
  have eq {q} (e : s.Snap g τ k (pull q)) : (s.gate g).ripple τ q = P (pull q) := by
    conv_lhs => rw [← sc q,s.ripple]
    simp only [e.space]
    rw [s.scene_loc,d _ (s.mem_range τ e.near.form), ← sub_sub]
  have m : MapsTo pull ((s.gate g).road.cellXY w (s.scene τ k z)) U :=
    fun _ p => h.step (w := w) (by rwa [sc])
  refine ⟨-b,?_,(HP.comp (Hol.id.sub (.const _)) m).congr
    (fun _ p => (eq (m p)).symm),?_⟩
  · rw [Turn,neg_div]; exact t.neg
  · intro q p
    have n := near (m p)
    rw [eq (m p),sub_neg_eq_add]
    unfold P; rw [sub_add_cancel]
    exact (h.sent τ).pays n.1 n.2

end Snap

abbrev amount (s : Site) (g : s.Needles) (l : s.Leaf) := (s.load g l).mass
abbrev askWeight (s : Site) (l : s.Leaf) := s.w l.1 l.2
def unit (s : Site) (g : s.Needles) (u : KV 4) (l : s.Leaf) :=
  s.c.brass⁻¹ • ((s.gate g).arrow l).chirp.momentum s.c u

omit [MeridianTheory] [ArcTheory] [Short] in
theorem amount_tempo (s : Site) (g : s.Needles) (l) :
    ((s.gate g).arrow l).chirp.tempo s.c / s.c.brass = s.amount g l := by
  rw [s.use_load,Load.mass_eq]

omit [Short] in
theorem Order.cost (o : s.Order g) (l) :
    Price s.c.ω (s.amount g l - s.askWeight l) :=
  (o.sent l.1).accuracy _

theorem charge {l k z u} (p : (s.load g l).Sees k z u) :
    s.unit g u l = s.amount g l • (s.load g l).cov z := by
  rw [unit,s.use_load,p.momentum,smul_smul,mul_comm]
  rfl

variable [PocketTheory]

theorem Snap.planar {τ k z u} (h : s.Snap g τ k z)
    (p : tailXY u = s.scene τ k z) (i) : (s.gate g).PlanarAt τ u i := by
  let l := (τ,i)
  let r := (s.load g l).cov z
  let m := s.amount g l
  have w := h.sees p i
  have exact : ExactPrice 0 m := w.heavy
  have e : (s.gate g).leg τ u i = m • (Bench.spot s.c u).screen r := by
    rw [Gateway.leg, ← Matrix.mulVec_smul]
    change _ *ᵥ (s.unit g u (τ,i)) = _
    rw [charge w,Matrix.mulVec_smul]
  constructor
  · rw [e]
    change Price (0.18*s.c.ω) (m * long s.c u r - s.askWeight l)
    have c := exact.price.mul (w.close_charge (h.near.2.mono (by eprice [s.c.y.pos])))
    rw [zero_add,mul_sub,mul_one] at c
    exact c.sub_trans ((h.cost l).mono (by eprice [s.c.y.pos]))
  · rw [e,Pi.smul_apply]
    dsimp only [r,l]
    rw [w.bearing.axis,smul_zero]
  · rw [e,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,
      mul_div_mul_left _ _ exact.low.ne_zero]
    exact w.close_tilt h.near.2

theorem Order.exchange [ElemTheory] (o : s.Order g) {τ q}
    (p : (s.gate g).Cross τ q) : (s.gate g).Exchange τ q := by
  obtain ⟨k,z,rfl,h⟩ := o.snap p
  have x := s.scene_x τ k z
  exact {
    seat := ⟨_,h.deckY,(s.scene_y τ k z).symm ▸ h.near.2⟩
    radial := x.symm ▸ h.near.1
    planar := fun _ => h.planar
    small := fun w => by
      obtain ⟨_,t,_,b⟩ := h.delivery w
      exact ⟨_,t,b⟩
    hol := fun w => by
      obtain ⟨_,_,d,_⟩ := h.delivery w
      exact d
    fan := fun e i => by
      rw [s.use_load]
      exact ⟨_,h.deckY,(h.view i).prediction _ (by rw [← x]; exact e) h.near.2⟩
  }

end Site

/-! ## Parabolic clearance criterion

It suffices to test snapshots using parabolic propagation, with
arbitrary bounded spread in normalized depth comparisons (one per
station). Test on parabolas of unit curvature; actual curvature
drops out of both the tests and propagation here.
-/

abbrev raster (c : Chance) := 2*κ*c.ω
abbrev grain (c : Chance) := mon (raster c)

/-- Velocity scattering (twice the discriminant). -/
def scatter {I : Type} (w : Word I) (a v : I → K) :=
  w.dot fun i => w.dot fun j => a i * a j * (v i - v j)^2

namespace Site
variable (s : Site)

local notation "δ" => s.c.dSlope

structure Print where
  t : K
  y : K
  X : s.Stop → K

def margin := 12 * K.real (s.rule.width s.c.wall) * grain s.c

namespace Print
variable {s} (p : s.Print)

def angle (τ) := saw s.c (p.y-s.seat τ)

def velocity (l : s.Leaf) := s.u l.1 l.2 + p.angle l.1 / δ

structure Hit (l : s.Leaf) : Prop where
  heard (i) : s.pay.coupon l.1 i ≠ 0 → (s.front i).Outer s.c (p.t,p.y)
  deck : s.c.DeckY (p.y-s.seat l.1-p.angle l.1)
  travel : Price (narrow s.c) (p.angle l.1)
  error : |p.X (s.stop l.1) + (p.velocity l)^2 - (s.u l.1 l.2)^2| ≤ s.margin

def Tight := ∀ a b, |p.X a - p.X b| ≤ 1

structure Fair : Prop where
  finite : {l | p.Hit l}.Finite
  gaps (ℓ : s.register.Label) : ℓ.D ≠ 0 → ℓ.Clear → ℓ.D.len ≤ s.c.m.v 241.49 →
    (∀ l, ℓ.D l ≠ 0 → p.Hit l) →
    Low (0.075*s.c.ω) (ℓ.D.dot s.askWeight) ∧
      ((∃ l n, ℓ.D = Finsupp.single l n) ∨
        Low (0.001*s.c.ω) (scatter ℓ.D s.askWeight p.velocity))

end Print

def Fair := ∀ p : s.Print, p.Tight → p.Fair

/-! ### Restoring the geometry -/

abbrev print (u : KV 4) (t : K) : s.Print where
  t := t
  y := u 3
  X i := (u 2-s.xSlot i)*2/keel s.c u/δ^2

theorem Open.tight {s : Site} (o : s.Open) {u} (t) (h : Low 0 (keel s.c u)) :
    (s.print u t).Tight := by
  intro a b
  simp only [← sub_div, ← sub_mul, sub_sub_sub_cancel_left]
  have p : High 0 ((s.xSlot b-s.xSlot a)*2/keel s.c u/s.c.dSlope^2) := by
    dprice s.c.y.pos [h,(o.good.spread b).sub_trans (o.good.spread a).sub_symm]
  simpa only [abs_one] using (p.abs_lt ExactPrice.one.low).le

theorem margin_mul :
    s.margin*δ^2 = 12 * s.rule.band s.c s.c.wall := by
  unfold margin Rule.band
  rw [mul_assoc,sq, ← mon_add, ← mon_add,
    show raster s.c + (s.c.dWidth+s.c.dWidth) = s.c.beamWidth by eprice [], mul_assoc]

abbrev raw (u : KV 4) (t) (l) := δ*(s.print u t).velocity l

def Live (g) (u) (t) (l) :=
  ((s.gate g).arrow l).tube s.c.wall (tailXY u) ∧
    (s.gate g).road.Heard l.1 t (u 3)

open T.Glide (PocketTheory)
namespace Order
variable [MeridianTheory] [ArcTheory] [Short] [PocketTheory]
variable {s} {g} (o : s.Order g)
include o
variable {u : KV 4} {t : K}

theorem read {l} (h : s.Live g u t l) :
    (s.print u t).Hit l ∧
    ∃ p, Bearing s.c u p (s.raw u t l) ∧ s.unit g u l = s.amount g l • p := by
  obtain ⟨a,heard⟩ := h
  rw [s.use_load] at a
  obtain ⟨k,hk,z,n,e⟩ := a
  have v := (o.safe l).sees (s.rule.exact _) hk n e
  have φ := congrArg Prod.snd ((s.load g l).d.localize_scene
    o.valid hk (v.short v.mem))
  rw [← e] at φ
  change (s.print u t).angle l.1 = z.2 at φ
  have V : δ*(s.print u t).velocity l = (s.load g l).v z := by
    rw [Print.velocity,φ,mul_add,mul_div_cancel₀ _ (mon_pos _).ne']
    rfl
  refine ⟨⟨heard,?_,?_,?_⟩,_,by rw [raw,V]; exact v.bearing,charge v⟩
  · rw [φ]
    change s.c.DeckY ((tailXY u).2-_-_)
    rw [sub_right_comm,e,Bench.scene,Prod.snd_add,add_sub_cancel_right]
    change s.c.DeckY (s.seat l.1+k-_); rwa [add_sub_cancel_left]
  · rw [φ]; exact v.angle_y
  have x : u 2-s.xSlot (s.stop l.1) = z.1 := by
    change (tailXY u).1 - _ = _
    rw [e]; exact s.scene_x ..
  let K₀ := keel s.c u
  let R := z.1 + K₀*(((s.load g l).v z)^2 - (δ*s.u l.1 l.2)^2)/2
  let B := s.rule.band s.c s.c.wall
  have p : 0 < B := s.rule.pos _
  have d : |R - (s.load g l).E z| < |B| :=
    (v.residual.high (by eprice [s.c.y.pos])).abs_lt (s.rule.exact _).low
  rw [abs_of_pos p] at d
  have rb : |R| ≤ 3*B := by
    have f := abs_add_le (R - (s.load g l).E z) ((s.load g l).E z)
    rw [sub_add_cancel] at f
    karith [f,d,n.margin.two_mul p.le]
  have δ2 := pow_pos (mon_pos s.c.dWidth) 2
  have kl : 1/2 ≤ K₀ := by karith [abs_le.mp v.near_one]
  have kp : 0 < K₀ := (by norm_num : (0:K) < 1/2).trans_le kl
  rw [← mul_le_mul_iff_left₀ δ2,s.margin_mul,
    ← mul_le_mul_iff_left₀ kp]
  convert show |2*R| ≤ 12*B*K₀ by
    rw [abs_mul, abs_of_pos (by norm_num : (0:K)<2)]
    karith [rb, mul_le_mul_of_nonneg_left kl p.le] using 1
  have step (a) : |a| *δ^2*K₀ = |a*δ^2*K₀| := by
    rw [abs_mul,abs_mul,abs_of_pos δ2,abs_of_pos kp]
  rw [step]
  congr 1
  change ((u 2 - s.xSlot (s.stop l.1))*2/K₀/δ^2+_-_)*_*_ = _
  rw [x,sub_mul,add_mul,div_mul_cancel₀ _ δ2.ne',sub_mul,add_mul,
    div_mul_cancel₀ _ kp.ne']
  unfold R; rw [← V]; karith

theorem finite (f : s.Fair) (u t) : {l | s.Live g u t l}.Finite := by
  rcases ({l | s.Live g u t l}).eq_empty_or_nonempty with e | ⟨l,h⟩
  · rw [e]; exact finite_empty
  obtain ⟨_,_,b,_⟩ := o.read h
  exact (f _ (o.tight t b.k_exact.low)).finite.subset fun _ d => (o.read d).1

theorem sparse (f : s.Fair) (t x y) {n} (h : n ≤ s.c.wall) :
    (s.gate g).road.Sparse n t x y where
  gliders := o.good.halo_finite o.valid.room _
  leaves := (o.finite f ![0,0,x,y] t).subset fun _ d => ⟨s.tube g _ h d.1,d.2⟩

abbrev scale (c : Chance) (u) := -((stretch c u)^2/2)

theorem coupling {i j} (h : s.Live g u t i) (k : s.Live g u t j) :
    Price (0.403*s.c.ω) (pair s.c u (s.unit g u i) (s.unit g u j) -
      (scale s.c u * δ^2) * (s.askWeight i * s.askWeight j *
      ((s.print u t).velocity i - (s.print u t).velocity j)^2)) := by
  obtain ⟨_,p,b,r⟩ := o.read h
  obtain ⟨_,q,a,v⟩ := o.read k
  rw [r,v,pair,Matrix.mulVec_smul,smul_dotProduct,dotProduct_smul,
    smul_eq_mul,smul_eq_mul, ← mul_assoc (s.amount g i)]
  have wi : ExactPrice 0 (s.askWeight i) := o.w _ _
  have wj : ExactPrice 0 (s.askWeight j) := o.w _ _

  let P := -((stretch s.c u)^2 * (s.raw u t i - s.raw u t j)^2/2)
  have d : Price (0.403*s.c.ω) (pair s.c u p q - P) := by
    rw [show _ - P = _ from sub_neg_eq_add _ _]
    exact b.pair_est a
  have e : Price 0 P := by
    unfold P; dprice s.c.y.pos [b.travel,a.travel,b.exact]
  rw [show scale s.c u * _ * _ = s.askWeight i * s.askWeight j * P by
    unfold scale P raw; karith]
  change Price _ (_ * pair s.c u p q - _)
  dprice s.c.y.pos [d,e,o.cost i,o.cost j,wi,wj]

theorem radius (w : Word s.Leaf) (h : ∀ i, w i ≠ 0 → s.Live g u t i) :
    Price (0.403*s.c.ω) ((s.gate g).interval u w -
      (scale s.c u * δ^2) * scatter w s.askWeight (s.print u t).velocity) := by
  change Price _ (pair s.c u (w.dot (s.unit g u)) (w.dot (s.unit g u)) - _)
  rw [map_dot (pair s.c u · (w.dot (s.unit g u))) (fun _ _ => add_dotProduct ..),
    scatter,map_dot (_ * ·) (fun _ _ => mul_add ..), ← Word.dot_sub]
  refine dot_price _ fun i hi => ?_
  rw [Pi.sub_apply,map_dot (pair s.c u _) (fun _ _ => by
    rw [pair,Matrix.mulVec_add,dotProduct_add]; rfl),
    map_dot (_ * ·) (fun _ _ => mul_add ..), ← Word.dot_sub]
  exact dot_price _ fun j hj => o.coupling (h _ hi) (h _ hj)

omit [Short] [PocketTheory] in
theorem energy (w : Word s.Leaf) :
    Price s.c.ω ((s.gate g).energy w - w.dot s.askWeight) := by
  rw [Gateway.energy, ← Word.dot_sub]
  refine dot_price _ fun i _ => ?_
  change Price _ (((s.gate g).arrow i).chirp.tempo s.c / s.c.brass - _)
  rw [s.amount_tempo]; exact o.cost _

theorem clear (f : s.Fair) : (s.gate g).Clear := by
  intro u t ℓ n c len live
  change ∀ i, ℓ.D i ≠ 0 → s.Live g u t i at live
  obtain ⟨i,h⟩ := Finsupp.support_nonempty_iff.mpr n
  obtain ⟨_,_,b,_⟩ := o.read (live i (Finsupp.mem_support_iff.mp h))
  obtain ⟨e,d⟩ := (f _ (o.tight t b.k_exact.low)).gaps ℓ n c len
    (fun i h => (o.read (live i h)).1)
  constructor
  · change Low (0.075*s.c.ω) _
    dprice s.c.y.pos [o.energy ℓ.D,e]
  refine d.imp_right fun r => ?_
  change Low (0.402*s.c.ω) _
  have p : ExactPrice 0 (scale s.c u) := by zprice [b.exact]
  dprice s.c.y.pos [p,r,o.radius _ live]

end Order

variable [MeridianTheory] [ArcTheory] [Short] [PocketTheory] [ElemTheory]
variable [GenericTheory] [TransferTheory] [FilterTheory]
variable {s}

theorem Order.won {g} (o : s.Order g) (f : s.Fair) : (s.gate g).Won where
  good := o.good
  nails := o.nails
  orchestra := o.sound
  keyed := Gateway.keyed o.valid o.outside o.key o.nails o.pins o.sound
    (fun l => (o.rays l).freq)
  pay := o.pay
  bound := s.bound
  tone := s.tone g
  braided := o.braided
  sparse := o.sparse f
  portable := o.portable
  travel := o.travel
  banners := o.banners
  shades := o.shades
  seed := o.seed
  pins := o.pins
  rays := o.rays
  exchange := o.exchange
  entry := o.entry
  back := o.back
  seat_cross := o.seat_cross
  seat_flag := o.seat_flag
  clear := o.clear f

theorem Open.commissions (o : s.Open) (f : s.Fair) : s.foundry.Commissions :=
  fun g h => ⟨_,Order.won (g := g) ⟨o,h⟩ f⟩

end Site

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Layout
