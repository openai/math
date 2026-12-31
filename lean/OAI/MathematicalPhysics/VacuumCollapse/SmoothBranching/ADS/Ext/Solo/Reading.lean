module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Solo.Digit.Rebook
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen.BLinkCompilerEquations
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Solo.Chord

/-!
# Reading the inversion equation

Given a coupon, work in the slab at one fixed hard lane and a fixed
choice of mask slot time. Use the fixed point equation at its
single Fourier mode. Over the slab this gives an exact prescription,
virtual or secular, with seed obtained from the one chosen lane.

Translate the calibration data:

* use the boosted matrix and density; account for the signed volume;
* pass to canonical-phase fields; for a degree complementary to a
  singleton this includes both phase payment and enhancement;
* match the algebraic and chord operations including TT drive;
* cancel the ticket cost and, pointwise for virtual channels, any
  remaining phase ratio.

Dark slots work by vanishing: no window calibration needed there.

We also treat an array of slots at common mask parameter. Geometry
and slot timing compare exactly; apart from variations in the weights
the fields of coefficients going into the prescription are rigid. This
lets us activate the stencil estimates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Solo

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section
namespace Digit

open ZoomCalc Pen DSL PoseChart ZoomCalc.KC
open WZ (Slip Coupon Leaf)
open scoped Matrix

variable [Zoom] {s : Staff} {a : Seat} {u : Slip s} {r : Stave.Gear}

local notation "p" => u.snap
local notation "d" => a.chart u.snap
local notation "k" => u.k
local notation "C" => a.stage u
local notation "Scope" => PoseChart.domain d k

variable [Chief]
section

variable {t : Ticket s} {c : Coupon u} {v : K} {I : Finset u.Leaves}

open Finset Pen.Armor

local notation "Q" => a.anchor t.i v
local notation "X" => a.actual u.snap t.i v
local notation "L" => t.line a c v
local notation "cm" => a.cm u.snap t.i v
local notation "live" => u.snap.live a.e t.i Q
local notation "B" => t.band a u
variable {y : K4}

local notation "Frm" => PoseChart.boostFrame d
local notation "dest" => PoseChart.hit d

local notation "W" => u.snap.weights a.e t.i Q
local notation "sg" => Leaf.sign u.neg
local notation "A" => aim t a u v
local notation "win" => winOf t a u v

local notation "newY" => plainY a t c v
local notation "newF" => plainF a t c v

/-- Equations needed from the compiler. -/
structure Pats (u : Slip s) : Prop where
  pilot (m) : u.pilot m = (Armor.hard u.k u.snap u.ct m).pilot u.k u.snap .hard
  write : u.device.write = Armor.write u.snap
  page : u.device.page = Armor.page u.snap

/-! ## Single mode -/

open Axis (Window Rail)

private def feed (u : Slip s) (m : K) (I : Finset u.Leaves) : MF :=
  fun x => u.seed m I (0, x)

omit [Chief] in
private theorem clock_band (κ τ : Clock (Fin 23)) : waveZ κ τ = wave (κ ⬝ᵥ τ) := by
  simp only [waveZ, pairZ_pi, pairZ_k, dotProduct]

omit [Chief] in
private theorem mode (j : Label) (f : MF) :
    Clock.mode (WZ.modulate j f) j.band = f := by
  funext x
  simp only [Clock.mode, WZ.modulate, ← clock_band]
  rw [fourierCoeffZ_modulate (fun _ => f x), sub_self, fourierCoeffZ_zero_index,
    integralZ_const, unitZ_mass, one_smul]

private theorem feed_zero (m) (hI : I.card ≠ 1) : feed u m I = 0 := by
  unfold feed; rw [u.seed_zero _ _ hI]; rfl

private theorem Pats.seed (w : Pats u) (m I) :
    u.seed m I = WZ.modulate (u.label I) (feed u m I) := by
  funext ⟨τ, x⟩
  simp only [WZ.modulate, ← clock_band, feed]
  by_cases hI : I.card = 1
  · obtain ⟨i, rfl⟩ := card_eq_one.mp hI
    simp only [u.seed_singleton, Finset.sum_apply, Finset.smul_sum, Slip.strike, w.write]
    exact sum_congr rfl fun j _ => sum_congr rfl fun e _ => by
      rw [write_pure, u.nib_label]
  · rw [u.seed_zero _ _ hI, Pi.zero_apply, Pi.zero_apply, smul_zero]

namespace Pass

variable (h : Pass r t a c v)
include h

local notation "H" => Armor.hard k p u.ct cm

private theorem mode_has (hi : Proper I) : (H).plan.Has (u.label I).band := by
  rw [hard_plan, hPlan_has_band]
  refine ⟨u.label_proper (wz hi), fun j => (u.label_size I j).trans ?_⟩
  refine hi.2.le.trans ?_
  rw [Leaf.card]; exact h.good.tests

private theorem focus (hl : live) (I) :
    win I ∈ (H).plan.windows (u.label I).band := by
  rw [hard_plan, hPlan_windows]
  refine ⟨a.e, t.i, u.takes h.ticket.batch I, Q, hl, ?_, ?_, a.pin, rfl⟩
  · exact h.fits.clk _ _
  · rw [Seat.cm, sub_self]; exact IntK.zero

variable [Armor.Theory] [Axis.Theory] [ClockTheory]

private theorem answers (w : Pats u) (hl : live) (hi : Proper I) :
    (win I).Answers (c.y cm I) (c.F cm I) (c.y cm I - feed u cm I) := by
  have hy := h.good.saneY cm (wz hi)
  have hf := h.good.saneF cm (wz hi)
  have fixpt := h.good.fp cm (wz hi)
  rw [w.pilot] at hy hf fixpt
  have cal := ((Armor.Theory.jacket h.good.ready).h_primed u.ct cm).cal
  have resp := cal.response (Axis.Plan.basic_of_sane hy) hf (h.mode_has hi) (h.focus hl I)
  have e : c.YMode cm I - u.seed cm I =
      (H).horn.ops.C (c.YMode cm I) - (H).horn.ops.T (c.FMode cm I) := by
    rw [sub_eq_iff_eq_add, add_comm, ← add_sub_assoc]
    exact fixpt
  rw [← e, Clock.mode_sub, Pi.sub_apply, w.seed, Coupon.YMode, Coupon.FMode,
    mode, mode, mode] at resp
  exact resp

end Pass

/-! ## Normalizations for a live slot -/

open Boost _root_.Frame Boost.Frame

local notation "tag" I:max => (t.cost a u I * Scene.enh C I)
local notation "yy" => c.y cm
local notation "ff" => c.F cm
local notation "ww" => win I
local notation "phC" => u.snap.part a.e t.i Q (Label.canon (u.label I))
local notation "pay" => ((Scene.n C ^ 2 * Window.vol ww y)⁻¹)

namespace Pass

variable (h : Pass r t a c v)
include h

private theorem tag_ne (I) : tag I ≠ 0 :=
  mul_ne_zero (h.ticket.cost_ne _) (h.enh_ne _)

private theorem osc (hl : live) (hy : y ∈ Scope) : (ww).e y = phC y :=
  h.box.wave hl (u.label I) a.pin hy

-- Jacobian and volume use the signed determinant; its sign cancels.

private theorem ratio_det (hy : y ∈ Scope) :
    ((ww).vol y)⁻¹ * (Frm y).j.det = ((C).ν y)⁻¹ * (Frm y).fee := by
  rw [← Page.vol_eq, h.volume hy, h.rawvol, Frame.volume]
  have e : (ww).vol y =
      ((Frm y).α ^ 4 : KC)⁻¹ * (Frm y).j.det * ofK (Stave.volume ((p).nom (dest y))) := by
    rw [Frame.det_j, ← ofK_pow, ← ofK_inv, ← ofK_mul, ← ofK_mul]
    rfl
  have h₁ := (h.frame hy).valid.fee_ne
  have h₂ := (h.frame hy).valid.isUnit.ne_zero
  rw [e]
  simp only [mul_inv_rev, mul_assoc]
  rw [mul_left_comm ((Frm y).j.det⁻¹), mul_left_comm ((Frm y).fee⁻¹)]
  rw [inv_mul_cancel₀ h₁, inv_mul_cancel₀ h₂]

variable [PorchTheory]

private theorem jac (hi : Proper I) (hy : y ∈ Scope) : (ww).jac y = (Frm y).j :=
  (h.gallery hi).jac_exact ((d).domain_sub hy)

private theorem value (hi : Proper I) (hy : y ∈ Scope) (f) :
    (ww).metric f y = (Frm y).metric (f (dest y)) := by
  rw [Window.metric, Frame.metric_apply, h.jac hi hy, ← ofK_pow, ← ofK_inv]; rfl

omit h [PorchTheory] [Chief] in
private theorem unit : (phC y)⁻¹ * (tag I * phC y) = tag I := by
  rw [mul_left_comm, inv_mul_cancel₀ ((p).price_part ..).ne_zero, mul_one]

private theorem readY (hl : live) (hi : Proper I) (hy : y ∈ Scope) :
    (ww).Y (yy I) y = tag I • newY I y := by
  rw [Window.Y, h.value hi hy, h.boostY I y, h.osc hl hy, smul_smul, unit]

variable [Cal.ZoomTheory] [EE.Theory] [FolioTheory]

private theorem readF (hl : live) (hi : Proper I) (hy : y ∈ Scope) :
    pay • (ww).F (ff I) y = (tag I * ((C).ν y)⁻¹) • newF I y := by
  rw [Window.F, h.osc hl hy, h.jac hi hy]
  calc
    _ = (((C).n ^ 2)⁻¹ * ((C).ν y)⁻¹ * (phC y)⁻¹) •
        (Frm y).charge (ff I (dest y)) := by
      rw [Frame.charge_apply, smul_smul, smul_smul]
      refine congrArg (· • _) ?_
      rw [mul_inv]
      simp only [mul_assoc]
      rw [mul_left_comm (((ww).vol y)⁻¹), h.ratio_det hy, mul_left_comm ((phC y)⁻¹)]
    _ = _ := by
      rw [h.boostF hy I, smul_smul, mul_assoc (_ * _), unit, smul_smul]
      congr 1
      rw [mul_assoc, mul_assoc, mul_comm _ ((C).n ^ 2)]
      rw [mul_left_comm (((C).ν y)⁻¹),
        inv_mul_cancel_left₀ (pow_ne_zero 2 h.n_exact.ne_zero), mul_comm]

end Pass

/-! ## Virtual equation -/

namespace Pass

variable [PorchTheory] [Cal.ZoomTheory] [EE.Theory] [FolioTheory]
variable [Armor.Theory] [Axis.Theory] [ClockTheory]
variable [SpotTheory]
variable (h : Pass r t a c v)
include h

private theorem via_virtual (w : Pats u) (hi : Virtual I) (hy : y ∈ Scope) :
    newY I y = (C).virtualStep y ((B).total C I y) ((B).gauge I y)
      ((B).iq C I y) (newY I y) (newF I y) := by
  by_cases hl : live
  · have vir : (ww).secular = false :=
      Bool.eq_false_iff.mpr fun ht =>
        h.secular hi (((A I).window_secular k p).mp ht)
    have eqn := (h.answers w hl hi.proper).virtual vir y hy
    apply (smul_right_inj (h.tag_ne I)).mp
    rw [feed_zero cm (Nat.ne_of_gt hi.1), sub_zero, Window.algebraic, Window.slice,
      Window.principal, ite_eq_right (Bool.eq_false_iff.mp vir),
      h.readY hl hi.proper hy, h.m, h.momentum hi, h.gauge hi, h.inverse hi,
      show (ww).fine y = 1 from rfl, one_mul, show (ww).n = (C).n from rfl,
      ← (SW.lin_virtual ..).map_smul, h.readF hl hi.proper hy] at eqn
    rw [eqn, (SW.lin_cut ..).map_smul, (SW.lin_virtual ..).map_smul,
      mul_smul (tag I), ← smul_sub, smul_comm, Scene.virtualStep]
    rfl
  · have hn := (wz hi.proper).1
    rw [h.dark_plainY hl hn hy, h.dark_plainF hl hn hy, Scene.virtualStep,
      (SW.lin_cut ..).map_zero, (SW.lin_virtual ..).map_zero, smul_zero,
      sub_zero, smul_zero]

private theorem virtual_eq (w : Pats u) (hi : Virtual I) (hy : y ∈ Scope) :
    (L).y C I y = (C).virtualStep y ((B).total C I y) ((B).gauge I y)
      ((B).iq C I y) ((L).y C I y) ((L).f C I y) := by
  apply (smul_right_inj (h.cut_exact I y).ne_zero).mp
  rw [← Scene.virtualStep_scale]
  exact h.via_virtual w hi hy

end Pass

/-! ## Null parameters -/

open SW.Rosen (Vec2)

private structure Null (w : Window) (g : Scene) (b : Vec2 KC) (l : KC) : Prop where
  secular : w.secular = true
  amp (y : K4) : w.amp y = g.amp y
  momentum (y : K4) : w.p y = g.mom b l y
  gauge (y : K4) : w.v y = SW.Rosen.gauge l⁻¹
  factor (y : K4) : w.b y = -l⁻¹
  pol (y : K4) : w.h y = g.pols b y

section
omit [Chief]

open SW.Rosen in
private theorem decode (j) {z : ℤ} (hz : z ≠ 0)
    (hv : u.label I = Label.single (Leaf.species j) z) :
    Null ww C ((B).v j) (ofK (z * W (Leaf.species j))) := by
  have ef : (A I).f = .hard t.i (Label.single (Leaf.species j) z) := by rw [← hv]; rfl
  have sec : (A I).f.secular := by rw [ef]; exact ⟨_, _, hz, rfl⟩
  refine ⟨((A I).window_secular k p).mpr sec, (A I).window_amp k p, ?_, ?_, ?_, ?_⟩
  · intro y
    rw [winOf, Aim.window_p, ef, Flavor.model_vertex _ _ _ _ _ hz, Moment.press_single, c_mom]
    rfl
  · intro y
    rw [winOf, Aim.window_v, Moment.gauge, ite_eq_right (Flavor.secular_not_shadow sec), ef,
      Flavor.model_vertex _ _ _ _ _ hz, c_gauge, ofK_inv]
    rfl
  · intro y
    rw [winOf, Aim.window_b _ _ _ _ sec, ef, Flavor.model_vertex _ _ _ _ _ hz, ofK_neg,
      ofK_inv]
    rfl
  · intro y
    funext i
    rw [winOf, Aim.window_h, ef, Flavor.vel_vertex _ _ _ hz, c_pols]
    simp only [c_co]
    rfl

private theorem singleton (j) :
    Null (win {j}) C ((B).v j) ((L).tune j) :=
  decode j (sign_ne _) (u.label_singleton j)

end

private theorem Pass.rest_decode (h : Pass r t a c v) (j) :
    Null (win (rest j)) C ((B).v j) (-(L).tune j) := by
  simpa only [Int.cast_neg, neg_mul, ofK_neg] using!
    (decode (a := a) (t := t) (v := v) j (neg_ne_zero.mpr (sign_ne _)) (h.label_rest j))

/-! ## Reading seed at one vertex -/

-- Diagonal inverse (as in Hard.Portrait).

omit [Chief] in
private theorem boost_inv {β : K} (hb : β ≠ 0) : (boost β)⁻¹ = boost β⁻¹ := by
  apply Matrix.inv_eq_right_inv
  rw [boost, boost, Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one
  simp only [PoseChart.weights]
  split
  · rw [← mul_pow, mul_inv_cancel₀ hb, one_pow]
  · split <;> simp [hb]

omit [Chief] in
private theorem thread_pixel (D : Sheet) (β ν) (vel) (m₁ m₂ : Armor.Moment) (sh j) :
    thread (D.pixel 0 β ν vel m₁ sh) j = thread (D.pixel 0 β ν vel m₂ sh) j := by
  simp only [thread, Axis.Pixel.back, Sheet.pixel]

omit [Chief] in
private theorem sheet_time (z b τ τ') :
    sheet p 0 a.e (z, b, τ) = sheet p 0 a.e (z, b, τ') := rfl

namespace Pass

variable (h : Pass r t a c v)
include h

private theorem back (I y f) :
    ((A I).payload p y).back f = (Frm y).unmetric f := by
  have ij : (Frm y).j⁻¹ = ((A I).payload p y).ijac := by
    change (cmat ((d).jac y))⁻¹ = _
    rw [← cmat_inv, PoseChart.jac, Matrix.mul_inv_rev, boost_inv h.porch.boost.ne_zero,
      ← clipMat_zero_floor ((d).frame y)]
    rfl
  rw [Axis.Pixel.back, Frame.unmetric_apply, ij, ← ofK_pow]
  rfl

local notation "nib" j:max => u.nib j t.i a.e

private theorem ribbon (j) (hy : y ∈ Scope) :
    (Frm y).metric (Armor.ribbon p (nib j) (X y)) =
      (win {j}).amp y • (win {j}).h y (t.word u j) := by
  have eqn : Armor.ribbon p (nib j) (X y) =
      thread ((A {j}).payload p y) (t.word u j) := by
    rw [Armor.ribbon, weave, u.nib_label, Flavor.pixel, Aim.payload]
    have time : sheet p 0 a.e (X y) = sheet p 0 a.e ((A {j}).move p y) :=
      sheet_time _ _ _ _
    rw [show (nib j).wing = a.e from rfl, time]
    exact thread_pixel ..
  rw [eqn, thread, h.back, (h.frame hy).valid.metric_unmetric]
  rfl

private theorem record_price (j) (q) (g : Glyph) (hg : g.Matches ((p).record a.e t.i q)) :
    u.pulse j t.i a.e * u.factor g j t.i a.e * glow p a.e t.i q =
      t.fee a u j * t.seed a u q j := by
  let gg := (p).record a.e t.i q
  simp only [Slip.factor, Ticket.fee, Ticket.seed, tint, reg]
  split
  case isFalse => ring
  rename_i hj
  have b := h.ticket.bills hj
  rw [hg.leg, b.ink, Pi.smul_apply, smul_eq_mul]
  by_cases hne : g.flare = 0
  · rw [← hg.flare, hne, ofK_zero]; split <;> ring
  have wire : t.code (sg j) g.take = t.code (sg j) gg.take := by
    change t.code (sg j) (g.take.1, g.take.2) = _
    rw [hg.pos hne]
    exact b.shift _ (hg.offset hne)
  rw [wire, hg.flare]
  unfold gg
  split <;> ring

variable [Armor.Theory]

local notation "seedPhase" j:max => u.snap.part a.e t.i Q (Label.canon (u.label {j}))

private theorem inscription (w : Pats u) (hl : live) (hy : y ∈ Scope) (j) :
    u.strike cm j t.i a.e (0, dest y) =
      (t.fee a u j * t.seed a u (X y) j * (seedPhase j) y) • Armor.ribbon p (nib j) (X y) := by
  rw [u.strike_eq _ _ h.ticket.batch, w.page]
  have H := Armor.Theory.jacket h.good.ready
  have hn := u.nib_active h.ticket.batch j a.e
  have hq := h.fitsSpot y
  have alive := (h.walk hy).mpr hl
  have m := H.record 0 hn hq alive
  have ins := H.inscription 0 hn hq alive
  have bs :
      (p).baseScalar (nib j).wing (nib j).lane (nib j).label 0 (X y) =
      (seedPhase j) y * glow p a.e t.i (X y) := by
    rw [Snap.baseScalar, dotProduct_zero, wave_zero, one_mul, u.nib_label, h.canonical hl hy]
    rfl
  rw [bs, mul_comm] at ins
  dsimp only
  rw [ins, smul_smul, ← mul_assoc, h.record_price j _ _ m]

variable [SpotTheory]

omit [Armor.Theory] in
private theorem feed_value (w : Pats u) (hy : y ∈ Scope) (j) :
    feed u cm {j} (dest y) = u.strike cm j t.i a.e (0, dest y) := by
  have support {i e} (hn : u.strike cm j i e (0, dest y) ≠ 0) : i = t.i ∧ e = a.e := by
    rw [Slip.strike, w.write] at hn
    obtain ⟨he, hs⟩ := (h.hard hy e i (bell t.i v)).mp (write_foot hn)
    exact ⟨h.lane h.bank hs, he⟩
  simp only [feed, u.seed_singleton, Finset.sum_apply]
  rw [sum_eq_single_of_mem t.i h.ticket.pool, sum_eq_single_of_mem a.e (mem_univ _)]
  · exact fun _ _ he => by_contra fun n => he (support n).2
  · exact fun _ _ hi => sum_eq_zero fun _ _ => by_contra fun n => hi (support n).1

variable [PorchTheory]

private theorem seed (w : Pats u) (hl : live) (hy : y ∈ Scope) (j)
    (hj : Proper {j}) :
    (win {j}).Y (feed u cm {j}) y =
      tag {j} • (win {j}).render y ((L).input j y) := by
  have fee : tag {j} = t.fee a u j := by simp [Ticket.cost, Scene.enh]
  rw [Window.Y, h.value hj hy, h.feed_value w hy, h.inscription w hl hy,
    map_smul, h.ribbon _ hy, Window.render, SW.writeTT, sum_eq_single_of_mem (t.word u j)
      (mem_univ _), Ticket.tone, fee, h.osc hl hy]
  · simp only [smul_smul]
    congr 1
    field_simp [((p).price_part ..).ne_zero]
  · intro b _ hn
    rw [Ticket.input, Pi.single_eq_of_ne hn, zero_smul]

end Pass

/-! ## Driver and rail -/

local notation "Rr" => PoseChart.rail d a.pin y

section
omit [Chief]

private theorem railCurve : (Rr).curve = put y :=
  funext fun _ => (put_slide ..).symm

private theorem railSwitch : (Rr).switch = fun z => (C).hinge (put y z) := by
  funext z; rw [put_slide, rail_switch]; rfl

private theorem railSlope (z) : (Rr).slope z = (C).slope (put y z) := by
  simp only [Rail.slope, Slab.slope, railSwitch, put_put, put_here]

private theorem railTake (f) :
    (Rr).take (fun z => f ((Rr).curve z)) (Rr).now = (C).take f y := by
  simp only [Rail.take, Slab.take, railCurve, railSwitch]
  rfl

private theorem railAverage (f) :
    (Rr).average (fun z => f ((Rr).curve z)) = (C).average f y := by
  simp only [Rail.average, Slab.average, railCurve, railSwitch, railSlope]
  rfl

end

variable {b : Vec2 KC} {l : KC}

omit [Chief] in
private theorem Null.render (n : Null ww C b l) (y) :
    (ww).render y = (C).render b y := by
  funext m; rw [Window.render, Scene.render, n.amp, n.pol]

namespace Pass

variable (h : Pass r t a c v)
include h

variable [PorchTheory]

private theorem readLabel (hl : live) (hi : Proper I) (n : Null ww C b l) (hy : y ∈ Scope) :
    (ww).label (yy I) y = tag I • (C).label b y (newY I y) := by
  rw [← ((C).lin_label ..).map_smul, Window.label, Scene.label, n.amp, n.pol,
    h.up I y, h.readY hl hi hy]

private theorem readAverage (hl : live) (hi : Proper I) (n : Null ww C b l) (hy : y ∈ Scope) :
    (Rr).average (fun z => (ww).label (yy I) ((Rr).curve z)) =
      tag I • (C).average (fun x => (C).label b x (newY I x)) y := by
  rw [railAverage, ← Slab.average_smul]
  exact (C).toSlab.average_congr (fun _ hz => h.readLabel hl hi n (h.slab.maps hy hz))

variable [Cal.ZoomTheory] [EE.Theory] [FolioTheory]

private theorem readDrive (hl : live) (hi : Proper I) (n : Null ww C b l) (hy : y ∈ Scope) :
    (ww).make (ff I) y = tag I • (C).drive b l (newF I) y := by
  have ratio : ((ww).n * (ww).vol y)⁻¹ = (C).n * pay := by
    rw [show (ww).n = (C).n from rfl, sq, mul_assoc, mul_inv, mul_inv,
      ← mul_assoc, mul_inv_cancel₀ h.n_exact.ne_zero, one_mul, mul_inv]
  funext i
  simp only [Window.make, n.amp, n.pol, n.factor, ratio, show (ww).fineTT y = 1 from rfl,
    Scene.drive, Pi.smul_apply, Scene.omega, smul_eq_mul, mul_assoc]
  rw [← EE.pair_smul, h.readF hl hi hy, EE.pair_smul]
  simp only [div_eq_mul_inv, mul_inv]
  ring

private theorem readTake (hl : live) (hi : Proper I) (n : Null ww C b l) (hy : y ∈ Scope) :
    (Rr).take (fun z => (ww).make (ff I) ((Rr).curve z)) (Rr).now =
      tag I • (C).take ((C).drive b l (newF I)) y := by
  rw [railTake, ← Slab.take_smul]
  exact (C).toSlab.take_congr (fun _ hz => h.readDrive hl hi n (h.slab.maps hy hz))

local notation "mom" => Scene.mom C b l y
local notation "gg" => SW.Rosen.gauge l⁻¹

private theorem readAlgebraic (hl : live) (hi : Proper I) (n : Null ww C b l) (hy : y ∈ Scope) :
    (ww).algebraic (yy I) (ff I) y = tag I • (
      SW.cut mom gg (newY I y) -
      ((C).ν y)⁻¹ • SW.complement ((C).m y) mom gg (newF I y)) := by
  rw [Window.algebraic, Window.slice, Window.principal, ite_eq_left n.secular, h.m, n.momentum,
    n.gauge, h.readY hl hi hy, show (ww).fine y = 1 from rfl, one_mul,
    show (ww).n = (C).n from rfl, ← (SW.lin_complement ..).map_smul, h.readF hl hi hy,
    (SW.lin_cut ..).map_smul, (SW.lin_complement ..).map_smul, mul_smul (tag I), ← smul_sub]

variable [Armor.Theory] [Axis.Theory] [ClockTheory]

private theorem null_live (w : Pats u) (hl : live) (hi : Proper I) (n : Null ww C b l)
    (hy : y ∈ Scope) (seed : SW.Lane KC)
    (hs : (ww).Y (feed u cm I) y = tag I • (ww).render y seed) :
    newY I y = (C).nullStep b l (newY I) (newF I) y seed := by
  have eqn := ((h.answers w hl hi).along n.secular y hy (Rr) rfl).mem
  rw [Set.mem_ofPred_eq, Window.along,
    show (Rr).curve (Rr).now = y from slide_self y, (ww).lin_Y.map_sub,
    Pi.sub_apply, hs, n.render y, h.readY hl hi hy, h.readAverage hl hi n hy,
    h.readTake hl hi n hy, h.readAlgebraic hl hi n hy,
    ← smul_add, ((C).lin_render ..).map_smul,
    ← smul_sub, ← smul_sub, smul_comm ((ww).taper y)] at eqn
  exact (sub_eq_iff_eq_add'.mp ((smul_right_inj (h.tag_ne I)).mp eqn))

end Pass

namespace Pass

variable (h : Pass r t a c v)
include h

variable [SpotTheory] [Cal.ZoomTheory] [EE.Theory] [FolioTheory]

private theorem null_dark (hb : ¬live) (hi : Proper I) (b l) (hy : y ∈ Scope) :
    newY I y = (C).nullStep b l (newY I) (newF I) y 0 := by
  have hn := (wz hi).1
  have e : (C).take ((C).drive b l (newF I)) y = 0 := by
    rw [← (C).toSlab.take_zero y]
    apply Slab.take_congr
    intro z hz
    rw [Scene.drive, h.dark_plainF hb hn (h.slab.maps hy hz), ((C).lin_omega ..).map_zero,
      smul_zero]
  have j : (C).average (fun x => (C).label b x (newY I x)) y = 0 := by
    have ez := (C).toSlab.average_smul y (fun _ => (0 : SW.Lane KC)) (0 : KC)
    simp only [zero_smul] at ez
    rw [← ez]
    apply Slab.average_congr
    intro z hz
    rw [h.dark_plainY hb hn (h.slab.maps hy hz), ((C).lin_label ..).map_zero]
  rw [Scene.nullStep]
  rw [e, j, add_zero, h.dark_plainY hb hn hy, h.dark_plainF hb hn hy,
    ((C).lin_render ..).map_zero, (SW.lin_cut ..).map_zero, (SW.lin_complement ..).map_zero]
  simp

/-! ## Reading as a line -/

variable [ArcTheory] [PorchTheory] [Armor.Theory] [Axis.Theory] [ClockTheory]

/-- At any covered seat and slot all line assumptions now hold. -/
theorem read (w : Pats u) : (L).Good C B where
  band := h.band
  pitch := h.pitch
  input i _ _ := h.input_price i _
  input_lifts i := by
    have := (h.input i).comp (U := Scope) ((LiftsOn.const v).pair .id) (fun _ hy => ⟨h.bank, hy⟩)
    exact this
  bg _ _ := h.bg _
  top _ _ := h.top _
  symm i _ _ := h.symm i _
  y _ := h.qual
  virtual _ _ := h.virtual_eq w
  single i z hz := by
    rw [← h.single_y i, ← h.single_f i]
    have hi := h.band.singleton i
    by_cases hl : live
    · exact h.null_live w hl hi (singleton i) hz _ (h.seed w hl hz i hi)
    · rw [h.dark_input hl hz]
      exact h.null_dark hl hi _ _ hz
  opp s₂ i z hz := by
    rw [← h.rest_y i, ← h.rest_f i]
    have hi := h.band.proper_rest i
    by_cases hl : live
    · apply h.null_live w hl hi (h.rest_decode i) hz
      rw [(h.rest_decode i).render, ((C).lin_render ..).map_zero,
        smul_zero, feed_zero _ (by rw [rest_card, s₂]; decide), (Window.lin_Y _).map_zero]
      rfl
    · exact h.null_dark hl hi _ _ hz

end Pass

end

/-! ## Reading a stencil -/

variable {ι : Type} [Fintype ι] {swa : Swatch ι} {t : ι → Ticket s} {c : Coupon u}
variable {v : K} {I : Finset u.Leaves} {y : K4}

open Finset Pen.Armor

structure File (swa : Swatch ι) (t : ι → Ticket s) (a : Seat) {u : Slip s} (c : Coupon u)
    (r : Stave.Gear) (v : K) : Prop where
  guards : Relay swa u t
  pass (i) : Pass r (t i) a c v

local notation "lane" i:max => Ticket.i (t i)
local notation "Q" i:max => a.anchor (lane i) v
local notation "X" i:max => a.actual u.snap (lane i) v
local notation "L" i:max => Ticket.line (t i) a c v
local notation "B" i:max => Ticket.band (t i) a u
local notation "P" i:max => Ticket.paint (t i) u

local notation "extW" => swa.step _ (add_nonneg swa.nonneg (le_of_lt (u.k.pos 199)))

-- Tariff arithmetic

local macro "fare" : tactic =>
  `(tactic| (try dsimp only [Seat.stage, Seat.scene, Seat.tariff, Swatch.step]) <;> penfee [])

section
omit [Chief]

variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] {q : ℝ} {f : ι → A}

private theorem shrink (h : Cyan extW q f) : Cyan swa q f :=
  h.step swa.nonneg (le_add_of_nonneg_right ((k).pos 199).le)

private theorem choose (h : ι → Cyan swa q f) : Cyan swa q f := by
  cases isEmpty_or_nonempty ι
  · exact Cyan.empty
  exact h (Classical.ofNonempty)

private theorem same [PriceGroup A] [PriceSMul K A]
    (hp : ∀ i, Price q (f i)) (e : ∀ i j, f i = f j) :
    Cyan swa q f :=
  choose (fun i => (Cyan.const (s := swa) (hp i)).congr (e i))

omit [Fintype ι] in
private theorem badge (i j : s.Lane) (z l x τ) :
    (p).badge a.e i (z, (l, x), bell i v + τ) =
    (p).badge a.e j (z, (l, x), bell j v + τ) := by
  simp only [Snap.badge, Spot.z, Spot.l, Spot.a, Spot.t, Badge.read, bell,
    add_assoc, add_sub_cancel_left]

end

local notation "pmix" i:max => u.snap.mix a.e (lane i) (Q i)

namespace File

variable (h : File swa t a c r v)
include h

private theorem mix (i j) : pmix i = pmix j := by
  have e := badge (u := u) (a := a) (v := v) (lane i) (lane j) a.z a.l a.base 0
  rw [add_zero, add_zero] at e
  change (p).badge a.e (lane i) (Q i) = (p).badge a.e (lane j) (Q j) at e
  rw [Snap.mix, Snap.mix, e, show ((p).mill.paint (lane i)).D = _ from h.guards.D i j]

private theorem payment (y) : Cyan swa 0 (fun i => (L i).payment y) := by
  refine same (fun i => ((h.pass i).phase_exact _ _).price) ?_
  intro i j
  rw [(h.pass i).pay_tx h.guards.txn, (h.pass j).pay_tx h.guards.txn, h.mix i j]

private theorem mark_at (i j) (z l x τ) (n) :
    (t i).seed a u (z, (l, x), bell (lane i) v + τ) n =
      (t j).seed a u (z, (l, x), bell (lane j) v + τ) n := by
  have e := badge (a := a) (v := v) (u := u) (lane i) (lane j) z l x τ
  set q := (z, (l, x), bell (lane i) v + τ)
  set r' := (z, (l, x), bell (lane j) v + τ)
  have g : glow p a.e (lane i) q = glow p a.e (lane j) r' := by
    simp only [glow, Spot.l, Spot.z, Spot.a, q, r', e]
  have R : (p).record a.e (lane i) q = (p).record a.e (lane j) r' := by
    simp only [Snap.record, Snap.sample, (h.pass i).solo, (h.pass j).solo,
      h.guards.txn, Bool.false_eq_true, ite_false, q, r', e]
  simp only [Ticket.seed, tint, reg, Leaf.sign, h.guards.txn, Bool.false_eq_true, false_and,
    ite_false, g, h.guards.code i j, R]

private theorem mark (i j) (y) (n) :
    (t i).seed a u ((X i) y) n = (t j).seed a u ((X j) y) n :=
  h.mark_at i j _ _ _ _ n

private theorem input [SpotTheory] (n y) :
    Cyan swa (-(C).p) (fun i => (L i).input n y) := by
  refine same (fun i => (h.pass i).input_price n y) (fun i j => ?_)
  rw [Ticket.input, Ticket.input, h.mark i j, Ticket.word, Ticket.word, h.guards.pol i j]

private theorem vel (i j n) : (B i).v n = (B j).v n :=
  congrArg (fun vv : Velocity K => cvec (vv (Leaf.species n))) (h.guards.velocity i j)

private theorem velocity (n) :
    Cyan extW 0 (fun i => (B i).v n) :=
  same (fun i => (h.pass i).velocity n) (fun i j => h.vel i j n)

private theorem refHz (n) : Cyan extW 0 (fun i => (B i).refHz n) := by
  simpa only [zero_add] using!
    ((Cyan.const (s := extW) (sign_exact (Leaf.sign u.neg n)).price).mul
      (h.guards.wt.apply (Leaf.species n))).ofK

omit [Chief] [Fintype ι] h in
private theorem sub (i n) :
    (L i).hz n - (B i).refHz n =
      ofK (sign (Leaf.sign u.neg n) *
        (repair (P i).solve (pmix i) (Leaf.species n) / (p).mill.n)) := by
  change ofK (_ * (_ + _)) - ofK (_ * _) = _
  rw [← ofK_sub, ← mul_sub, add_sub_cancel_left]

private theorem hz_sub (n) :
    Cyan swa ((C).N - (C).p) (fun i => (L i).hz n - (B i).refHz n) := by
  refine same (fun i => (h.pass i).hz_sub n) (fun i j => ?_)
  rw [sub, sub, h.mix i j, h.guards.solve i j]

private theorem hz (n) : Cyan swa 0 (fun i => (L i).hz n) := by
  simpa only [sub_add_cancel] using ((h.hz_sub n).mono (show 0 ≤ _ by fare)).add
    (shrink (h.refHz n))

end File

/-! ## Detuning error. Factor out each signed frequency. -/

section
omit [Chief]

open SW.Rosen (Vec2)

private theorem kx_single (y) (b : Vec2 K) (f) :
    (Moment.single f b).kx d y = f • (Moment.single 1 b).kx d y := by
  have unit : SW.Rosen.vec f (f • b) (0 : K) = f • SW.Rosen.vec 1 b (0 : K) := by
    funext j
    fin_cases j <;> simp [SW.Rosen.vec]
  simp only [Moment.kx, Moment.single, one_smul, unit, smul_add]
  congr 1
  funext j
  exact EE.pair_smul ..

omit [Fintype ι] in
private theorem divide (i n y) (hne : (L i).hz n ≠ 0) :
    ((L i).hz n)⁻¹ • ((L i).k n y - (L i).detune C (B i) n y) =
      cvec ((Moment.single 1 ((P i).t (Leaf.species n))).kx d y) -
        (C).mom ((B i).v n) 1 y := by
  rw [smul_sub]
  congr 1
  · change _ • cvec (((p).counted a.e (lane i) (Q i) _).kx d y) = _
    rw [Leaf.voice_singleton, Snap.counted, Moment.count_single, kx_single, cvec_smul]
    exact inv_smul_smul₀ hne _
  · rw [Line.detune, Scene.mom, SW.Rosen.mom, Scene.mom, SW.Rosen.mom, one_smul,
      inv_smul_smul₀ hne]

end

namespace File

variable (h : File swa t a c r v)
include h

local notation "error" i:max n:max y:max =>
  (Line.k (L i) n y - Line.detune (L i) C (B i) n y)

private theorem detune [ArcTheory] (n) (hy : y ∈ Scope) :
    Cyan swa (2 * (C).N) (fun i => error i n y) := by
  have ne := fun i => ((h.pass i).hz n).ne_zero
  have norm : Cyan swa (2 * (C).N) (fun i => ((L i).hz n)⁻¹ • error i n y) := by
    refine same (fun i => ?_) (fun i j => ?_)
    · exact (((h.pass i).hz n).low.inv.smul ((h.pass i).pitch.detune n hy)).mono (by simp)
    · rw [divide _ _ _ (ne i), divide _ _ _ (ne j), h.vel i j, h.guards.velocity i j]
  simpa only [zero_add, smul_inv_smul₀ (ne _)] using (h.hz n).smul norm

/-! ## Cyan estimate for gauge data. The step up in paint smoothness
covers inversion costs. -/

local notation "cheap" => (-u.k.w 50)
local notation "tot" i:max => Band.total (B i) C I y
local notation "backlit" i:max =>
  (Paint.optic (P i) = true ∧ Label.Half (u.label I))

private theorem screen (hy : y ∈ Scope) :
    Cyan extW cheap (fun _ => (C).G y) :=
  choose fun i => Cyan.const (((h.pass i).porch.clear
    (h.pass i).porch.valid.screen_inv).price ((d).domain_sub hy)).cmat

private theorem metric (hy : y ∈ Scope) :
    Cyan extW cheap (fun _ => (C).u y) :=
  (Meter.cyan extW).metric (by fare) (h.screen hy)

private theorem total (hy : y ∈ Scope) :
    Cyan extW (0 + 3 * cheap) (fun i => tot i) :=
  Cyan.sum (fun n _ => (Meter.cyan extW).momentum (by fare)
    (h.screen hy) ((h.velocity n).mono (by fare)) (h.refHz n))

private theorem together (i j) : backlit i ↔ backlit j := by
  rw [h.guards.optic i j]

local notation "G" => (PoseChart.screen d u.snap.nom y)⁻¹
local notation "m" i:max =>
  Moment.count (Paint.t (P i)) (Paint.wt (P i)) (Leaf.voice u.neg I)

private theorem front (i) (hs : ¬backlit i) :
    (B i).gauge I y = SW.Rosen.gauge ((tot i) 0)⁻¹ := by
  change cvec ((m i).gauge G (backlit i)) = _
  rw [Moment.gauge, ite_eq_right hs, SW.Rosen.c_gauge, ofK_inv, (h.pass i).press]
  rfl

private theorem back (i) (hs : backlit i) :
    (B i).gauge I y = (B i).iq C I y • ((C).u y *ᵥ (tot i)) := by
  change cvec ((m i).gauge G (backlit i)) = _
  rw [Moment.gauge, ite_eq_left hs, cvec_smul, Moment.iq, ofK_inv,
    SW.Rosen.c_sq, cvec_mulVec, SW.Rosen.c_metric, Band.iq, Band.sq,
    (h.pass i).press]
  rfl

variable [ArcTheory] [PorchTheory]

private theorem low (hi : Virtual I) (hy : y ∈ Scope) (i) (hs : ¬backlit i) :
    Low ((k).w 50) ((tot i) 0) := by
  have ne : ((tot i) 0)⁻¹ ≠ 0 := by
    intro e
    have H := (h.pass i).band.gauge_pair hi hy
    have z : SW.Rosen.gauge (0 : KC) = 0 := by
      funext j
      fin_cases j <;> rfl
    rw [h.front i hs, e, z, dotProduct_zero] at H
    exact zero_ne_one H
  have w := ((h.pass i).gallery hi.proper).gauge.price ((d).domain_sub hy)
  rw [(h.pass i).gauge hi, h.front i hs] at w
  have bound : Price cheap ((tot i) 0)⁻¹ := w.apply 0
  simpa only [neg_neg, inv_inv] using bound.inv ne

private theorem iq (hi : Virtual I) (hy : y ∈ Scope) :
    Cyan swa cheap (fun i => (B i).iq C I y) := by
  have sq := (Meter.cyan extW).sq (h.metric hy) (h.total (I := I) hy)
  have lower (i) : Low ((k).w 50) ((B i).sq C I y) := by
    have bound := ((h.pass i).iq_clear hi).price ((d).domain_sub hy)
    unfold Band.iq at bound
    simpa only [neg_neg, inv_inv] using bound.inv (inv_ne_zero ((h.pass i).band.sq_ne hi hy))
  exact Cyan.inv sq lower swa.nonneg (by fare) (by fare)

private theorem gauge (hi : Virtual I) (hy : y ∈ Scope) :
    Cyan swa (-(C).g) (fun i => (B i).gauge I y) := by
  apply choose
  intro i
  by_cases hs : backlit i
  · have vec := (Meter.cyan extW).mulVec (h.metric hy) (h.total (I := I) hy)
    exact (((h.iq hi hy).smul (shrink vec)).mono (by fare)).congr
      (fun j => (h.back j ((h.together i j).mp hs)).symm)
  · have hs' (j) := (h.together i j).not.mp hs
    have invs := ((h.total hy).apply 0).inv (fun j => h.low hi hy j (hs' j))
      swa.nonneg (by fare) (by fare)
    exact (Cyan.mono ((Meter.cyan swa).gauge invs) (by fare)).congr
      (fun j => (h.front j (hs' j)).symm)

variable [Cal.ZoomTheory] [EE.Theory] [FolioTheory]
variable [Armor.Theory] [Axis.Theory] [ClockTheory]
variable [SpotTheory]

/-- An array adhering to the stencil has cyan inputs to the line solver. -/
theorem inked (w : Pats u) : Inked swa C (fun i => B i) (fun i => L i) where
  good i := (h.pass i).read w
  v n := (shrink (h.velocity n)).mono (by fare)
  refHz n := (shrink (h.refHz n)).mono (by fare)
  refHz_inv n := ((shrink (h.refHz n)).inv_exact (fun i => ((h.pass i).refHz n).low)).mono
    (by fare)
  gauge _ _ := h.gauge
  iq _ _ hi hy := (h.iq hi hy).mono (by fare)
  hz := h.hz_sub
  tune := h.hz_sub
  tune_inv n := ((h.hz n).inv_exact (fun i => ((h.pass i).hz n).low)).mono (by fare)
  detune n _ := h.detune n
  payment z _ := h.payment z
  input n z _ := h.input n z

end File

end Digit
end

open ZoomCalc Pen Digit

private theorem pats [Zoom] {s : Staff} [Chief] [Equations] (u : WZ.Slip s) :
    Pats u :=
  ⟨Equations.hard u.k u.snap u.ct, Equations.write u.k u.snap, Equations.page u.k u.snap⟩

theorem digitTheory
    [ArcTheory] [IntegrationTheory] [Cal.ZoomTheory] [EE.Theory]
    [Axis.Theory] [ClockTheory] [Armor.PorchTheory] [Armor.Theory] [SpotTheory]
    [FolioTheory] [Theory] [Chief] [Equations] :
    DigitTheory where
  range fit good := by
    obtain ⟨_, h⟩ := start fit good
    exact h.range
  credit fit good issued := by
    obtain ⟨_, h⟩ := start fit good.ready
    exact Run.credit ⟨h, good, issued⟩ (fun _ _ _ _ q => q.read (pats _))
  relay fit good issued rel _ hv := by
    obtain ⟨_, h⟩ := start fit good.ready
    exact File.inked ⟨rel, fun i => ⟨⟨h, good, issued i⟩, hv⟩⟩ (pats _)

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Solo.digitTheory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Solo
