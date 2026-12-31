module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.CascadeTransport.RidingAtPoseIdentity
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.PacketTravel.Service
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Repinning.Course
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.FrameRegistration.Stage
public import OAI.Analysis.Harmonic.SolidHarmonic.NearlyInternalCalculus
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.CapsuleExposurePayload
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.CapsuleExposureLaw
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Studio
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Repinning.Prices
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Slot.Exhale
import OAI.Analysis.AsymptoticField.Tropical.NormRules


open OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.Harmonic.SolidHarmonic OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open OAI.MathematicalPhysics.NavierStokes.PressureFeedback
open scoped OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade.ReturnCalibration

open Analysis.AsymptoticField CascadeTransport
open scoped FastCol

/-! ## Direct trip: fixed air -/

section DirectTrip

open StableCascade Ports TwoRegionControl Repinning Set

section

variable [Scale] [p : Params]

section
variable [Repinning.Base] [Coupon] [Width]

def sailAir (x : Pack) : (Air .toMain).X :=
  ((post x).2.2.1, 0)

abbrev passAir := sailAir Coupon.ideal

/-- The Direct air (at any stamp) is fixed and admitted to the trip method. -/
class Outpost [Express] : Prop where
  usable : Express.thru.gate passAir
  fixed {x} : Stamp x → sailAir x = passAir

end

namespace DirectPassage

open Coupon PacketTravel Transfer

omit [Params] in
lemma voyage_life {l : Leg} : l.full ⊆ Age.life := by
  intro t ht
  have u := Leg.full_unit l ht
  exact ⟨u.1, u.2.trans_lt Age.good.one_lt_last⟩

open FrameRegistration Mask in
private lemma direct_feed [Rest.Law] (a b x y : Fields)
    (h : ∀ t ∈ Ico 0.055 0.13, a t = x t) :
    (rest a b).2.2.1 = (rest x y).2.2.1 := by
  apply feed1Reads.ext
  intro t
  change (look (rest a b) t).2.2.1 = (look (rest x y) t).2.2.1
  rw [Rest.Law.look, Rest.Law.look]
  suffices cut 0.055 0.13 t (cut 0 Age.last t (a t), (0 : 𝓡)) =
      cut 0.055 0.13 t (cut 0 Age.last t (x t), (0 : 𝓡)) from
    Prod.ext this rfl
  unfold cut
  split
  · rw [h t (by assumption)]
  · rfl

omit [Params] in
lemma middle_dates {t : Hyper ℝ} (ht : t ∈ Leg.toMain.active) :
    t.col ∈ Icc tUnpack tReset := by
  have d := Booking.dates_sail.active ht
  open Guard in
    exact ⟨(unpack_lt_gap.trans (Guard.gap_lt_sStart.trans Guard.sStart_lt_sEnd)).le.trans d.1,
      d.2.trans Guard.dStart_lt_reset.le⟩

lemma middle_pin {t : Hyper ℝ} (ht : t ∈ Leg.toMain.active) : t.col ∈ Icc tEnter tBack :=
  Icc_subset_Icc enter_lt_unpack.le watch.reset_back.le (middle_dates ht)

section base

variable [Repinning.Base] [Coupon] [Slate] [Pillar]

private lemma direct_regular {x : Pack} (hx : Stamp x) {t : Hyper ℝ}
    (ht : t ∈ Leg.toMain.active) :
    t.col ∈ Icc tEnter tBack ∧ tape (regular x) t = Base.regular t.col := by
  have hl := voyage_life (l := .toMain) ⟨ht.1, ht.2.le⟩
  refine ⟨middle_pin ht, ?_⟩
  have q := middle_dates ht
  rw [(Slate.h hx).value hl, regular, Pack.H, Pi.add_apply, hx.quiet q, Pi.zero_apply, add_zero]

variable [FrameRegistration.Rest.Law]

private lemma direct_fixed {x y : Pack} (hx : Stamp x) (hy : Stamp y) :
    (post x).2.2.1 = (post y).2.2.1 := by
  apply direct_feed
  intro t ht
  rw [← Leg.toMain_active] at ht
  rw [(direct_regular hx ht).2, (direct_regular hy ht).2]

end base

variable [Capacity] [Nominal] [Commission] [Slot.Stress] [Event]
  [Return.Baseline] [Repinning.Base]

/-- The exact pin mismatch on an alcove-sized region, in particular
the extent of booked voyages. Valid throughout the pin, for all courses. -/
class Echo : Prop where
  command {c a} : Course c a → ∀ t ∈ Icc tEnter tBack, ∀ y,
    FrameRegistration.evalWide ((Base.regular + Base.repin c) t) y =
      command (issueWave c a) t y + FrameRegistration.evalWide (gap t) y
  tiny : ∀ t ∈ hours, ∀ y, ‖y‖ ≤ ‖spanW (-7)‖ → ‖FrameRegistration.evalWide (gap t) y‖ ≤ bias

private lemma echo [Capacity.PortLaw] [FarApart] [Courses] [HarmCol] [HarmColShift] :
    Echo := by
  constructor
  · intro c a hc t ht y
    rw [hc.held ht]
    dsimp only [FrameRegistration.evalWide, Slot.regField, command]
    rw [VJet.ceval_add, VJet.ceval_ccut _ Slot.degree_le]
  · intro t ht y hy
    have h : ‖alcove⁻¹ • y‖ ≤ 1 := by trop [hy]
    have he := (VJet.cjet_ceval_unit (resize alcove (gap t)) h).norm
    have hn : alcove ≠ 0 := div_ne_zero (cpowN_pos _).ne' (cpowN_pos _).ne'
    have j := he.trans (Courses.tiny ht le_rfl)
    rw [resize, VJet.ceval_cscale, div_eq_inv_mul, mul_smul, smul_inv_smul₀ hn] at j
    exact j

variable [Coupon] [PacketTravel.Direct]

/-- The Direct trip fits the same bias-plus-move format as all
other trips, except here there's no move; we even have been able
to avoid committing any time to a diagnostic anchor. -/
class Static : Prop where
  bound : Atlas.early.every fun t y v =>
    ∃ z, ‖z‖ ≤ bias ∧ ∀ x, Stamp x → FrameRegistration.evalWide (tape (regular x) t) y - v = z

variable [Slate] [Pillar] [FarApart]

private theorem static
    [Courses] [Profile] [Echo] [DirectSailed] [DirectOk] :
    Static := by
  -- Use the course at perturbation zero just here; on Direct it
  -- already has to fit the booked velocity (up to a tiny error).
  obtain ⟨a, hc⟩ := Courses.issue (Small.zero (by trop))
  constructor
  intro h hh t ht
  have : h = none := hh.mp rfl
  subst h
  intro s hs
  let y := Direct.ticket.pos t s
  let v := Direct.ticket.vel t s
  let q := command (issueWave 0 a) t.col y
  let b := FrameRegistration.evalWide (gap t.col) y
  refine ⟨(q - v) + b, ?_, ?_⟩
  · refine um_add ?_ ?_
    · rw [norm_sub_rev]
      exact (DirectSailed.price hc.breeze hc.box t ht s hs).trans (by trop)
    · have hfull : t ∈ Leg.toMain.full := ⟨ht.1, ht.2.le⟩
      exact Echo.tiny _ (Icc_subset_hours (during_slot (voyage_life hfull)))
        _ (DirectOk.ok.extent _ hfull s hs)
  · intro x hx
    obtain ⟨ht', eq⟩ := direct_regular hx ht
    have hu := Echo.command hc _ ht' y
    rw [Profile.zero, add_zero] at hu
    change FrameRegistration.evalWide _ y - v = _
    rw [eq, hu, add_sub_right_comm]

end DirectPassage

open DirectPassage Coupon

private theorem outpost [Repinning.Base] [Width]
    [Coupon] [PacketTravel.Direct] [FarApart] [Slate] [Pillar]
    [Express] [ExpressTariff] [Static] [FrameRegistration.Rest.Law] :
    Outpost := by
  have fit := Pillar.stamp
  constructor
  · refine ExpressTariff.thru.activate
      (H := tape (regular ideal)) (J := tape (shadow ideal)) (F := 0)
      ?_ (by intro h; contradiction) ?_
    · have h := (Slate.norm fit).trans (show tier 300 ≤ breezeCap by trop)
      exact (max_le_iff.mp (max_le_iff.mp (max_le_iff.mp h).2).2).1
    · intro h hh t ht s hs
      obtain ⟨b, hb, he⟩ := Static.bound h hh t ht s hs
      simpa only [wind, mark, Pi.zero_apply, add_zero, he ideal fit] using
        (show ‖b‖ ≤ alignedFee from hb.trans (by trop))
  · exact fun hx => Prod.ext (direct_fixed hx fit) rfl

end

open DirectPassage PacketTravel

theorem echoStep [HarmCol] [HarmColShift] :
    WStep (Capacity.PortLaw FarApart Repinning.Courses) (: Echo) := by
  filter_upwards
  intros
  exact echo

theorem staticStep :
    WStep (FarApart Repinning.Profile Repinning.Courses Echo Pillar Slate
      DirectSailed DirectOk) (: Static) := by
  filter_upwards
  intros
  exact static

theorem outpostStep :
    WStep (FarApart Pillar Slate FrameRegistration.Rest.Law Static CascadeTransport.ExpressTariff)
      (: Outpost) := by
  filter_upwards
  intros
  exact outpost

end DirectTrip

open RegularStages CapsuleExposure WakeConstruction

/-!
## The invisible freight

Prepare every packet using a mock flash that does not use actual arrivals.
The trick is that the same packets could have been prepared after
any valid arrival (unchanged fare and provenance). We state these
rules at zero weather/display. They end up paying for the simultaneous
excursion, in particular removing a spurious fixed point for the
digital passengers.

Games later need velocity columns; here we use the zero-direction
run as a convenience in keeping the qualifications explicit.
-/

/-- A call in the stationary computation. -/
def Still [Scale] {A B : VS} (f : A ⇝ B) (x : A.X) (y : B.X) : Prop :=
  f.At (.rest x) (.rest y)

section
variable [Scale] {A B : VS} {f : A ⇝ B} {x : A.X} {y : B.X}

lemma Still.ok (h : Still f x y) : f.Ok x := h.1

lemma Still.eq (h : Still f x y) : f.out x = y := Arrow.At.val h

end

section
variable [Scale] [p : Params]

lemma zero_mute : MutedFog 0 :=
  ⟨by simpa using (Real.exp_pos _).le, by simpa using (Real.exp_pos _).le⟩

lemma zero_velvet : Velvet 0 := by
  refine ⟨0, Represents.zero, fun k => holds_of_all ?_⟩
  intro i
  change ‖(0 : Bell.raw i).order k‖ ≤ _
  exact le_trans (norm_zero.trans_le le_rfl) (scalePower_pos _ _).le

lemma zero_faint : Faint 0 := by unfold Faint; rw [norm_zero]; exact (Real.exp_pos _).le

variable [Width] [Activation.Screens] [Palette] [ControllerOperation.Seeds] [Gates]

abbrev colors : Tags .late :=
    (ControllerOperation.Seeds.late, ControllerOperation.Seeds.early, Palette.bits)

abbrev flare (a : (Cup .late).X) :=
  (Gates.flash .late colors).out (0, a)

def mock : (Cup .late).X := Classical.choose (Primed.exists .late colors)

abbrev forge (a : (Cup .late).X) : Wax.X := (0, flare a, 0)

/-- Minus-table packet for any crew. -/
def freight (d k s) :=
  (Gates.mint d k s).out (forge mock)

/-- Consignment to Main. -/
def direct : (Direct .send).X :=
  ((freight .early _ ControllerOperation.Seeds.early, freight .early _ Palette.bits),
    freight .early _ (blank _), freight .early _ (blank _))

/-- Consignment for the trip around (including zero sign packet). -/
def packers : (SideQ .send).X :=
  (((freight .late _ ControllerOperation.Seeds.late,
    freight .late _ ControllerOperation.Seeds.early, freight .late _ Palette.bits),
    freight .late _ (blank _), 0),
    freight .late _ (blank _))

/-- Receipt. Reissue from any valid flash. -/
class Store : Prop where
  shadow : Still Gates.expose (0, 0) (0, 0)
  flash {a} : Primed .late colors a →
    Still (Gates.flash .late colors) (0, a) (flare a)
  whisper {a} : Primed .late colors a → Whisper (flare a)
  seat (d k s) : Seat d k s (freight d k s)
  minted {a} : Primed .late colors a → ∀ d k s,
    Still (Gates.mint d k s) (forge a) (freight d k s)

private theorem store [Bid] [Award] [Regular] [Hush] [Credit] [Return] : Store := by
  have hex : Gates.expose.Ok (0, 0) := Bid.expose.mpr
    ⟨zero_mute, le_trans norm_zero.le (Real.exp_pos _).le⟩
  have hush : Gates.expose.out (0, 0) = (0, 0) := by
    have a := Regular.expose.reg.at_rest hex
    exact Prod.ext (congrArg Dot.val (Hush.expose a rfl))
      (congrArg Dot.val (Hush.blank (w := 0) (g := 0) a rfl rfl))
  have gloss (a) : Gloss (forge a) :=
    ⟨zero_velvet, _, hex, congrArg Prod.fst hush⟩

  have calls {a} (h : Primed .late colors a) :
      Still (Gates.flash .late colors) (0, a) (flare a) :=
    (Regular.flash ..).reg.at_rest (Bid.flash.mpr ⟨zero_mute, h⟩)
  have mint {a} (h : Primed .late colors a) (d k s) :
      (Gates.mint d k s).Ok (forge a) :=
    Bid.mint.mpr ⟨zero_mute, (Award.flash (calls h).ok).faint, zero_faint⟩

  have fake : Primed .late colors mock := Classical.choose_spec (Primed.exists ..)
  refine ⟨?_, calls, fun h => Award.flash (calls h).ok, fun d k s => ?_, fun {a} h d k s => ?_⟩
  · rw [← hush]
    exact Regular.expose.reg.at_rest hex
  · exact Credit.mint (mint fake d k s) (gloss mock)
  · -- Return: the two flashes agree in the suffix used for minting.
    have a₁ := (Regular.mint ..).reg.at_rest (mint h d k s)
    have a₂ := (Regular.mint ..).reg.at_rest (mint fake d k s)
    have sfx := Return.flash (calls h) (calls fake) ⟨rfl, rfl⟩
    rw [Return.mint (w := Dot.rest 0) (f := Dot.rest (flare a)) (f' := Dot.rest (flare mock))
      (g := Dot.rest 0) a₁ a₂ sfx] at a₁
    exact a₁

end

theorem storeStep :
    WStep (Palette ControllerOperation.Seeds Bid Award CapsuleExposure.Regular Hush Credit Return)
      (: Store) := by
  filter_upwards
  intros
  exact store

/-!
## Arriving at Main

The greeting for trial computations. It uses the fixed departure,
no particular aperture at Home, and no link to final epoch data.
We keep the transcript of stationary calls. Later, this will be
recovered as an entire part of the epoch.
-/

section

variable [Scale] [p : Params]

lemma sunrise_mute : MutedSky sunrise := by
  refine ⟨fun t _ => ?_, ?_⟩
  · change ‖SmTime.trace 0 t‖ ≤ _
    simp
    exact (Real.exp_pos _).le
  · change ‖(1, 1) - (_ : 𝓡 × 𝓡)‖ ≤ _
    rw [sub_self, norm_zero]
    exact (Real.exp_pos _).le

variable [Width] [Activation.Screens] [Palette] [ControllerOperation.Seeds] [Gates]
variable [Repinning.Base] [Coupon] [Express]

namespace Front

abbrev land := CascadeTransport.shipM.out (passAir, direct)

abbrev tags := colors.2

open Studio

def cup (enter : Fax.X) : (Cup .early).X :=
  ((Gates.survey .early _).out (sunrise, enter, land.1.1),
   (Gates.survey .early _).out (sunrise, enter, land.1.2))

section
variable [Studio]

abbrev analog := (Gates.read .early .analog).out (sunrise, enter, flash, land.2.1)

abbrev tray := (Gates.tray .early).out (sunrise, flash)

abbrev dial := (Gates.dial .early tags.1).out (sunrise, flash)

/-- The calls of the landing, yielding precisely a Studio. -/
class Seen : Prop where
  landed : Still shipM (passAir, direct) land
  entered : Still (Gates.enter .early) (sunrise, land.2.2) enter
  early : Still (Gates.survey .early (.bank .early)) (sunrise, enter, land.1.1) (cup enter).1
  data : Still (Gates.survey .early .data) (sunrise, enter, land.1.2) (cup enter).2
  flashed : Still (Gates.flash .early tags) (sunrise, cup enter) flash
  read : Still (Gates.read .early .analog) (sunrise, enter, flash, land.2.1) analog
  tray : Still (Gates.tray .early) (sunrise, flash) Front.tray
  dial : Still (Gates.dial .early tags.1) (sunrise, flash) Front.dial
  waved : Still (Gates.wand Palette.bits) (sunrise, flash) wand

end

private theorem see [ExpressLaw] [Outpost] [Store] [Bid] [Award] [Credit] [Regular] :
    ∃ _ : Studio, Seen := by
  let arrival := (Gates.enter .early).out (sunrise, land.2.2)
  let f := (Gates.flash .early tags).out (sunrise, cup arrival)
  let : Studio := ⟨arrival, f, (Gates.wand Palette.bits).out (sunrise, f)⟩

  have lim : ‖direct‖ ≤ cap :=
    max_le (max_le (Store.seat ..).cap (Store.seat ..).cap)
      (max_le (Store.seat ..).cap (Store.seat ..).cap)
  have travel := dispatchM.reg.at_rest ((dispatchM.ok (passAir, direct)).mpr ⟨Outpost.usable, lim⟩)

  have ride {k s} :
      Seat .early k s ((Express.thru.ride k).out (passAir, freight .early k s)) :=
    (Store.seat ..).ride (l := .toMain) ExpressLaw.thru Outpost.usable

  have page : Seat .early (.bank .early) tags.1 land.1.1 := ride
  have ink : Seat .early .data tags.2 land.1.2 := ride
  have pilot : Seat .early .analog (blank _) land.2.1 := ride
  have log : Seat .early .seed (blank _) land.2.2 := ride

  have e := Credit.plant sunrise_mute log
  have faint : Faint enter := (Award.enter e).faint
  have u : (Gates.survey .early (.bank .early)).Ok (sunrise, enter, land.1.1) :=
    Bid.survey.mpr ⟨sunrise_mute, faint, page.cap⟩
  have v : (Gates.survey .early .data).Ok (sunrise, enter, land.1.2) :=
    Bid.survey.mpr ⟨sunrise_mute, faint, ink.cap⟩
  have primer : Primed .early tags (cup enter) :=
    ⟨Credit.survey u ⟨trivial, by decide⟩ trivial page,
     Credit.survey v ⟨trivial, by decide⟩ trivial ink⟩
  have fire : (Gates.flash .early tags).Ok (sunrise, cup enter) :=
    Bid.flash.mpr ⟨sunrise_mute, primer⟩
  have ash : Faint flash := (Award.flash fire).faint

  exact ⟨inferInstance, travel,
    (Regular.enter ..).reg.at_rest e,
    (Regular.survey ..).reg.at_rest u,
    (Regular.survey ..).reg.at_rest v,
    (Regular.flash ..).reg.at_rest fire,
    (Regular.read ..).reg.at_rest (Bid.read.mpr ⟨sunrise_mute, faint, ash, pilot.cap⟩),
    (Regular.tray ..).reg.at_rest (Bid.tray.mpr ⟨sunrise_mute, ash⟩),
    (Regular.dial ..).reg.at_rest (Bid.dial.mpr ⟨sunrise_mute, ash⟩),
    (Regular.wand ..).reg.at_rest (Bid.wand.mpr ⟨sunrise_mute, ash⟩)⟩

end Front

end

theorem openFront :
    WStep (ExpressLaw Outpost Store Bid Award Credit CapsuleExposure.Regular)
      (Studio : Front.Seen) := by
  filter_upwards
  intros
  exact Front.see

open Front

theorem greet : WStep (Seen) (: Greeting) := by
  filter_upwards
  intros
  exact ⟨⟨_, Seen.entered.ok, Seen.entered.eq⟩, ⟨_, _, Seen.flashed.ok, Seen.flashed.eq⟩,
    Seen.waved.ok, Seen.waved.eq⟩

end StableCascade.ReturnCalibration

end

end OAI.MathematicalPhysics.NavierStokes
