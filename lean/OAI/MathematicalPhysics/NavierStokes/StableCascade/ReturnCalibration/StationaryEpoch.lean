module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.ReturnCalibration.Afterglow
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.ReturnCalibration.Waiver
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Thread
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Sign
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Clip
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.WakeConstruction.Receipt
import OAI.Analysis.AsymptoticField.Tropical.NormRules

/-!
# The epoch

Perform the whole stationary play at the issued address. In particular
the return payload is used exactly as head input, with Main and Minus
emissions the trial ones. Note the ignition override here.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.MathematicalPhysics.NavierStokes.PressureFeedback
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates
open scoped OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

public noncomputable section

namespace StableCascade.ReturnCalibration

open Analysis.AsymptoticField RegularStages CapsuleExposure Home WakeConstruction Activation
open CascadeTransport
open scoped FastCol

namespace Era
open Afterglow Cruise

/-! ## Home film plan -/

section
wvariable Home Coupon Sun Moon Studio Repinning.Base AmbientField.StageMaps Express Fleet Gates
  WakeConstruction.Palette Engine PortObservation.Op ControllerOperation.Seeds

private abbrev setting (w : ControllerOperation.Ticket) : Mode :=
  ⟨ControllerOperation.Seeds.early, ControllerOperation.Seeds.late,
    Palette.bits, some w.select, some address.2⟩

private abbrev cargo := (issued address).1

private abbrev wind0 : (Load .arrive .sign).X := (tour .arrive address, cargo.2.2)
private abbrev wind1 : (Load .sail .sign).X := (tour .sail address, 0)
private abbrev wind2 : (Load .issue .sign).X := (tour .issue address, (passed address).1.2.2)

private abbrev lamp := light address

private abbrev burn := Engine.run.out (Studio.fill address)

/-- Film, indexed by firmware's remaining wires. -/
private def reel (l : Dot (ControllerOperation.Late Width.panel).X) (y : Dot Mic.X)
    (m : Dot (ControllerOperation.Meter Width.panel).X) : Film where
  head := .rest (0, 0, 0, 0, cargo)
  tides := 0
  offset := 0
  pose := .rest (post address.1)
  fog := 0
  air := .rest (sunrise, env address.1)
  land := .rest (landed address)
  splash0 := .rest (Fleet.splash0.out wind0)
  wet0 := 0
  enter := 0
  surveyL := .rest (cup address).1
  surveyE := .rest (cup address).2.1
  surveyD := .rest (cup address).2.2
  flash := .rest lamp
  micRead := .rest (mic address)
  tray := .rest (tray address)
  dial := .rest (dial address)
  lit := l
  pigment := 0
  y := y
  v := 0
  exit := 0
  minus := .rest (Moon.program address)
  mintL := .rest packers.1.1.1
  mintE := .rest packers.1.1.2.1
  mintD := .rest packers.1.1.2.2
  mintMic := .rest packers.1.2.1
  mintQ := .rest packers.2
  mintE2 := .rest direct.1.1
  mintD2 := .rest direct.1.2
  mintA := .rest direct.2.1
  mintSeed := .rest direct.2.2
  pass := .rest (passed address)
  land2 := .rest Front.land
  splash1 := .rest (Fleet.splash1.out wind1)
  wet1 := 0
  enter2 := .rest Studio.enter
  surveyE2 := .rest (Front.cup Studio.enter).1
  surveyD2 := .rest (Front.cup Studio.enter).2
  flash2 := .rest Studio.flash
  analog := .rest Front.analog
  tray2 := .rest Front.tray
  dial2 := .rest Front.dial
  wand := .rest Studio.wand
  meter := m
  z := .rest address.2
  brush := .rest (Studio.swatch address)
  burn := .rest burn
  main := .rest (Sun.program address)
  issue := .rest (issued address)
  splash2 := .rest (Fleet.splash2.out wind2)
  wet2 := 0
  other := .rest (Moon.program address)
  beam := .rest (PortObservation.Op.send.out spool)

wvariable Daybreak Playback SmallCoins

private lemma home (l y m) :
    AtHome (reel l y m) := by
  refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, ?_, ?_⟩
  · let v := PortObservation.Op.send.out spool
    change max ‖v.1 - 0‖ (max
      (max ‖v.2 - 0‖ ‖(post address.1).1.1.1.2 - 0‖) ‖cargo - cargo‖) ≤ _
    obtain ⟨a, b⟩ := max_le_iff.mp Playback.residual
    rw [Playback.zero, sub_zero, sub_zero, sub_zero, sub_self, norm_zero, norm_zero]
    exact max_le a (max_le (max_le b (Real.exp_pos _).le) (Real.exp_pos _).le)
  · exact ControllerOperation.within_of_small Daybreak.held.ready.faint

end

/-! ## Wiring the plan

Collect arrow calls. -/

section
variable [Scale] [Params]

private lemma report (a b c d e : Fax.X) (h : a + b + c + d = e) :
    Still report4 (a, b, c, d) e :=
  ⟨trivial, Prod.ext h (by change (0 : Fax.X) + 0 + 0 + 0 = 0; simp)⟩

variable [Width]

private lemma offset [Tests.Instrument] : Still insertOffset 0 0 :=
  ⟨trivial, Prod.ext (map_zero Tests.offset) (map_zero Tests.offset)⟩

private lemma splash [HarmonicTransfer.FarApart] {l : Leg} {T} {m : Method l}
    {s : Load l .sign ⇝ T ×ₚ Fax} (law : SplashLaw m s)
    (x : (Load l .sign).X) (h : (m.ride .sign).Ok x) :
    Still s x (s.out x) ∧ Still (scaleVis (T ×ₚ Fax)) (0, s.out x) 0 := by
  have ok := (law.ok x).mpr h
  have cap := law.bound ok
  refine ⟨law.reg.at_rest ok,
    max_le (norm_zero.trans_le (Real.exp_pos _).le) (cap.trans (by trop)),
    Prod.ext (zero_smul _ _) ?_⟩
  change (0 : 𝓡) • s.out x + (0 : 𝓡) • 0 = 0
  simp

end

theorem presentStep :
    WStep (Tests.Instrument Front.Seen Daybreak Studio.Opened Playback SmallCoins
      Studio.Offering Cheap Pace AmbientField.Stage Vacuum Outpost
        FrameRegistration.Stage Script PortObservation.Op.Law
      ControllerOperation.Welcome Store FleetLaw Afterglow.EveningNews HarmonicTransfer.FarApart)
      (Epoch Epochal EpochKeys : AtNoon) := by
  filter_upwards
  intros
  -- Calling the posed air at zero weather perturbation.
  have stamp : Stamp address.1 := Daybreak.held.ready.pack
  have pose : Still FrameRegistration.Ops.pose 0 (post address.1) := by
    rw [← Script.rest_eq, ← FrameRegistration.Stage.zero]
    exact FrameRegistration.Stage.reg.at_rest
      ((FrameRegistration.Stage.ok 0).mpr (norm_zero.trans_le (inv_pos.mpr (Real.exp_pos _)).le))
  have fog : Still AmbientField.StageMaps.minus (toFog address.1) 0 := by
    rw [← Vacuum.fog stamp]
    exact AmbientField.Stage.minusReg.at_rest (Vacuum.minus_ok stamp)
  have air : Still AmbientField.StageMaps.main (toSky address.1) (sunrise, env address.1) := by
    rw [← Vacuum.clear stamp]
    exact AmbientField.Stage.mainReg.at_rest (Vacuum.main_ok stamp)

  -- Trips with exact return. Direct express to Main.
  have a := EveningNews.taken Daybreak.held
  have loaded := a.loaded
  obtain ⟨s₀, w₀⟩ := splash FleetLaw.splash0 wind0 loaded.arrive.ok.2.2
  obtain ⟨s₁, w₁⟩ := splash FleetLaw.splash1 wind1 loaded.sail.ok.1.2.2
  obtain ⟨s₂, w₂⟩ := splash FleetLaw.splash2 wind2 loaded.issue.ok.1.2.2
  have cross : Still shipM (sailAir address.1, direct) Front.land := by
    rw [Outpost.fixed stamp]
    exact Front.Seen.landed
  have flash := Store.flash a.primed
  have mint := Store.minted a.primed

  -- Emissions and their reporting.
  have brush := Cheap.reg.at_rest (Studio.Opened.inked Daybreak.held.ready)
  have fire := Pace.reg.at_rest (Studio.Opened.filled Daybreak.held.ready)
  have minus : Still report3 (0, lamp, 0) (Moon.program address) := by
    refine ⟨trivial, Prod.ext ?_ ?_⟩
    · change 0 + lamp + 0 = Moon.program address
      rw [zero_add, add_zero, EveningNews.data]
    · change (0 : Fax.X) + 0 + 0 = 0
      simp
  have main :
      Still report4 (Studio.enter, Studio.flash, (Studio.swatch address).1, burn)
        (Sun.program address) := by
    rw [Studio.Offering.main]
    exact report _ _ _ _ _ rfl
  have other : Still report4 (Moon.program address, 0, 0, 0) (Moon.program address) :=
    report _ _ _ _ _ (by simp)

  -- Final wires.
  have beam := PortObservation.Op.Law.reg.at_rest Playback.admissible
  obtain ⟨w, l, y, m, light, emit, sense, drive, meter, launch⟩ :=
    ControllerOperation.Welcome.entry
      (reel 0 0 0) ControllerOperation.Seeds.early rfl rfl rfl rfl rfl rfl
      a.read Front.Seen.read a.tray Front.Seen.dial

  suffices valid : Valid (setting w) (reel l y m) by
    let : Epoch := ⟨setting w, reel l y m⟩
    exact ⟨inferInstance, ⟨home l y m, valid⟩, ⟨rfl, rfl, w, rfl⟩,
      ⟨rfl, rfl, rfl, rfl, rfl⟩⟩
  exact {
    small := norm_zero.trans_le (inv_nonneg.mpr (sq_nonneg _))
    feedback := rfl
    offset := offset
    pose := pose
    fog := fog
    air := air
    land := loaded.arrive
    splash0 := s₀
    wet0 := w₀
    enter := a.entered
    surveyL := a.late
    surveyE := a.early
    surveyD := a.data
    flash := flash
    micRead := a.read
    tray := a.tray
    dial := a.dial
    lit := light
    pigment := emit
    y := sense
    v := drive
    exit := Store.shadow
    minus := minus
    mintL := mint ..
    mintE := mint ..
    mintD := mint ..
    mintMic := mint ..
    mintQ := mint ..
    mintE2 := mint ..
    mintD2 := mint ..
    mintA := mint ..
    mintSeed := mint ..
    pass := loaded.sail
    land2 := cross
    splash1 := s₁
    wet1 := w₁
    enter2 := Front.Seen.entered
    surveyE2 := Front.Seen.early
    surveyD2 := Front.Seen.data
    flash2 := Front.Seen.flashed
    analog := Front.Seen.read
    tray2 := Front.Seen.tray
    dial2 := Front.Seen.dial
    wand := Front.Seen.waved
    meter := meter
    z := launch
    brush := brush
    burn := fire
    main := main
    issue := loaded.issue
    splash2 := s₂
    wet2 := w₂
    other := other
    beam := beam }

/-!
## Shelf and daybreak

At the issued epoch, the shelf credits on both sides follow
from empty weather and play validity.
-/

open Epoch

theorem epochStockStep : WStep (AtNoon Epochal ExchangeMoments.Lined) (: EpochStock) := by
  filter_upwards
  intros
  have v := Epochal.valid
  have a : Aura.Triple film.fog.val film.enter.val film.flash.val film.exit.l.val :=
    ⟨⟨⟨_, v.enter.1, v.enter.val⟩, ⟨_, _, v.flash.1, v.flash.val⟩⟩,
      ⟨_, v.exit.1, congrArg Prod.fst v.exit.val⟩⟩
  have b : Aura.Pair .early film.sky.val film.enter2.val film.flash2.val :=
    ⟨⟨_, v.enter2.1, v.enter2.val⟩, ⟨_, _, v.flash2.1, v.flash2.val⟩⟩
  constructor
  · rw [AtNoon.fog] at a ⊢
    exact ExchangeMoments.Lined.minus a
  · rw [AtNoon.clear] at b ⊢
    exact ExchangeMoments.Lined.main b

end Era

end StableCascade.ReturnCalibration

end

end OAI.MathematicalPhysics.NavierStokes
