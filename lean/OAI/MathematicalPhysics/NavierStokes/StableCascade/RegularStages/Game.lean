module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.CascadeTransport.Transit
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Ports
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Hooks
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.WakeConstructionPayload
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.PortObservation.Payload
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.AmbientField.AtmosphereStages
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.RegularStages.SolvingStageSystems
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.CommonClock


open OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade.RegularStages
open Analysis.AsymptoticField

/-! ## Inputs -/

variable [Scale] [Params] [Width]

/-- Packet port (queue excluded). -/
abbrev BPort := CascadeTransport.Side .issue

/-- Whole ports. Regular k; singular, rate excess, accumulated excess;
packet. For inputs k is in own time, the other histories in child time.
For supplies, the reverse. -/
abbrev Port := KPort ×ₚ JPort ×ₚ BPort

/-- Visibility and static strength. -/
abbrev Switch := VS.r ×ₚ VS.r

/-- Offset (or clamp) input and exogenous control. -/
abbrev Levers := Act ×ₚ Act

/-- Play input, external (water walls not included). -/
abbrev Head := Switch ×ₚ Levers ×ₚ Port

/-- GL state space. Uses the full supply, no suppression of dead cargos,
with the same packet units as in the chamber game. -/
abbrev space [Width.Poly] := setup BPort

abbrev KEdges := VS.of (Budget.edge → KPort.X)
abbrev JEdges := VS.of (Budget.edge → JPort.X)

/-- Ports in edge coordinates (`space.Z`). -/
abbrev Rack := KEdges ×ₚ JEdges ×ₚ BPort

/-- Row space of the plant. -/
abbrev RowVS := Levers ×ₚ Rack

/-- Input in clamped coordinates. -/
abbrev Panel := Switch ×ₚ RowVS

example [Width.Poly] : RowVS.X = (space.V × space.Z) := rfl

/-- Discrete settings, held fixed in the solver and calculus. -/
structure Mode where
  early : CapsuleExposure.Setting .early
  late : CapsuleExposure.Setting .late
  data : CapsuleExposure.Data
  knobs : ControllerOperation.Knobs Width.panel
  override : ControllerOperation.Override Width.panel

abbrev Mode.minus (m : Mode) : CapsuleExposure.Tags .late := (m.late, m.early, m.data)
abbrev Mode.main (m : Mode) : CapsuleExposure.Tags .early := (m.early, m.data)

/-- A fixture at which to define a plant. -/
structure Fixture where
  mode : Mode
  panel : Panel.X

/-! ## Transcript -/

open CapsuleExposure
variable [Activation.Screens]

/-- Feedback channels, for the three wet emissions. Includes the
return wall in the Main environment. -/
noncomputable abbrev Tides :=
    CascadeTransport.Tide0 ×ₚ CascadeTransport.Tide1 ×ₚ CascadeTransport.Tide2

noncomputable abbrev Splash0 := CascadeTransport.Tide0 ×ₚ Fax
noncomputable abbrev Splash1 := CascadeTransport.Tide1 ×ₚ Fax
noncomputable abbrev Splash2 := CascadeTransport.Tide2 ×ₚ Fax

set_option genInjectivity false in
/-- A simulation trace. We keep both base and tangent on each wire.
Fields in simulation order (after opening up the tide feedback).
Suffix 2 on hall variables indicates Main as opposed to Minus.
`splash` emissions are before visibility scaling; `wet`, after. -/
structure Film where
  head : Dot Head.X
  tides : Dot Tides.X
  -- Exterior
  offset : Dot FrameRegistration.Offset.X
  pose : Dot FrameRegistration.Bundle.X
  fog : Dot Fog.X
  air : Dot (Sky ×ₚ AmbientField.WEnv).X
  -- Arrival trip
  land : Dot (CascadeTransport.Side .accept).X
  splash0 : Dot Splash0.X
  wet0 : Dot Splash0.X
  -- Minus: through flash
  enter : Dot Fax.X
  surveyL : Dot (Qty (.bank .late)).X
  surveyE : Dot (Qty (.bank .early)).X
  surveyD : Dot (Qty .data).X
  flash : Dot Fax.X
  -- Minus: measurements
  micRead : Dot Mic.X
  tray : Dot (Tray .late).X
  dial : Dot (Dial .late).X
  lit : Dot (ControllerOperation.Late Width.panel).X
  pigment : Dot (Qty .sign).X
  y : Dot Mic.X
  v : Dot Act.X
  -- Minus: exit
  exit : Dot (Fax ×ₚ Batch .send .sign).X
  minus : Dot Fax.X
  mintL : Dot (Batch .send (.bank .late)).X
  mintE : Dot (Batch .send (.bank .early)).X
  mintD : Dot (Batch .send .data).X
  mintMic : Dot (Batch .send .mic).X
  mintQ : Dot (Batch .send .queue).X
  mintE2 : Dot (Batch .send (.bank .early)).X
  mintD2 : Dot (Batch .send .data).X
  mintA : Dot (Batch .send .analog).X
  mintSeed : Dot (Batch .send .seed).X
  -- Concurrent trips
  pass : Dot (CascadeTransport.SideQ .pass).X
  land2 : Dot (CascadeTransport.Direct .pass).X
  splash1 : Dot Splash1.X
  wet1 : Dot Splash1.X
  -- Main: through flash
  enter2 : Dot Fax.X
  surveyE2 : Dot (Qty (.bank .early)).X
  surveyD2 : Dot (Qty .data).X
  flash2 : Dot Fax.X
  -- Main: measurement and actuation
  analog : Dot Act.X
  tray2 : Dot (Tray .early).X
  dial2 : Dot (Dial .early).X
  wand : Dot (Qty .data).X
  meter : Dot (ControllerOperation.Meter Width.panel).X
  z : Dot (ControllerOperation.Z Width.panel).X
  -- Main: brush, burn (through cavity)
  brush : Dot (Fax ×ₚ Activation.Wake).X
  burn : Dot Fax.X
  main : Dot Fax.X
  -- Issuing trip
  issue : Dot (CascadeTransport.SideQ .issue).X
  splash2 : Dot Splash2.X
  wet2 : Dot Splash2.X
  -- Read-out
  other : Dot Fax.X
  beam : Dot (KPort ×ₚ FrameRegistration.Jet).X

instance : Nonempty Film := by
  constructor; constructor <;> exact 0

namespace Film
-- Marking accessors explicitly noncomputable avoids costly code generation.
variable (f : Film)

noncomputable abbrev vis : Dot 𝓡 := f.head.l.l
noncomputable abbrev power : Dot 𝓡 := f.head.l.r
noncomputable abbrev x : Dot Act.X := f.head.r.l.l
noncomputable abbrev u : Dot Act.X := f.head.r.l.r
noncomputable abbrev port : Dot Port.X := f.head.r.r
noncomputable abbrev k : Dot KPort.X := f.port.l
noncomputable abbrev j : Dot FrameRegistration.Jet.X := f.port.r.l.l
noncomputable abbrev d : Dot FrameRegistration.Rate.X := f.port.r.l.r.l
noncomputable abbrev w : Dot FrameRegistration.Rate.X := f.port.r.l.r.r
noncomputable abbrev packet : Dot BPort.X := f.port.r.r

noncomputable abbrev envWall : Dot AmbientField.Wall.X := f.tides.r.r.r

noncomputable abbrev poseIn : Dot FrameRegistration.Input.X := ⦗f.k, f.d, f.j, f.offset⦘
noncomputable abbrev gear : Dot FrameRegistration.Gear.X := f.pose.l
noncomputable abbrev feed : Dot FrameRegistration.Feed.X := f.gear.l.r
noncomputable abbrev note : Dot FrameRegistration.Note.X := f.gear.r.l
noncomputable abbrev slotting : Dot FrameRegistration.Slotting.X := f.gear.l.l
noncomputable abbrev feedMinus : Dot FrameRegistration.Jet.X := f.pose.r.l.l
noncomputable abbrev feed0 : Dot FrameRegistration.Jet.X := f.pose.r.l.r
noncomputable abbrev feed1 : Dot FrameRegistration.Feed1.X := f.pose.r.r.l
noncomputable abbrev feed2 : Dot FrameRegistration.Feed2.X := f.pose.r.r.r
noncomputable abbrev sky : Dot Sky.X := f.air.l

noncomputable abbrev air0 : Dot (CascadeTransport.Air .arrive).X := ⦗f.feed0, f.tides.l⦘
noncomputable abbrev air1 : Dot (CascadeTransport.Air .sail).X := ⦗f.feed1, f.tides.r.l.l⦘
noncomputable abbrev airM : Dot (CascadeTransport.Air .toMain).X := ⦗f.feed1, f.tides.r.l.r⦘
noncomputable abbrev air2 : Dot (CascadeTransport.Air .issue).X := ⦗⦗f.feed2, f.main⦘, f.tides.r.r.l⦘

noncomputable abbrev cup : Dot (Cup .late).X := ⦗f.surveyL, f.surveyE, f.surveyD⦘
noncomputable abbrev cup2 : Dot (Cup .early).X := ⦗f.surveyE2, f.surveyD2⦘
noncomputable abbrev dr : Dot Mic.X := f.tray.r.l
noncomputable abbrev dv : Dot Act.X := f.tray.r.r

noncomputable abbrev mintIn : Dot (Fog ×ₚ Fax ×ₚ Fax).X := ⦗f.fog, f.flash, f.exit.l⦘

noncomputable abbrev side : Dot (CascadeTransport.SideQ .send).X :=
  ⦗⦗⦗f.mintL, f.mintE, f.mintD⦘, f.mintMic, f.exit.r⦘, f.mintQ⦘

noncomputable abbrev direct : Dot (CascadeTransport.Direct .send).X :=
  ⦗⦗f.mintE2, f.mintD2⦘, f.mintA, f.mintSeed⦘

noncomputable abbrev beamIn : Dot PortObservation.Payload.X :=
  ⦗⦗⦗f.note, f.feed.r.r.r.l⦘, f.w⦘, f.main, f.other⦘

/-- Feedback output. -/
noncomputable abbrev sendTides : Dot Tides.X :=
  ⦗f.wet0.l, f.wet1.l, f.wet2.l⦘

/-- Port supply. -/
noncomputable abbrev give : Dot Port.X :=
  ⦗f.beam.l, ⦗f.beam.r, f.slotting.r⦘, f.issue.l⦘

end Film

/-! ## Cutoffs for comparison -/

open Set

structure ThroughJ (t : Hyper ℝ) (a b : JPort.X) : Prop where
  j : EqOn a.1 b.1 (Ico 0 t)
  d : EqOn a.2.1 b.2.1 (Ico 0 t)
  w : EqOn a.2.2 b.2.2 (Ico 0 t)

structure ThroughPort (s t : Hyper ℝ) (a b : Port.X) : Prop where
  k : EqOn a.1 b.1 (Ico 0 s)
  j : ThroughJ t a.2.1 b.2.1
  packet : a.2.2 = b.2.2

structure DeliveryInput (x y : Head.X) : Prop where
  vis : x.1.1 = y.1.1
  packet : x.2.2.2.2 = y.2.2.2.2
  k : EqOn x.2.2.1 y.2.2.1 (Ico 0 0.055)

structure CavityInput (t) (x y : Head.X) : Prop where
  switch : x.1 = y.1
  levers : x.2.1 = y.2.1
  port : ThroughPort (Age.dn t) t x.2.2 y.2.2

structure Delivery (f g : Film) : Prop where
  air0 : f.air0.val = g.air0.val
  fog : f.fog.val = g.fog.val
  enter : f.enter.val = g.enter.val
  flash : f.flash.val = g.flash.val
  lit : f.lit.val = g.lit.val
  y : f.y.val = g.y.val
  through : ThroughJ 0.055 f.give.val.2.1 g.give.val.2.1

/-! ## The game -/

open scoped FastCol

def insertOffset [Tests.Instrument] : Act ⇝ FrameRegistration.Offset := Arrow.clm Tests.offset

def report3 : Fax ×ₚ Fax ×ₚ Fax ⇝ Fax :=
  Arrow.lin fun p => p.1 + p.2.1 + p.2.2

def report4 : Fax ×ₚ Fax ×ₚ Fax ×ₚ Fax ⇝ Fax :=
  Arrow.lin fun p => p.1 + p.2.1 + p.2.2.1 + p.2.2.2

abbrev stageFee := Budget.fee 929.4
abbrev loopFee := Budget.fee 929.45
abbrev gameFee := Budget.fee 929.5

def scaleVis (A : VS) : VS.r ×ₚ A ⇝ A :=
  Arrow.smul stageFee

variable [Tests.Instrument] [FrameRegistration.Ops] [AmbientField.StageMaps]
  [CascadeTransport.Express] [CascadeTransport.Fleet]
  [Gates] [WakeConstruction.Palette] [Activation.Engine] [PortObservation.Op]

/-- Run order when water feedback is cut (`tides` treated as an input).
Each field: `R` applied to a stage arrow, its input (read from the transcript
so far) and a fresh output wire. Vary `R` e.g. to specify the simulation equations,
or to certify prices. -/
structure Calls (m : Mode) (R : Rule Film) : Prop where
  -- Exterior
  offset : R insertOffset Film.x Film.offset
  pose : R FrameRegistration.Ops.pose Film.poseIn Film.pose
  fog : R AmbientField.StageMaps.minus (fun f => ⦗f.feedMinus, f.vis⦘) Film.fog
  air : R AmbientField.StageMaps.main (fun f => ⦗f.feed, f.envWall⦘) Film.air
  -- Arrival trip
  land : R CascadeTransport.ship0 (fun f => ⦗f.air0, f.packet⦘) Film.land
  splash0 : R CascadeTransport.Fleet.splash0 (fun f => ⦗f.air0, f.packet.r.r⦘) Film.splash0
  wet0 : R (scaleVis Splash0) (fun f => ⦗f.vis, f.splash0⦘) Film.wet0
  -- Minus: through flash
  enter : R (Gates.enter .late) (fun f => ⦗f.fog, f.land.r.r⦘) Film.enter
  surveyL : R (Gates.survey .late (.bank .late))
    (fun f => ⦗f.fog, f.enter, f.land.l.l⦘) Film.surveyL
  surveyE : R (Gates.survey .late (.bank .early))
    (fun f => ⦗f.fog, f.enter, f.land.l.r.l⦘) Film.surveyE
  surveyD : R (Gates.survey .late .data) (fun f => ⦗f.fog, f.enter, f.land.l.r.r⦘) Film.surveyD
  flash : R (Gates.flash .late m.minus) (fun f => ⦗f.fog, f.cup⦘) Film.flash
  -- Minus: measurements
  micRead : R (Gates.read .late .mic) (fun f => ⦗f.fog, f.enter, f.flash, f.land.r.l⦘) Film.micRead
  tray : R (Gates.tray .late) (fun f => ⦗f.fog, f.flash⦘) Film.tray
  dial : R (Gates.dial .late m.late) (fun f => ⦗f.fog, f.flash⦘) Film.dial
  lit : R (ControllerOperation.choose Width.panel m.knobs) (fun f => ⦗f.tray.l.l, f.dial.l⦘) Film.lit
  pigment : R (ControllerOperation.emit Width.panel) Film.lit Film.pigment
  y : R (ControllerOperation.sense Width.panel) (fun f => ⦗f.lit, f.dr, f.micRead⦘) Film.y
  v : R (ControllerOperation.drive Width.panel) (fun f => ⦗f.lit, f.dv, f.power, f.u⦘) Film.v
  -- Minus: exit
  exit : R Gates.expose (fun f => ⦗f.fog, f.pigment⦘) Film.exit
  minus : R report3 (fun f => ⦗f.enter, f.flash, f.exit.l⦘) Film.minus
  mintL : R (Gates.mint .late (.bank .late) m.late) Film.mintIn Film.mintL
  mintE : R (Gates.mint .late (.bank .early) m.early) Film.mintIn Film.mintE
  mintD : R (Gates.mint .late .data m.data) Film.mintIn Film.mintD
  mintMic : R (Gates.mint .late .mic (blank _)) Film.mintIn Film.mintMic
  mintQ : R (Gates.mint .late .queue (blank _)) Film.mintIn Film.mintQ
  mintE2 : R (Gates.mint .early (.bank .early) m.early) Film.mintIn Film.mintE2
  mintD2 : R (Gates.mint .early .data m.data) Film.mintIn Film.mintD2
  mintA : R (Gates.mint .early .analog (blank _)) Film.mintIn Film.mintA
  mintSeed : R (Gates.mint .early .seed (blank _)) Film.mintIn Film.mintSeed
  -- Concurrent trips
  pass : R CascadeTransport.ship1 (fun f => ⦗f.air1, f.side⦘) Film.pass
  land2 : R CascadeTransport.shipM (fun f => ⦗f.airM, f.direct⦘) Film.land2
  splash1 : R CascadeTransport.Fleet.splash1 (fun f => ⦗f.air1, f.exit.r⦘) Film.splash1
  wet1 : R (scaleVis Splash1) (fun f => ⦗f.vis, f.splash1⦘) Film.wet1
  -- Main: through flash
  enter2 : R (Gates.enter .early) (fun f => ⦗f.sky, f.land2.r.r⦘) Film.enter2
  surveyE2 : R (Gates.survey .early (.bank .early))
    (fun f => ⦗f.sky, f.enter2, f.land2.l.l⦘) Film.surveyE2
  surveyD2 : R (Gates.survey .early .data) (fun f => ⦗f.sky, f.enter2, f.land2.l.r⦘) Film.surveyD2
  flash2 : R (Gates.flash .early m.main) (fun f => ⦗f.sky, f.cup2⦘) Film.flash2
  -- Main: measurement and actuation
  analog : R (Gates.read .early .analog)
    (fun f => ⦗f.sky, f.enter2, f.flash2, f.land2.r.l⦘) Film.analog
  tray2 : R (Gates.tray .early) (fun f => ⦗f.sky, f.flash2⦘) Film.tray2
  dial2 : R (Gates.dial .early m.early) (fun f => ⦗f.sky, f.flash2⦘) Film.dial2
  wand : R (Gates.wand m.data) (fun f => ⦗f.sky, f.flash2⦘) Film.wand
  meter : R (ControllerOperation.meter Width.panel) (fun f => ⦗f.dial2.l, f.analog, f.dv⦘) Film.meter
  z : R (ControllerOperation.launch Width.panel m.override)
    (fun f => ⦗f.dial2.l, f.analog, f.v⦘) Film.z
  -- Main: brush, burn (through cavity)
  brush : R WakeConstruction.Palette.run (fun f => ⦗f.sky, f.wand, f.z⦘) Film.brush
  burn : R Activation.Engine.run (fun f => ⦗f.brush.r, f.air.r⦘) Film.burn
  main : R report4 (fun f => ⦗f.enter2, f.flash2, f.brush.l, f.burn⦘) Film.main
  -- Issuing trip
  issue : R CascadeTransport.ship2 (fun f => ⦗f.air2, f.pass⦘) Film.issue
  splash2 : R CascadeTransport.Fleet.splash2 (fun f => ⦗f.air2, f.pass.l.r.r⦘) Film.splash2
  wet2 : R (scaleVis Splash2) (fun f => ⦗f.vis, f.splash2⦘) Film.wet2
  -- Read-out
  other : R report4 (fun f => ⦗f.minus, f.wet0.r, f.wet1.r, f.wet2.r⦘) Film.other
  beam : R PortObservation.Op.send Film.beamIn Film.beam

/-- Qualified with feedback. -/
structure Valid (m : Mode) (f : Film) : Prop
    extends Calls m (fun g a b => g.At (a f) (b f)) where
  small : ‖f.vis.val‖ ≤ (loopFee ^ 2)⁻¹
  feedback : f.sendTides = f.tides

noncomputable def game (m : Mode) : Script Head Film :=
  ⟨Film.head, Valid m⟩

/-- Output exposed with the overall price. Includes existence of a play
for new slope inputs at each qualified base. -/
abbrev Offered (m : Mode) (A : VS) (t : Film → Dot A.X) : Prop :=
  (game m).Exposed A t gameFee

class Running : Prop where
  pays (m : Mode) : Calls m (fun f _ _ => f.Reg stageFee)
  head (m : Mode) : Offered m Head Film.head
  tides (m : Mode) : Offered m Tides Film.tides
  offers (m : Mode) : Calls m (fun {_ B} _ _ b => Offered m B b)
  give (m : Mode) : Offered m Port Film.give
  unique {m} {f g} : Valid m f → Valid m g → f.head = g.head → f = g
  -- Delivery cutoff: through the Minus measurement, before needing u.
  delivery {m} {f g} (hf : Valid m f) (hg : Valid m g) :
    DeliveryInput f.head.val g.head.val → Delivery f g
  -- Issue and cavity cutoff: through a child prefix.
  cavity {m} {f g} (hf : Valid m f) (hg : Valid m g)
    {t : Hyper ℝ} (ht : t ∈ Icc 0 Age.last)
    (same : CavityInput t f.head.val g.head.val) :
    ThroughPort t (Age.dn t) f.give.val g.give.val

end StableCascade.RegularStages

end

end OAI.MathematicalPhysics.NavierStokes
