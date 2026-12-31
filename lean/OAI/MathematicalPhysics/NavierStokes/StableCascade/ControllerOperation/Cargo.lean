module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.ControllerOperation.Recipe
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.WakeConstruction.Receipt
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.RegularStages.Game
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.OneSlotEstimatesCriterion


open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates
open scoped OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade.ControllerOperation

open Analysis.AsymptoticField RegularStages CapsuleExposure CascadeTransport
open scoped FastCol

variable [Scale] [Params] [Width] [Activation.Screens]

/-!
## Dry activation

Feed Main a game's packets, but with zero analog arrival. Keep this
input fixed as sky varies. Use through Wake in invisible playback.
-/

namespace Main
open Arrow Width

abbrev dryPacket (p : (Direct .pass).X) : (Direct .pass).X :=
  (p.1, 0, p.2.2)

variable [Gates] [WakeConstruction.Palette]

namespace Dry

open Gates

/-- Enter's fax. -/
def enterFax (p : (Direct .pass).X) : Sky ⇝ Sky ×ₚ Fax :=
  Arrow.id.prod ((enter .early).comp (Arrow.id.prod (const p.2.2)))

def inspect (p : (Direct .pass).X) : Sky ×ₚ Fax ⇝ Cup .early :=
  ((survey .early (.bank .early)).comp (fst.prod (snd.prod (const p.1.1)))).prod
  ((survey .early .data).comp (fst.prod (snd.prod (const p.1.2))))

abbrev Hallway := Sky ×ₚ Fax ×ₚ Fax

/-- Reports through Flash. -/
def castFax (s : Tags .early) (p : (Direct .pass).X) : Sky ×ₚ Fax ⇝ Hallway :=
  fst.prod (snd.prod ((flash .early s).comp (fst.prod (inspect p))))

/-- Cue formula from Lit. -/
def quiet : Early panel ⇝ Z panel :=
  lin (fun e => (2 : 𝓡) • bias panel e)

def post (s : Tags .early) : Sky ×ₚ Fax ⇝ Sky ×ₚ Qty .data ×ₚ Z panel :=
  fst.prod ((wand s.2).prod (quiet.comp (fst.comp (dial .early s.1))))

def writer (s : Tags .early) : Hallway ⇝ Out :=
  WakeConstruction.Palette.run.comp <| (post s).comp (fst.prod (snd.comp snd))

def charge : Fax ×ₚ Out ⇝ Out :=
  (fst.plus (fst.comp snd)).prod (snd.comp snd)

/-- Through Wake. -/
def exitFax (s : Tags .early) : Hallway ⇝ Out :=
  charge.comp ((add.comp snd).prod (writer s))

end Dry

/-- Run through the Writer without analog arrival, from arrival packet `p`. -/
def dry (s : Tags .early) (p : (Direct .pass).X) : Sky ⇝ Out :=
  (Dry.exitFax s).comp ((Dry.castFax s p).comp (Dry.enterFax p))

abbrev dryFilm (m : Mode) (f : Film) := dry m.main f.land2.val

abbrev FilmOut (f : Film) : Out.X :=
  (f.enter2.val + f.flash2.val + f.brush.l.val, f.brush.r.val)

variable [Tests.Instrument] [FrameRegistration.Ops] [AmbientField.StageMaps]
  [CascadeTransport.Express] [CascadeTransport.Fleet]
  [Activation.Engine] [PortObservation.Op]

/-- Sky fee for the dry route; use as an ordinary activation; matches
a non-overridden analog-silent ($v=0$) film, with the latter's cue appropriate for the price
of sky activation slopes. -/
class DryLaw : Prop where
  reg s p : (dry s p).Reg (Budget.fee 929.5)
  bake {s p a} : (dry s p).Ok a → Bake s (a, dryPacket p) ((dry s p).out a)
  base {m f} : Valid m f → m.override = none → f.v.val = 0 →
    Call (dryFilm m f) f.sky.val (FilmOut f)
  spin {m f δ} : Valid m f → m.override = none → f.v.val = 0 →
    let a := (f.sky.val, δ)
    let o := (dryFilm m f).run a
    WakeConstruction.Spin m.main f.z.val a (Dot.rest f.land2.val) 0 o.l o.r

end Main

/-!
## Actualized game

After calibration we play the game with the controller running.
Packets are actualized on all wires carrying analog and queue signals.
-/

/-- Carry along actual packets in queue and analog batches. -/
structure Cargo where
  film : Film
  qIn : (Batch .issue .queue).X
  qLand : (Batch .accept .queue).X
  qSent : (Batch .send .queue).X
  qPass : (Batch .pass .queue).X
  qIssued : (Batch .issue .queue).X
  aSent : (Batch .send .analog).X
  aLand : (Batch .pass .analog).X

namespace Cargo
variable (c : Cargo)

abbrev packet : (SideQ .issue).X := (c.film.packet.val, c.qIn)
abbrev land : (SideQ .accept).X := (c.film.land.val, c.qLand)
abbrev side : (SideQ .send).X := (c.film.side.l.val, c.qSent)
abbrev direct : (Direct .send).X :=
  (c.film.direct.l.val, c.aSent, c.film.direct.r.r.val)

abbrev pass : (SideQ .pass).X := (c.film.pass.l.val, c.qPass)
abbrev land2 : (Direct .pass).X :=
  (c.film.land2.l.val, c.aLand, c.film.land2.r.r.val)

abbrev issue : (SideQ .issue).X := (c.film.issue.l.val, c.qIssued)

abbrev minusIn : Minus.Inp.X := (c.film.fog.val, c.land)
abbrev minusOut : Minus.Out.X := (c.film.minus.val, c.side, c.direct)
abbrev mainIn : Main.Inp.X := (c.film.sky.val, c.land2)
abbrev mainOut : Main.Out.X := Main.FilmOut c.film

end Cargo

variable [Tests.Instrument] [FrameRegistration.Ops] [AmbientField.StageMaps]
  [CascadeTransport.Express] [CascadeTransport.Fleet]
  [Gates] [WakeConstruction.Palette] [Activation.Engine] [PortObservation.Op]

/-- Execution claim on a game transcript carrying actual analog and queue wires. -/
structure Actualized (m : Mode) (c : Cargo) : Prop where
  valid : RegularStages.Valid m c.film
  arrive : Call Fleet.a.sideQ (c.film.air0.val, c.packet) c.land
  minus : Minus.Bake m.minus c.minusIn c.minusOut
  sail : Call ship1 (c.film.air1.val, c.side) c.pass
  thru : Call shipM (c.film.airM.val, c.direct) c.land2
  main : Main.Bake m.main c.mainIn c.mainOut
  issue : Call ship2 (c.film.air2.val, c.pass) c.issue

/-! ## Saddle and Rider -/

open Budget
open Real (exp)

/-- Ports of an actualized slot, in edge coordinates. -/
abbrev Freight :=
  ZPort width KPort.X JPort.X (SideQ .issue).X

abbrev Wagon := (KPort ×ₚ JPort ×ₚ SideQ .issue).X

abbrev Cargo.recv (c : Cargo) : Wagon :=
  (c.film.k.val, (c.film.j.val, c.film.d.val, c.film.w.val), c.packet)

abbrev Cargo.supply (c : Cargo) : Wagon :=
  (c.film.give.l.val, c.film.give.r.l.val, c.issue)

/-- Installed station, operator and model responses. -/
class Saddle where
  mode : Mode
  z₀ : Freight
  S : Freight →L[𝓡] Freight
  /-- Input is deviation from `z₀`. -/
  cargo : Freight → Cargo

variable [Saddle] [Width.Poly]

abbrev Saddle.give (x : Freight) : Freight :=
  Ball.dispatch _ (cargo x).supply

open Saddle

abbrev radiusLog := vp 952

/-- Response on the calibrated domain. `cargo x` is the modeled through-slot
shipment on deviation input `x`, meeting a Taylor test at the station and
priced through actual packet signals. -/
structure Triplicate (x : Freight) : Prop extends Actualized mode (cargo x) where
  vis : (cargo x).film.vis.val = cpowN (-(vp 936))
  noOffset : (cargo x).film.offset.val = 0
  pose_small : ‖(cargo x).film.poseIn.val‖ ≤ exp (-0.5 * vp 936)
  recv : (cargo x).recv = Ball.gather _ (z₀ + x)
  taylor : ‖give x - z₀ - S x‖ ≤ exp (-1.8 * radiusLog)
  near {A t} (h : Offered mode A t) :
    ‖(t (cargo x).film).val - (t (cargo 0).film).val‖ ≤ exp (-vp 951.9)

/-- Local calibrated response and stable first-order return at the saddle. -/
class Rider : Prop where
  positive : 0 < radiusLog
  coercive : ZPort.Coercive S (exp (radiusLog / 20))
  fixed : give 0 = z₀
  response {x : Freight} : ‖x‖ ≤ exp (-radiusLog) → Triplicate x

end StableCascade.ControllerOperation

end

end OAI.MathematicalPhysics.NavierStokes
