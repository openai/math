module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.VolleyCalendar
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PortEnvironment.Armor
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.StressInverse.ProbeBudget.World
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Show
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Motor.Canteen
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast

/-!
# Station choices

Naming the spacetime workspace and desk. The field
`assignment` identifies the abstract desk with the
definition by station choices; generally this equality
can be used outright with no dependent casts.

`Anchored` does not need the banner. In P this includes prices
for building the slots (auxiliary pantry `basement`) as well
as for the layer solver's flat gauges.

`Shape` includes compatibility with the Engine.

These are separated essentially by parameter set. E.g.,
for many uses it's cheaper to just assume `Datebook` than
to carry all the parameters needed to even talk about
`Assigned`. All hold for the same calendars.

See `Station` for the actual choice and certifications.
-/

open OAI.Analysis.AsymptoticField.GaugeSpace OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback

open PressureFeedback NonlinearStack Analysis.AsymptoticField
open scoped FastCol Matrix Matrix.Norms.Elementwise

section
variable [Scale] [p : Params]

open Cadence
open Material (Farm)
open BufferedCylinder (Day Hall Appointment Signal)
variable [BufferedCylinder.Day] [BufferedCylinder.Hall] [Material.Farm]

namespace CoupledStages

variable [Calendar]

class Datebook : Prop where
  U : world.U = (LaunchDepth.Track.screen Cadence.t1) nodeN
  W : world.W = yard 8
  start : world.start = Cadence.t1.start nodeN
  dx : world.dx = PolarPhase.spatial 407 423
  da : world.da = PolarPhase.EP.plan.da
  core : ghostCore = yard 6.05
  stars (s) : (pantry s).stars = ∅
  tame (s) (f) : (pantry s).tame f
  q0 (s) : (pantry s).q0 = 0
  r (s) : (pantry s).r = fun t => Real.log (d₁ nodeN t)
  ledger (s : Stage) : (pantry s).ledger = Playbill.front s.launch

class Assigned [Encore] [Act] [BufferedCylinder.Appointment]
    [BufferedCylinder.Signal] [LaunchLabels.Address]
    [ReferenceMotion.Plate] [JoinedLayer.Page] : Prop where
  assignment (s : Stage) :
    (desk s) = s.launch.desk PortEnvironment.cargoE

class Hosted [Return.Baseline] : Prop where
  desk_world (s) : (desk s).World
  loaded (s : Stage) : PortEnvironment.Loaded s.launch (desk s)
  tier (s) : (desk s).tier = .E

end CoupledStages

namespace RP

variable [Calendar]

class Datebook : Prop where
  U : world.U = (LaunchDepth.Track.screen Cadence.t1) nodeStar
  W : world.W = yard 8
  start : world.start = Cadence.t1.start nodeStar
  dx : world.dx = PolarPhase.spatial 435 455
  da : world.da = PolarPhase.P.plan.da
  stars : pantry.stars = ∅
  tame (f) : pantry.tame f
  q0 : pantry.q0 = 0
  r : pantry.r = 0
  depth : Calendar.depth_rate = fun t => Real.log (d₁ nodeStar t)

class Assigned [Encore] [Act] [BufferedCylinder.Appointment]
    [BufferedCylinder.Signal] [LaunchLabels.Address]
    [Playbill.GhostID] : Prop where
  assignment :
    desk = launch.desk (PortEnvironment.cargoP (Playbill.GhostID.g.y 0 nodeStar))

class Hosted [Return.Baseline] : Prop where
  desk_world : desk.World
  loaded : PortEnvironment.Loaded launch desk
  tier : desk.tier = .P

end RP
end

section
variable [Scale] [p : Params]

namespace CoupledStages

variable [Calendar]

class Anchored : Prop where
  cap (s t v) : world.dx * v = (desk s).L.cap t v
  start (s) : world.start = (desk s).launch
  floor (s) : world.U ×ˢ world.W = (desk s).D
  U (s) : world.U = (desk s).U
  ledger (s) : (pantry s).ledger = (MovingDomain.Ledger.turn (desk s).L) world.da
  anchor (s) : A = Motor.anchor (desk s) world
  follows : Chamber.Follows A 0
  reads (s) : ∀ t ∈ world.U, ∀ x ∈ world.W, ∀ θ, world.pathF (x, θ) A t =
    (MovingDomain.frame (desk s).Y (t, x), MovingDomain.frame (MovingDomain.dot (desk s).Y) (t, x))
  price (s) : (pantry s).stock.F.B A (p.B 309)
  arena (s) : Motor.Arena (desk s) (pantry s)

theorem Anchored.pantry_ok [Anchored] (s) : (pantry s).OK :=
  (Anchored.arena s).patch.ok

theorem Anchored.world_ok [Anchored] : world.OK :=
  (Anchored.pantry_ok .ghost).world

variable [StageGeometry]

class Shape : Prop where
  heading (s) : (flag s).Heading (pantry s)
  wide_banner (s) : banner.Heading (pantry s)
  surface (s) : PolarPhase.Surface PolarPhase.EP.plan (flag s)
  setup (s) : Setup (score s).stack (pantry s).stock terms
  pref (s) : DifferentialLayer.DPred ((score s).stack.pref 0) A
  matched (s) : Motor.Matches (desk s) (score s) (pantry s)

theorem Shape.ok [Shape] (s) : (score s).OK := (Shape.matched s).score

end CoupledStages

namespace RP

variable [Calendar]

class Anchored : Prop where
  cap (t v) : world.dx * v = desk.L.cap t v
  basement_ok : basement.OK
  start : world.start = desk.launch
  floor : world.U ×ˢ world.W = desk.D
  U : world.U = desk.U
  ledger : pantry.ledger = (MovingDomain.Ledger.turn desk.L) world.da
  anchor : A = Motor.anchor desk world
  follows : Chamber.Follows A 0
  reads : ∀ t ∈ world.U, ∀ x ∈ world.W, ∀ θ, world.pathF (x, θ) A t =
    (MovingDomain.frame desk.Y (t, x), MovingDomain.frame (MovingDomain.dot desk.Y) (t, x))
  price : basement.stock.F.B A (p.B 350)
  flat : pantry.stock.F.B A (p.B 459)
  arena : Motor.Arena desk pantry

theorem Anchored.pantry_ok [Anchored] : pantry.OK :=
  Anchored.arena.patch.ok

theorem Anchored.world_ok [Anchored] : world.OK :=
  Anchored.pantry_ok.world

variable [BannerID]

class Shape : Prop where
  heading : banner.Heading pantry
  basement : banner.Heading basement
  setup : Setup score.stack pantry.stock terms
  pref : DifferentialLayer.DPred (score.stack.pref 0) A
  matched : Motor.Matches desk score pantry

theorem Shape.ok [Shape] : score.OK := Shape.matched.score

end RP
end

/-! ### P cap and depth facts -/

namespace RP
open Cadence
open OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PolarPhase (pr)

section
wvariable Ink

theorem dx_cap (x) :
    banner.dx * x = StressInverse.cap (PolarPhase.pr 435) (PolarPhase.pr 440) x := by
  rw [Ink.surface.uses.dx]
  exact spatial_cap 435 440 x

end

variable [Scale] [p : Params]
wvariable BufferedCylinder.Day BufferedCylinder.Hall

abbrev dStar := d₁ nodeStar

wvariable GridOK

lemma star_le : nodeStar ≤ t1.m := GridOK.star.lt.le

wvariable Depth₁

lemma one_d (t) : 1 ≤ dStar t := Depth₁.line.one_le star_le t

lemma d_price [Separated p] (t) : dStar t ≤ PolarPhase.pr 451 :=
  (Depth₁.line.ceiling star_le t).trans <| GridOK.star.hi.trans (by tfast)

end RP

end PressureFeedback

end

end OAI.MathematicalPhysics.NavierStokes
