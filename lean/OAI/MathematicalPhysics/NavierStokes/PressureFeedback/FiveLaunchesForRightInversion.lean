module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Slot
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Ports.Dial


open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.PortEnvironment

open Cadence Ports Analysis.AsymptoticField
open LaunchDepth (Track)
open BufferedCylinder (Day Hall)
open scoped FastCol

inductive Launch where
  | Ghost | Proto | Duo | Strip | K
deriving DecidableEq

namespace Launch
variable [Scale] [p : Params] [BufferedCylinder.Day]

/-- Latest pin gate; always T1. -/
def pinGate : Launch → ℕ
  | .K => nodeQ
  | .Strip => nodeP
  | _ => nodeE

def light : Launch → ℝ
  | .K => 1.09 * p.B 700
  | .Strip | .Duo => p.B 353
  | _ => p.B 328

/-- Default width is `reach / exp shade`. -/
def shade (L : Launch) := if L = .K then p.B 1050 else 2 * L.light

variable [BufferedCylinder.Hall]

def dial (L : Launch) : Dial where
  stop := t1.gate L.pinGate + 2 * spacer
  beacon := cpowN L.light
  load := Real.exp L.shade

/-- Activation threshold (e.g., for support constraints in the solver). -/
def activate [BufferedCylinder.Appointment] : Launch → 𝓡
  | .K => t1.gate activateQ
  | .Strip => t1.gate activateP
  | _ =>
    let m := BufferedCylinder.Appointment.booking.first
    (m.low + m.turn) / 2

variable [Encore] [Act]

def track : Launch → LaunchDepth.Track
  | .K => t2
  | _ => t1

def node : Launch → ℕ
  | .K => nodeV
  | .Strip => nodeStar
  | _ => nodeN

/-- Clock for motion. -/
def clock (L : Launch) := L.dial.clock.restrict (LaunchDepth.Track.screen L.track L.node)

/-- Inner band for incident vorticity and certain moment corrections. -/
def inner : Launch → ℝ
  | .K => 6.34
  | .Strip => 6.08
  | _ => 1.5

/-- Ordinary stress band. -/
def body : Launch → ℝ
  | .K => 6.38
  | .Strip => 6.12
  | _ => 2

/-- Full workspace band for vorticity and force. -/
def edge : Launch → ℝ
  | .K => 7.2
  | .Strip => 7
  | .Ghost => 6.05
  | _ => 6.28

end Launch
end PressureFeedback.PortEnvironment

/-! ## The slack interval

Suffix from the reactivation junction. This is the clock for testing
accommodation of rough verticals.
-/

namespace PressureFeedback.VorticityClearance

open Analysis.AsymptoticField Cadence Set
open BufferedCylinder (Day Hall)

variable [Scale] [Params] [BufferedCylinder.Day] [BufferedCylinder.Hall]

abbrev dock := Ports.hours ∩ (LaunchDepth.Track.suffixBand t1) nodeJ

abbrev air := PortEnvironment.Launch.Strip.dial.clock.restrict dock

end PressureFeedback.VorticityClearance

end

end OAI.MathematicalPhysics.NavierStokes
