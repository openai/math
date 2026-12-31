module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.LocalControl.Theater
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.LocalControl.InputTuning
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.PressureCalendar.Port

/-!
# Atmosphere on calibration tests and proxy tests
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.MathematicalPhysics.NavierStokes.Restart
open OAI.MathematicalPhysics.NavierStokes.StableCascade
open OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates
open scoped OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.LocalControl
open Analysis.AsymptoticField ChamberPackets IV LayerGeneration Experiment
open Set

namespace Rig

variable [Params] {u : Index} (R : Rig u)

/-- Load a wind change at unit speed, with the same base as the
pressure probes. -/
def testLoad (h : VX.Field) : VX.Loadout :=
  ⟨.mk (fun _ => R.B.ν) 1 R.H, .mk 0 0 h, 0⟩

/-- Testing a pair of winds (actual and model). -/
def Tested (h h' : VX.Field) :=
  ChamberPersistence.Admits R.s R.c R.f (R.testLoad h) ∧
  ChamberPersistence.Target R.s R.c R.f (R.testLoad h).A₁ h'

def Reusable (h : VX.Field) :=
  ∀ v ∈ Icc (u.bank.a 998) (u.bank.x 1), ChamberPersistence.Proxy u.bank R.s h v h

end Rig

variable [Params] [Scale] [Scenery] [Cage.Cloud] [Cache] [Premiere]
variable [Width] [FourierSynthesis.Machine] [ReturnCalibration.Coupon]
  [ReturnCalibration.Coins] [AmbientField.TrajectoryColumnBounds]
variable [Anchor] [Vent] [Opening]

class PanelAir : Prop where
  breeze (d) : Ev i,
    let h := (AmbientField.TrajectoryColumnBounds.panel d).per i
    (rig i).Tested h h ∧ (rig i).Reusable h
  turn (d) : Ev i,
    let h := (AmbientField.TrajectoryColumnBounds.turn d).per i
    (rig i).Tested h ((AmbientField.TrajectoryColumnBounds.panel d).per i) ∧ ∀ t ≤ (rig i).s.a, h t = 0
  /-- On the same set of indices, control both the panel wind and its change under turning.
  Both bounds hold at the larger radius of construction. -/
  gevrey_bounds (d) : Ev i,
    let p := (AmbientField.TrajectoryColumnBounds.panel d).per i
    let t := (AmbientField.TrajectoryColumnBounds.turn d).per i
    let rate := (index i).P 510
    VX.GevreyBound rate (rig i).s p ((index i).P 858.5) ∧
    VX.GevreyBound rate (rig i).s (t - p) ((index i).P 1002)⁻¹

variable [LocalProgram.Clock] [Relay.Helm] [VX.Theater]

/-- Temporal wind proxies for mercury pressure readings. Usage:
given tuning for an input pair,

* the extension of the proxy is close in primitive on the whole
  model workspace and time (even in the filled region);
* at active label positions its evaluation represents the Col wind
  prescribed by those coefficients. -/
class Blowing : Prop where
  toward {g f H J m} : Tuning g f H J m →
    PressureCalendar.Faces VX.Theater.scene
      (.air (PressureCalendar.wideWind H + PressureCalendar.singWind J)) →
    (Ev i, ChamberPersistence.Proxy (bills i) (rig i).s ((rig i).wind (g i))
      ((bills i).a 998) ((rig i).wind (f i))) ∧
    Cargo.Invitation.Winds VX.Theater.scene Scenery.f
      (.air (PressureCalendar.wideWind H + PressureCalendar.singWind J))
      (fun i => (rig i).wind (f i))

/-- The panel wind at calibration code `c`. -/
abbrev Cal.air (c : ReturnCalibration.Coupon.Code) := AmbientField.TrajectoryColumnBounds.panel c

end PressureFeedback.LocalControl

end

end OAI.MathematicalPhysics.NavierStokes
