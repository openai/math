module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Factory
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.VX.License
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.AmbientField.TrialAtmosphere
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.ReturnCalibration.Balance

/-!
# Assembly points for real persistence

Top level of the dependency graph. Calls align through `rig`
at Col scales. Includes an important input to pressures
and calibration: issuing an impulse from mint keys.

## Assemble the raw stage

Along a `Scale`, after allocation of the chambers and the actuator
panels. The chamber itself is immutable at this point, with its
immense Col court. The only data choices left:

* `Anchor`: raw smooth realization of the gauge point path.
* `Vent`: extension for arbitrary pressure inputs.
* `Opening`: prepared entry vorticity at the basepoint.

These are totally independent. Downstream applications and
intermediate results just use `rig i`.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.VectorCalculus
open OAI.MathematicalPhysics.NavierStokes.Restart
open OAI.MathematicalPhysics.NavierStokes.StableCascade
open OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.LocalControl
open Analysis.AsymptoticField ChamberPackets IV LayerGeneration

class Anchor where
  path : RepresentativeSequence (ℝ → R3)

class Vent [Params] where
  duct : RepresentativeSequence Duct

class Opening where
  vorticity : RepresentativeSequence (R3 → R3)

variable [Params] [Scale] [Scenery] [Cage.Cloud] [Cache] [Premiere]
variable [Width] [FourierSynthesis.Machine] [ReturnCalibration.Coupon]
  [ReturnCalibration.Coins] [AmbientField.TrajectoryColumnBounds]
variable [Anchor] [Vent] [Opening]

def panel (i : ℕ) : Panel where
  b := Cache.p i
  P := Premiere.program i
  Λ := FourierSynthesis.Machine.spectrum i
  q := Width.panel i
  target := FourierSynthesis.Machine.target i
  base := reprSeq ReturnCalibration.Coins.ideal i

def rig (i : ℕ) : Rig (index i) where
  s := VX.schedule Cage.Cloud.sky i
  c := Scenery.c i
  f := Scenery.f i
  panel := panel i
  anchor := Anchor.path i
  duct := Vent.duct i
  H := (AmbientField.TrajectoryColumnBounds.trial ReturnCalibration.Coupon.ideal).per i
  omega := Opening.vorticity i

/-! ## Proof dependencies -/

open Experiment

class Awake : Prop where
  rates : Ev i, (index i).bank.Ready
  persistent : Ev i, ChamberPersistence.Persistent (rig i).s (rig i).c (rig i).f
  ticketed : Ev i, (rig i).tickets

class Visits : Prop where
  slots : Ev i, (rig i).Slots

class Outdoor : Prop where
  climate : Ev i, (rig i).Climate

class Rated : Prop where
  pressure : Ev i, (rig i).Pressure

class Auditory : Prop where
  audible : Ev i, (rig i).Audible
  moments : Ev i, (rig i).Moments

class Installed : Prop where
  factory : Ev i, (rig i).Factory

/-! ## Enrollment on a visit -/

variable [View] [VX.Spotlight] [Relay.Helm] [VX.Theater]

class Minted : Prop where
  dark : Ev i, ∀ k r, (rig i).Visit 0 k r →
    ChamberPersistence.Qualified (rig i).s (rig i).c (rig i).f k r 0
  issue {Z : ∀ i, (Width.panel i).Z → ℝ} {z : VX.Keys} : Represents Z z →
    ∀ {k : RepresentativeSequence ChamberPersistence.Booking}
      {r : RepresentativeSequence ℝ}, (Ev i, (rig i).Visit (Z i) (k i) (r i)) →
    ∀ {K q}, VX.Column View.S z K q →
      ∃ π : RepresentativeSequence VF,
        (Ev i, ChamberPersistence.Qualified (rig i).s (rig i).c (rig i).f (k i) (r i) (π i)) ∧
        (Ev i, ChamberPersistence.Aboard (rig i).c (π i)) ∧
        q.Launches VX.Theater.scene Scenery.c π

end PressureFeedback.LocalControl

end

end OAI.MathematicalPhysics.NavierStokes
