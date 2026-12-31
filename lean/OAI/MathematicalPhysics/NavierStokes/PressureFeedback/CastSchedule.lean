module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.FinalInsertion.Gallery.Lamp
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.AmbientField.TrialAtmosphere
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Header
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.PressureCalendar.Chart

/-!
# Column schedule

Paper III §RJ.p; Paper IV RC/GI.

* **Actuators:** eligible dials, as used to set the actuators. Includes
  a sharp price on the warm spark when depth is not too large.
* **Calibration:** every coupon. Here integrate even through the end of
  the rough season. Columns predict impulses and emissions; the same
  warm spark, run on into the rough season, tells both stories.

Through this file we are specifying models; no viscous solve, firmware
or unit solutions need yet be compared.
-/

open OAI.Analysis.AsymptoticField SeparatedParameters
open OAI.Analysis.PotentialTheory.BiotSavart OAI.MathematicalPhysics.NavierStokes.Restart
open OAI.MathematicalPhysics.NavierStokes.StableCascade
open OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped Hyperfinite MovingDomain
open scoped OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.ChamberPackets.Cast

open Analysis.AsymptoticField Set MovingDomain Filter Topology
open scoped FastCol Matrix Matrix.Norms.Elementwise

variable [Scale]

open IV LayerGeneration VX Cargo

theorem clearance_of_safe [p : Params] [HarmonicTransfer.Return.Baseline]
    {t x} (h : Repinning.Safe t x) : AmbientField.TrajectoryColumnBounds.clearance t x := by
  intro ht
  exact lt_of_lt_of_le (div_lt_self (norm_pos_iff.mpr HarmonicTransfer.Slot.rStar_pos.ne')
    (Real.one_lt_exp_iff.mpr (p.S_pos _))) (h.cavity (Or.inr ht))

variable [Params] [Width] [FourierSynthesis.Machine] [Theater] [Relay.Helm] [Spotlight] [View]

/-- Book keys for a pulse. A booking includes a sharp price on the impulse.
(This specializes in particular to the actuators.) -/
abbrev Booking (z : VX.Keys) (pulse : PacketField) : Prop :=
  ‖z‖ < 1 ∧ ∃ K k kv, Column View.S z K (.cast k kv pulse) ∧
    ∀ t ∈ View.S.I, ‖View.S.R t‖ ≤ fee 897 →
      ∀ y, ‖K.π t y‖ ≤ fee 900 ^ (-0.49 : ℝ)

section
open FinalInsertion.Gallery LocalProgram

/-- Eligible dials can be booked in the register. -/
class Headliner [Panelist] [Register] : Prop where
  offer {β} : LocalProgram.Play β (fee 548) →
    Booking (Register.encode (Panelist.knob β)) (pulse β)

end

open ReturnCalibration Coupon Cadence Theater

variable [HarmonicTransfer.BufferedCylinder.Day]
  [HarmonicTransfer.BufferedCylinder.Hall] [Act] [Encore]
variable [Coupon] [Coins] [AmbientField.TrajectoryColumnBounds] [Inventory]
open Inventory FinalInsertion.Gallery VX.Spotlight
variable [HarmonicTransfer.Material.Farm]

/-- Proxy incident through placement. -/
def cue (c : Code) : Stream :=
  Function.uncurry (AmbientField.TrajectoryColumnBounds.panel c).wind

/-- Longer performance for calibration. The warm spark doubles
as physical mass (exactly). -/
structure Feature (c : Code) (K : Entry.Spark) (k : PacketField) : Prop where
  column : Column View.S (Coins.bid c) K (.known k (cue c))
  reg : RegularOn (Function.uncurry K.π) (LaunchDepth.Track.screen t2 0 ×ˢ univ)
  places {t} : t ∈ (LaunchDepth.Track.screen t2) 0 →
    Function.support (K.π t) ⊆ MovingDomain.freeze action t '' FinalInsertion.arena
  support {t y} : t ∈ (LaunchDepth.Track.screen t2) 0 → K.π t y ≠ 0 → ‖y‖ ≤ 1
  emission {t} : t ∈ (LaunchDepth.Track.screen t2) 0 →
    estimate c t = SupplementaryPaths.light₂ 0 t • NearlyInternal.cLeray (K.π t)
  through {t} : t ∈ scene.showtime.span →
    ∀ y, K.π t y = mass scene scene.actual k 0 (t, y)
  late {t} : t ∈ scene.showtime.span → estimate c t = NearlyInternal.cLeray (K.π t)
  jet {t} : t ∈ scene.showtime.span → ∀ y,
    JetBound (Metric.closedBall 0 (fee 930)⁻¹) (K.π t) y (fee 930)
  eqn {t} (ht : t ∈ scene.showtime.span) (u : AsymptoticVector3 → AsymptoticVector3)
    (rides : ∀ x ∈ FinalInsertion.arena, u (action (t, x)) = MovingDomain.dot action (t, x))
    (v : AsymptoticVector3 → AsymptoticVector3)
    (source : v = (bid c).incident t ∨ v = fun y => cue c (t, y))
    (y : AsymptoticVector3) :
    dirDerivWithin univ 1 (K.π · y) t + dirDerivWithin univ (u y) (K.π t) y +
      (jacobianWithin univ u y)ᵀ *ᵥ K.π t y =
      (NearlyInternal.cLeray (K.π t) y + v y) ⨯₃ fire.w t y

/-- Coupons. Includes also the cold clause prior to launch. -/
class Schedule : Prop where
  feature (c) : ∃ K k, Feature c K k
  cold {t} : t ≤ t2.launch → forecast t = 0 ∧ ∀ c, estimate c t = 0

end PressureFeedback.ChamberPackets.Cast

/-!
## Actuator launch columns

Interface to the sharp response probes (Paper IV).
The solver must be called on actuator inputs that

* carry the **same** pulse as in pressure analysis;
* come furnished with through-pivot models as needed for the
  momentum prediction;
* already get a powerful discount before arriving at rough chambers;
* fit the linear meter law.

Here we certify the individual columns of such a family.
-/

namespace PressureFeedback.Actuator

open Analysis.AsymptoticField PressureFeedback ChamberPackets VX Tests RegularStages LayerGeneration
open scoped FastCol

variable [Scale] [Params] [Width] [Instrument] [LocalProgram.Panelist]
variable [Theater] [Relay.Helm] [FourierSynthesis.Machine] [View] [Spotlight]
variable [Trigger]

class Ignites : Prop where
  column {u : U} : ‖u‖ ≤ 1 →
    Cast.Booking (Trigger.spark u) (LocalProgram.pulse (PressureCalendar.speaker u))

end PressureFeedback.Actuator

end

end OAI.MathematicalPhysics.NavierStokes
