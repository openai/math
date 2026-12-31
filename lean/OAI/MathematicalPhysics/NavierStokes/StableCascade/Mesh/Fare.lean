module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Mesh.Wires
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.ControllerOperation.Cargo
public import OAI.MathematicalPhysics.NavierStokes.Singularities.Assembly.Notation
import OAI.Analysis.AsymptoticField.SeparatedParameters.Separated

/-!
# Comparisons to authorized model play

Single-session error bills. This separates the solution argument
from what goes on inside the individual stages: the actual raw wires
generate representatives compared to an authorized model play, at
prescribed accuracies. Compare IV GJ, GM and the use of model
approximation in GP.
-/

open OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade.Mesh

open Analysis.AsymptoticField Budget RegularStages CascadeTransport CapsuleExposure
open scoped FastCol

section

variable [Scale] [Params] [Width] [Activation.Screens]
variable [SlotSession]

class Bench where
  /-- Request to firmware for each test. In fact it will depend
  just on the primary port inputs. -/
  spot : Test → ControllerOperation.Freight

export Bench (spot)

variable [Bench]

class Vouched : Prop where
  small (s : Test) : ‖spot s‖ ≤ Real.exp (-ControllerOperation.radiusLog)

variable [ControllerOperation.Saddle]

noncomputable abbrev model (s : Test) : ControllerOperation.Cargo :=
  ControllerOperation.Saddle.cargo (spot s)

section
wvariable ControllerOperation.Rider Vouched

/-- `model s` is actualized; there are also comparisons to the station. -/
theorem Vouched.response (s : Test) : ControllerOperation.Triplicate (spot s) :=
  ControllerOperation.Rider.response (Vouched.small s)

end

namespace Intake
variable [Intake]

/-- Exact match for inputs; comparison for walls. Wall-input
accuracies are grouped in two tiers (arrive; all others). -/
class Fare : Prop where
  k (s : Test) : Represents (fun i => k (s i)) (model s).film.k.val
  j (s : Test) : Represents (fun i => j (s i)) (model s).film.j.val
  d (s : Test) : Represents (fun i => d (s i)) (model s).film.d.val
  w (s : Test) : Represents (fun i => w (s i)) (model s).film.w.val
  packet (s : Test) : Represents (fun i => packet (s i)) (model s).packet
  water0 (s : Test) : Approximates (Water .late) (pay .arrive s)
    (fun i => water0 (s i)) (model s).film.tides.l.val
  water1 (s : Test) : Approximates (Water .late) (pay .sail s)
    (fun i => water1 (s i)) (model s).film.tides.r.l.l.val
  waterM (s : Test) : Approximates (Water .early) (pay .sail s)
    (fun i => waterM (s i)) (model s).film.tides.r.l.r.val
  water2 (s : Test) : Approximates (Water .late) (pay .sail s)
    (fun i => water2 (s i)) (model s).film.tides.r.r.l.val
  wall (s : Test) : Approximates AmbientField.Wall (pay .sail s)
    (fun i => wall (s i)) (model s).film.tides.r.r.r.val

end Intake

namespace PoseLine
variable [PoseLine]

class Fare : Prop where
  bundle (s : Test) : Represents (fun i => bundle (s i)) (model s).film.pose.val

end PoseLine

namespace ClimateLine
variable [ClimateLine]

class Fare : Prop where
  fog (s : Test) : Approximates Fog (pay .minus s) (fun i => fog (s i)) (model s).film.fog.val
  sky (s : Test) : Approximates Sky (pay .main s) (fun i => sky (s i)) (model s).film.sky.val
  env (s : Test) : Approximates AmbientField.WEnv (pay .main s)
    (fun i => env (s i)) (model s).film.air.r.val

end ClimateLine

namespace Arrival
variable [Arrival]

class Fare : Prop where
  cargo (s : Test) : Approximates (SideQ .accept) (pay .arrive s * fee 930)
    (fun i => cargo (s i)) (model s).land
  water0 (s : Test) : Approximates (Water .late) (pay .arrive s / fee 935)
    (fun i => water0 (s i)) (model s).film.wet0.l.val
  proxy (s : Test) : Approximates Fax (pay .arrive s * fee 930)
    (fun i => proxy (s i)) (model s).film.wet0.r.val

end Arrival

namespace Departure
variable [Departure]

class Fare : Prop where
  side (s : Test) : Approximates (SideQ .send) (pay .minus s * fee 944)
    (fun i => side (s i)) (model s).side
  direct (s : Test) : Approximates (Direct .send) (pay .minus s * fee 944)
    (fun i => direct (s i)) (model s).direct
  proxy (s : Test) : Approximates Fax (pay .minus s * fee 944)
    (fun i => proxy (s i)) (model s).film.minus.val

end Departure

namespace Midpoint
variable [Midpoint]

class Fare : Prop where
  pass (s : Test) : Approximates (SideQ .pass) (pay .sail s * fee 930)
    (fun i => pass (s i)) (model s).pass
  cargo (s : Test) : Approximates (Direct .pass) (pay .sail s * fee 930)
    (fun i => cargo (s i)) (model s).land2
  water1 (s : Test) : Approximates (Water .late) (pay .sail s / fee 935)
    (fun i => water1 (s i)) (model s).film.wet1.l.l.val
  waterM (s : Test) : Approximates (Water .early) (pay .sail s / fee 935)
    (fun i => waterM (s i)) (model s).film.wet1.l.r.val
  proxy (s : Test) : Approximates Fax (pay .sail s * fee 930)
    (fun i => proxy (s i)) (model s).film.wet1.r.val

end Midpoint

namespace Lighthouse
variable [Lighthouse]

class Fare : Prop where
  proxy (s : Test) : Approximates Fax (pay .main s * fee 930)
    (fun i => proxy (s i)) (model s).film.main.val

end Lighthouse

namespace Post
variable [Post]

class Fare : Prop where
  packet (s : Test) : Approximates (SideQ .issue) (pay .issue s * fee 930)
    (fun i => packet (s i)) (model s).issue
  water2 (s : Test) : Approximates (Water .late) (pay .issue s / fee 935)
    (fun i => water2 (s i)) (model s).film.wet2.l.l.val
  wall (s : Test) : Approximates AmbientField.Wall (pay .issue s / fee 935)
    (fun i => wall (s i)) (model s).film.wet2.l.r.val
  proxy (s : Test) : Approximates Fax (pay .issue s * fee 930)
    (fun i => proxy (s i)) (model s).film.wet2.r.val

end Post

/-!
## A pre-session support requirement

Used when setting up reference wall samples. Model wire support
is phrased as existence of supported representatives.
-/

def FirstYear {X : Type*} [Zero X] (f : ℝ → X) : Prop :=
  ∀ t ∉ Set.Ico 0 1, f t = 0

def YearTides {i} (x : Tides.raw i) : Prop :=
  FirstYear (waterAt x.1) ∧ FirstYear (waterAt x.2.1.1) ∧ FirstYear (waterAt x.2.1.2) ∧
  FirstYear (waterAt x.2.2.1) ∧ FirstYear (wallAt x.2.2.2)

class StationTides [Tests.Instrument] [FrameRegistration.Ops]
    [AmbientField.StageMaps] [Express] [Fleet] [Gates]
    [WakeConstruction.Palette] [Activation.Engine] [PortObservation.Op] : Prop where
  first {m f} (h : Valid m f) : ∃ x, Represents x f.tides.val ∧ (Ev i, YearTides (x i))

/-!
## Paying for the absolute messages

The actual messages approximating model supply, **through** each
slice. This form lets us argue by point estimates for the message
formulas and their operands only: no packed-history estimates
for, say, a variant execution with outgoing messages sent as
trajectories. Compare the slot supply estimates used in GP.
-/

namespace Telegraph

open PhysicalCascade Calendar
variable [Calendar] [Swept] [Telegraph]

/-- Testing at child age a, slice knots l, any times t. -/
structure Check (s : Test) (a : ℕ) (l : RepresentativeSequence ℕ)
    (t : RepresentativeSequence ℝ) : Prop where
  trial : Ev i, Trial (s i)
  age : a < maxAge
  through : Ev i, t i ∈ slice i a (l i)

class Fare : Prop where
  k {s a l t} : Check s a l t →
    Approximates (VS.of (Col FrameRegistration.HighJet)) (fee 952.5)⁻¹
      (fun i => k (s i) a (l i))
      ((model s).film.beam.l.val (Hyper.mk t))
  j {s a l t} : Check s a l t →
    Approximates (VS.of (Col FrameRegistration.HighJet)) (fee 952.5)⁻¹
      (fun i => j (s i) a (l i))
      ((model s).film.beam.r.val (Hyper.mk t))
  d {s a l t} : Check s a l t →
    Approximates VS.r (fee 952.5)⁻¹
      (fun i => d (s i) a (l i))
      ((model s).film.slotting.r.l.val (Hyper.mk t))
  w {s a l t} : Check s a l t →
    Approximates VS.r (fee 952.5)⁻¹
      (fun i => w (s i) a (l i))
      ((model s).film.slotting.r.r.val (Hyper.mk t))

end Telegraph

/-!
## Ingress wrappers

These Fuel classes are the immediate premia a stage can use;
in particular one can heat a chamber by invoking the firmware
even though the actual inputs needn't be the precise inputs of
the target model stage.
-/

namespace Departure
open ControllerOperation.Minus
variable [ClimateLine] [Arrival] [Gates]

class Fuel : Prop where
  heats (s : Test) : ∃ x y, Bake ControllerOperation.Saddle.mode.minus x y ∧
    Represents (fun i => (ClimateLine.fog (s i), Arrival.cargo (s i))) x ∧
    ‖x - (model s).minusIn‖ ≤ pay .minus s ∧
    ‖y - (model s).minusOut‖ ≤ pay .minus s * fee 942

end Departure

namespace Lighthouse
open ControllerOperation.Main
variable [ClimateLine] [Midpoint] [Gates] [WakeConstruction.Palette]

class Fuel : Prop where
  heats (s : Test) : ∃ x y, Bake ControllerOperation.Saddle.mode.main x y ∧
    Represents (fun i => (ClimateLine.sky (s i), Midpoint.cargo (s i))) x ∧
    ‖x - (model s).mainIn‖ ≤ pay .main s ∧
    ‖y - (model s).mainOut‖ ≤ pay .main s * fee 929.6

end Lighthouse

end

private theorem ascent [p : Params] [Separated p] :
    (fee 951.6)⁻¹ ≤ (fee 950)⁻¹ :=
  inv_anti₀ (Real.exp_pos _) (Real.exp_le_exp.mpr (by separate))

theorem fuelDeparture :
    WStep (Arrival.Fare ClimateLine.Fare Funded Vouched
      ControllerOperation.Rider ControllerOperation.Minus.Reheat)
      (: Departure.Fuel) := by
  filter_upwards [eventually_isSeparated] with p hp
  intros
  constructor
  intro s
  obtain ⟨x, hx, charge⟩ := (ClimateLine.Fare.fog s).prod
    ((Arrival.Fare.cargo s).mono (Funded.minus s))
  obtain ⟨y, h, hy⟩ := ControllerOperation.Minus.Reheat.warm
    (Vouched.response s).minus
    ((Funded.upper .minus s).trans ascent) charge
  exact ⟨x, y, h, hx, charge, hy⟩

theorem fuelLighthouse :
    WStep (Midpoint.Fare ClimateLine.Fare Funded Vouched
      ControllerOperation.Rider ControllerOperation.Main.Reheat)
      (: Lighthouse.Fuel) := by
  filter_upwards [eventually_isSeparated] with p hp
  intros
  constructor
  intro s
  obtain ⟨x, hx, charge⟩ := (ClimateLine.Fare.sky s).prod
    ((Midpoint.Fare.cargo s).mono (Funded.main s))
  obtain ⟨y, h, hy⟩ := ControllerOperation.Main.Reheat.warm
    (Vouched.response s).main
    ((Funded.upper .main s).trans ascent) charge
  exact ⟨x, y, h, hx, charge, hy⟩

end StableCascade.Mesh

end

end OAI.MathematicalPhysics.NavierStokes
