module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.FinalInsertion.ApertureScript
public import OAI.Analysis.AsymptoticField.Thicken
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.VR.Reel
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.FinalInsertion.Room
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.PressureIntervalAndTags

open OAI.Analysis.AsymptoticField.PlanarIsometry
open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.SmoothRepresentative
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.FinalInsertion

open Analysis.AsymptoticField Set Cadence
open Material
open BufferedCylinder (Day)
open scoped FastCol
open Real (exp)

section

def Station.isPort : Station → Bool
  | .port _ => true
  | _ => false

variable [Scale]

/-- Longitude data; issued by pressure station planners. High lamp value
means occupied or allowed to occupy. -/
class Marker where
  lamp : 𝓡 → 𝓡
  focus : 𝓡 → 𝓡
  tilt : Fin 17 → 𝓡 → 𝓡

variable [LaunchLabels.Address] [BufferedCylinder.Day] [Act]

/-- Port aperture slice. -/
def litPort [Marker] (r : 𝓡) : Set AsymptoticVector3 :=
  {x | Fringe 1 r (Marker.lamp (x 2))}

def Qpatch (r : 𝓡) : Set AsymptoticVector3 :=
  {x | ∃ s : Station, s.isPort = false ∧ x ∈ s.patch r}

def Bzone : Set AsymptoticVector3 :=
  {x | WindingPlacement.phase (x 2) ∈ WindingPlacement.fan none 0.199}

variable [Marker]

/-- Occupancy zones. -/
def Azone := litPort 0.9 ∪ Qpatch 0.03

def angle [Farm] := yard 7.2 ∩ Azone
def ink [Farm] := yard 7.2 ∩ (Azone ∪ Bzone)

/-- Angle lanes for response computations. The lamp margin ensures
the focus is flat here. For Q use the .04 buffer. -/
def lanes [Farm] := yard 7.4 ∩ (litPort 0.2 ∪ Qpatch 0.04)

class MarkerLaw [p : Params] : Prop where
  lamp_regular : Regular Marker.lamp
  lamp_jet (z) : JetBound {v | ‖v‖ ≤ exp (-p.B 810.2)} Marker.lamp z 1
  base {x : AsymptoticVector3} : Marker.lamp (x 2) ≠ 0 → ∃ i, x ∈ (Station.port i).island
  focus_regular : Regular Marker.focus
  deriv (z) : ‖dirDerivWithin univ 1 Marker.focus z‖ ≤ exp (p.B 810.2)
  plateau {x : AsymptoticVector3} : Marker.lamp (x 2) ≠ 0 ∨ x ∈ Qpatch 0.04 → ∀ z,
    ‖z - x 2‖ ≤ exp (-p.B 810.8) → Marker.focus z = Marker.focus (x 2)
  low (z) : PressureLaw.hand (-1) ≤ ShearAmplifier.cutL (Marker.focus z)
  tilt_regular (j) : Regular (Marker.tilt j)
  tilt_jet (j z) :
    JetBound {v | ‖v‖ ≤ exp (-p.B 810.2)} (Marker.tilt j) z (exp (Expo.κ * 1.642))

variable [VorticityPreparation.LaunchDepth.Cabinet]

/-- Curved horizontal carrier row. -/
def longitude (z : 𝓡) : AsymptoticVector2 := O2.rotate2 (-WindingPlacement.theta z) ![1, 0]

class LongitudeLaw [p : Params] : Prop where
  reg : Regular longitude
  unit (z) : longitude z ⬝ᵥ longitude z = 1
  jet (z) : JetBound {v | ‖v‖ ≤ exp (-p.B 800)} longitude z 1
  axis {i z} : WindingPlacement.phase z ∈ WindingPlacement.halo i → longitude z = row i
  island (s : Station) {x} (hx : x ∈ s.island) : ∀ z,
    ‖z - x 2‖ < exp (-p.B 800) → longitude z = s.e

def issue : Master.Reed := ⟨longitude, Marker.tilt⟩

/-- Stage acceptance. -/
class Issued [Stage] [Params] : Prop where
  reed : Stage.reed = issue
  ready : Stage.reed.Ready

open Filter in
lemma plateau_axis [p : Params] [Stage] [Issued] [LongitudeLaw]
    (s : Station) {x} (hx : x ∈ s.island) :
    Stage.reed.axis =ᶠ[nhds (x 2)] fun _ => s.e := by
  rw [Issued.reed]
  exact Metric.eventually_nhds_iff.mpr
    ⟨_, Real.exp_pos _, fun _ hz =>
      LongitudeLaw.island s hx _ (by simpa [dist_eq_norm] using hz)⟩

variable [Room] [Farm] [Gates]

/-- Longitude mandate on apertures through the chamber. This says
even the more permissive gate outside solo is blank off occupancy. -/
class QMandate : Prop where
  occupy (i : Fin 17) (hi : i < 2) (x : AsymptoticVector3 × Ang) (hx : x.1 ∈ Room.world.W) (a : Ang)
    (ha : ∀ k, Master.slot k ≠ i → a k = 0) :
    x ∉ Gates.main i a → x.1 ∈ yard 7.2 ∩ Qpatch 0.03

class PortMandate : Prop where
  occupy (i : Fin 17) (hi : 2 ≤ i) (x : AsymptoticVector3 × Ang) (hx : x.1 ∈ Room.world.W) (a : Ang)
    (ha : ∀ k, Master.slot k ≠ i → a k = 0) :
    x ∉ Gates.main i a → x.1 ∈ yard 7.2 ∩ litPort 0.9

end

/-!
## Workspace and buffer licenses

All `yard` levels permit small shifts. For aperture and angle-lane
regions, permit substantially less vertical movement. Through the
`Screen` we mark their closed-up supports, for realization.

The angular occupancy is longitude-driven. Even where material
is moving over a wide horizontal range, a single orientation is
operative, and the variation of the curved phase along horizontal
lines is exactly linear.
-/

variable [Scale]
variable [LaunchLabels.Address] [BufferedCylinder.Day] [Act] [Marker] [Farm]

abbrev workspace := yard 7.6
abbrev active := yard 7.4 ∩ WindingPlacement.active

variable [p : Params]

structure Margin (U : Set AsymptoticVector3) : Prop where
  op : OpenRep U
  nearby {x y} : x ∈ U →
    ‖y - x‖ ≤ exp (-p.B 281) → ‖y 2 - x 2‖ ≤ exp (-p.B 810.4) → y ∈ U

/-- Occupancy facts for the through-solver geometry. -/
class Zoned : Prop where
  angle : Margin FinalInsertion.angle
  ink : Margin FinalInsertion.ink
  lanes : Margin FinalInsertion.lanes
  has {x} : x ∈ FinalInsertion.litPort 0.9 → ∃ i, x ∈ (Station.port i).island
  painted {x} : x ∈ Azone → ∃ s : Station, x ∈ s.island
  b_eq : Bzone = WindingPlacement.eraCore ∩ WindingPlacement.lanes true
  a_inner : Azone ⊆ WindingPlacement.eraCore ∩ WindingPlacement.lanes false
  inset : FinalInsertion.angle ⊆ FinalInsertion.lanes
  in_active : FinalInsertion.ink ⊆ active
  lanes_inner : FinalInsertion.lanes ⊆ WindingPlacement.eraCore ∩ WindingPlacement.lanes false
  lanes_active : FinalInsertion.lanes ⊆ active
  level {x} : x ∈ FinalInsertion.lanes → ∀ y, ‖y - x 2‖ ≤ exp (-p.B 810.8) →
    Marker.focus y = Marker.focus (x 2)
  /-- Cutoff into the symbol room, used on the workspace. -/
  pad : ∃ φ : AsymptoticVector3 → 𝓡, Regular φ ∧
    (∀ x, JetBound {v | ‖v‖ ≤ exp (-p.B 281) ∧ ‖v 2‖ ≤ exp (-p.B 810.4)} φ x 1) ∧
    (∀ x ∈ FinalInsertion.lanes, φ x = 1) ∧ ∀ x ∉ WindingPlacement.lanes false, φ x = 0

/-- Reuse one screen for all placement legs. -/
class Tracery where
  screen : VR.Screen

open Tracery

/-- Markers are 0.9 thresholded except for strict inner. -/
class Drawn [Tracery] : Prop where
  patch : VR.Patch screen (yard 8)
  axis : screen.axis = row
  freq : screen.K = Master.freq
  halo {x} : x ∈ yard 8 → ∀ {i}, WindingPlacement.phase (x 2) ∈ WindingPlacement.halo i →
    screen.W (x 2) ≤ -0.9 ∧ screen.lane (x 2) = i
  inner {x} : x ∈ workspace → screen.C x < -0.9
  angle {x} : x ∈ angle → screen.A x < -0.9
  quiet {x} : x ∈ yard 7.2 ∩ Bzone → screen.B x < -0.9
  marker {x} : screen.A x ≤ 0.9 → x ∈ lanes
  tight {x} : VR.tight screen x → x ∈ active

end PressureFeedback.FinalInsertion

end

end OAI.MathematicalPhysics.NavierStokes
