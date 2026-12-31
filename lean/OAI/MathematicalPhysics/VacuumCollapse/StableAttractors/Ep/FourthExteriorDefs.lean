module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoords
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.EpochCarrier

import Mathlib.Analysis.SpecialFunctions.SmoothTransition -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeWork -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.SixthConeRemoteDefs -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthViewSmooth -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthExteriorPeriod

-- internal

/-!
# Exterior continuation parameters

Used in EXPlan, EXLow, EXVac, EXBand, EXUltra and EXClose.

`Cyl.Side` indexes the two solves: annulus (.inner) and exterior cylinder (.outer).
We do much of the solving on the torus. Zones deliberately
use cylinder coordinates, while support uses torus coordinates. The `startX` and
`postX` functions are torus versions; `zoneX` is inside the cylinder.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

open Cyl Epoch

@[expose] section
variable [Epoch]

/-- Width exponent for horizon layers. -/
def υX := tiny 19_200_000

/-- Layer width. Powers of this also in use (nested layers). -/
def widthX [Cur] := H.val ^ (-υX)

/-- Regularity parameter for continuation. -/
def nX : Side → ℕ
  | .inner => num 19_300_001
  | .outer => num 19_300_000

/-- Output accuracy and order budget (final continuation comparisons).
Keeps room for universal costs earlier than 19_290_000. -/
def keepX := num 19_290_000

/-- Cap and size allowed as input to the band solve. -/
def bandInX := big 20_000_000

/-- Size budget in required norms for output from band solve. -/
def bandOutX := big 22_000_000

/-- Precision and derivative order for vacuum (constraint and reduced residual). -/
def vacX := num 23_000_000

/-- Precision and derivative orders for approximate reference residual and collar
comparisons. Includes budget for ANNULAR constraint recovery sufficiently high for
the needed precision at the entrance of the exterior cylinder solve. -/
def lowX := num 26_000_000

/-- Slow cap exponent of host (after `lowX`). -/
def hostX := tiny 27_000_000

end

-- begin internal

namespace EX

/- Fixed torus radius for the exterior, saturated at both ends. -/

private def baseRadius (x : X 4) : ℝ :=
  let r := rad x
  Real.smoothTransition (4*r - 0.5) * r +
    Real.smoothTransition (4*r - 5) * (1.5-r)

private def base := baseRadius ∘ foldX

/- Correct by the horizon certificate on the central region only, smoothing
the correction at a scale much smaller than the post layers in the estimate. -/

private def localAdjust [Epoch] [Cur] (x : X 4) :=
  if rad x < 0.5 then cert .outer x - base x else 0

private def adjust [Epoch] [Cur] := localAdjust ∘ foldX

end EX

-- end internal

/-- Smooth periodic inlet defining function (higher=future). In the annulus
it is `radial / rimDelta`; on the exterior overlap, `200 * (1 - rad)`. -/
def startX [Epoch] [Cur] : Side → X 4 → ℝ := /-impl-/
  fun
    | .inner => fun x => Ep.radial x / rimDelta
    | .outer => fun x => 200 * (1 - EX.base x)

/-- Smooth periodic end defining function. Annulus: `rad - 0.95` near `rad = 0.95`.
Exterior: smoothed radial certificate at station horizon (positive post). -/
def postX [Epoch] [Cur] : Side → X 4 → ℝ := /-impl-/
  fun
    | .inner => fun x => Ep.radial x - 0.7
    | .outer => fun x => 0.25 - (EX.base x + H.blur .omni (widthX^10) EX.adjust x)

@[expose] section
variable [Epoch] [Cur]

/-- The support requirement, imposed on periodic fields.
`a = 3` in band and nonlinear correction. -/
def StartsX {E : Type*} [Zero E] (s : Side) (a : ℝ) (f : X 4 → E) : Prop :=
  ∀ x, startX s x < a → f x = 0

/-- Between inlet `a` and post level `b` — part of the cylinder. -/
def zoneX (s : Side) (a b : ℝ) : Set (X 4) :=
  {x | x ∈ tube 1 ∧ a ≤ startX s x ∧ postX s x ≤ b}

/-- Target solution zone. -/
def solveZoneX (s : Side) := zoneX s 3 (widthX^5)

/-- Vacuum accuracy zone for approximate continuation. -/
def vacZoneX (s : Side) := zoneX s 1.5 widthX

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
