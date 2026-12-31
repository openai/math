module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdFillBase
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthRegion
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthExteriorDefs
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill.XPair.XExportDefs -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill.Fixture -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Background.SecondEDampDefs -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.MacroCoupler -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdKitCast

-- internal

/-!
# Installed fields for macroscopic propagation

On three regions (interior; the two X continuations), package the
fields that macroscopic propagation will see: slow host, actual field,
local equation settings, norms and scale weight. Inputs from EFill and
EXLow. Properties in `Climate`.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

open ER Cyl

/-- Regions of the exterior continuation X. -/
@[expose] def Cyl.Side.region : Side → Region
  | .inner => .annulus
  | .outer => .exterior

/-- Inverse-subpower room beyond the macroscopic exit. -/
def Ep.macroX [Epoch] [Cur] : ℝ := /-impl-/ Ep.Fill.XPair.pad

/-- Exterior approximate solution of EXLow. -/
def Ep.gX [Epoch] [Cur] : Side → TenF := /-impl-/ Ep.Fill.XPair.actual

namespace Region

/-- Fields for the positive damping norms (pair of tensors).
Use the same norms `flatDamp` as in packet construction, here
extended off tube to the torus. -/
def norms [Epoch] [Cur] : Region → X 4 → Ten ℝ × Ten ℝ := /-impl-/
  fun R => Ep.Fill.fixture (Ep.flatStation.dampNorm R.rulingSide)

/-- Macroscopic slow host. -/
def host [Epoch] [Cur] : Region → TenF := /-impl-/
  fun
  | .interior => (Ep.gHostNiceOn Ep.tuned) ∘
      (fun x => X.cons (x 0) (Ep.Fill.fixture X.tail x))
  | .annulus => Ep.Fill.XPair.host .inner
  | .exterior => Ep.Fill.XPair.host .outer

/-- Local equation settings, as torus fields.
In the interior use settings from the station law frozen on
a nice uncut field, in the X regions the bare settings. -/
def aux [Epoch] [Cur] : Region → AuxF := /-impl-/
  fun R => Ep.Fill.fixture (match R with
    | .interior => ((Ep.station.law .inner).freeze (Ep.gUNiceOn Ep.tuned)).a
    | _ => (Ep.station.par R.rulingSide).base.a)

/-- Scale weight, excluding exponential-in-time factor. -/
def rho [Epoch] [Cur] : Region → X 4 → ℝ := /-impl-/
  fun R => Real.exp ∘ Ep.Fill.fixture
    (fun x => ell R.rulingSide x + Fourth.Shape.red.rate R * x 0)

@[expose] section
variable [Epoch] [Cur]

/-- Actual field in the region, including fast phases if any. -/
def actual : Region → TenF
  | .interior => Ep.gStar
  | .annulus => Ep.gX .inner
  | .exterior => Ep.gX .outer

/-- Frozen local equation used in propagation. -/
def frozen (R : Region) : Frozen := ⟨R.aux, 0, 0⟩

/-- Macroscopic region. In applications (particularly in the interior),
stay at an inverse-subpower clearance from its complement, via `safeAt`.
In particular, interior locations with such clearance are far enough from
the axis that we are clear of clip effects. -/
def safe : Region → Set (X 4)
  | .interior => Ep.Wpunct 58
  | .annulus => Ep.zoneX .inner 0.8 Ep.macroX
  | .exterior => Ep.zoneX .outer 0.8 Ep.macroX

def safeAt (R : Region) (δ : ℝ) (x : X 4) : Prop :=
  Metric.closedBall x δ ⊆ R.safe

end

end Region

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
