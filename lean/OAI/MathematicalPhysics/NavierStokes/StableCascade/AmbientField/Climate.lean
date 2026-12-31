module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.PhysicalCascade.Valve
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Capstan
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Downbeat

/-!
# Raw atmosphere in the physical run

Operands and claims at *every* session (not just on mesh trial
branches). We update the residual relative to the literal chamber
score. In Main we define `fire` for use on `[.18,end)`, not necessarily
at the last endpoint; it includes the late Valve term `e`, which need
not obey any Gevrey bounds and lies outside `env`. The agreement
clauses are for the imposed drift *before* adding self-interaction.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace StableCascade
open Set Filter Topology
open scoped FastVector ContDiff

namespace AmbientField
open Analysis.AsymptoticField
open scoped FastCol
variable [Scale] [p : Params]

open Main Mesh
open PhysicalCascade (Valve acr high)
open MemoryGeometry (Root)

namespace Raw

abbrev wideBegin (i : ℕ) := 0.30 + 0.2 * (scalePower (p.S 210) i)⁻¹

end Raw

/-- Read a wall velocity. -/
def atWall [Downbeat] {i} (w : Raw.Wall i) (t : ℝ) : R3 → R3 :=
  if t < Downbeat.stop i then w.1 t else w.2 t

variable [SlotSession]

/-- The extra term for Main after writing; complements
the fog and sky terms already inside `ClimateLine`. -/
class Climate where
  e : ∀ {i}, Session i → RawBell i

namespace Climate

variable [ClimateLine]
open ClimateLine

/-- Total Minus drift. See `Contract.minus` for the core. -/
def readFog [Overture] {i} (s : Session i) (t : ℝ) : R3 → R3 :=
  (Overture.minus i).H t + ((fog s).1 t : R3 → R3)

variable [Climate]

def fire [Downbeat] {i} (s : Session i) (t : ℝ) : R3 → R3 :=
  atWall (env s).1 t + (e s t : R3 → R3)

/-- Total Main drift. See `Contract.match_main`. -/
def read [Downbeat] [Overture] {i} (s : Session i) (t : ℝ) : R3 → R3 :=
  if t < 0.18 then (Overture.main i).H t + ((sky s).1 t : R3 → R3) else fire s t

section
variable [Calendar] [Command]

/-- Payment and timing claims for raw sessions. -/
structure Weather (i : ℕ) : Prop where
  fog_norm (s : Session i) : ‖(fog s).1‖ ≤ ((Root.system i).V)⁻¹
  sky_norm (s : Session i) : ‖(sky s).1‖ ≤ ((Root.system i).V)⁻¹
  mist (s : Session i) : ‖e s‖ ≤ (high 955 i)⁻¹
  hot (s : Session i) : Blank s →
    ‖(fog s).1.order 1000011‖ ≤ 1 ∧ ‖(sky s).1.order 1000011‖ ≤ 1 ∧ e s = 0
  early {s u : Session i} {a j} : Past s u a j →
    ∀ t < Calendar.time i a j,
      (fog s).1 t = (fog u).1 t ∧ (sky s).1 t = (sky u).1 t ∧
      wallAt (env s).1 t = wallAt (env u).1 t ∧
      (env s).2.2 t = (env u).2.2 t ∧ e s t = e u t
  past {s u : Session i} {a j} : Past s u a j → 0.13 ≤ Calendar.time i a j →
    (sky s).2 = (sky u).2 ∧ (env s).2.1 = (env u).2.1

class Forecast : Prop where
  visibility {i} (s : Session i) : (fog s).2 = (Root.system i).τ
  good : Ev i, Weather i

end

variable [Width] [Overture] [Downbeat] [Valve] [Intake] [PoseLine]

open PoseLine (bundle)
open FrameRegistration.Raw

/-- Drift ledger on chamber apertures, after assembly in intrinsic
coordinates. Valid before bookings (including away from trajectories). -/
structure Contract (i : ℕ) : Prop where
  mist_core (s : Session i) (t) {y} : ‖y‖ < AmbientField.P i / 2 → e s t y = Valve.main s t y
  sky (s : Session i) :
    (sky s).2 = (((m (bundle s))⁻¹) ^ 2, ((m (bundle s))⁻¹) ^ 2)
  viscosity (s : Session i) :
    (env s).2.1 = ((m (bundle s))⁻¹) ^ 2
  speed (s : Session i) {t} : t ∈ main i →
    1 + (env s).2.2 t = a (bundle s) t
  minus (s : Session i) {t} : t ∈ Ico 0.02 0.055 → ∀ y, ‖y‖ ≤ 2 * acr 1048 i →
    readFog s t y = atLarge i (regular (bundle s) t) y + Valve.minus s t y
  match_main (s : Session i) {t} : t ∈ main i → ∀ y,
    (‖y‖ ≤ 2 * rm i ∨ (Raw.wideBegin i ≤ t ∧ ‖y‖ ≤ 2 * rc i)) →
    let b := bundle s
    read s t y = a b t • (atSmall i ((feed b).1.1 t) y + mainSingular i (feed b) t y) +
      atWall (Intake.wall s) t y + Valve.main s t y

class Licensed : Prop where
  covers : Ev i, Contract i

end Climate

end AmbientField
end StableCascade

end

end OAI.MathematicalPhysics.NavierStokes
