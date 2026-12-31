module

public import OAI.Analysis.AsymptoticField.Point
public import OAI.Analysis.AsymptoticField.Representatives
public import OAI.Analysis.AsymptoticField.Integer

/-!
# Timing the acceleration: fixed times and speed grid

Paper II A4.2. Time here is slot time, increasing from the long loop to the neck.
The disk-motion program occupies `entry` through `join`, running through the long-loop
motion in reverse; the neck-motion program `join` through `calm`. We allow a little
extra initial time (from `start`). See `Scheduling` for timing within these programs.

For economy in the charging construction, we can work with a regular
log-speed grid (see `exists_grid` in `Arithmetic`); the grid specifies
bands where we get non-folding of the geodesics (`Safe`).
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.ChargingGeometry

open Analysis.AsymptoticField

variable [Scale]

abbrev entry : 𝓡 := 2 / 5
abbrev join : 𝓡 := 1 / 2
abbrev calm : 𝓡 := 3 / 5

lemma entry_lt_join : entry < join := by norm_num [entry, join]
lemma join_lt_calm : join < calm := by norm_num [join, calm]
lemma calm_lt_one : calm < 1 := by norm_num [calm]

/-- Floor for the time durations: tiny, but unit norm. -/
def budget : 𝓡 := cexp (-crpow clogN 0.99)
def start : 𝓡 := entry - budget

/-- Duration on disk side (including extra time from `start`), extended affinely. -/
def diskH (t : 𝓡) : 𝓡 := t - entry + 2 * budget

/-- Duration on neck side, extended affinely. -/
def neckH (t : 𝓡) : 𝓡 := calm - t + 2 * budget

/-- Local duration gauge. On each side it shrinks (to sub-power size)
towards the end away from the join. -/
def h (t : 𝓡) : 𝓡 := max budget (min (diskH t) (neckH t))

/-- Width scale of jumps in log-duration. -/
def jump : 𝓡 := crpow clogN 0.0625

/-- A regular log-speed grid; pitch is of order `jump ^ 2`. -/
structure Grid where
  origin : 𝓡
  pitch : 𝓡
  /-- Max allowed speed (in norm). -/
  top : ℝ
  pitch_pos : 0 < pitch
  pitch_upper : pitch ≼ₐ crpow clogN 0.125
  pitch_lower : crpow clogN 0.125 ≼ₐ pitch

namespace Grid

variable (G : Grid)

def Center (z : 𝓡) : Prop :=
  ∃ k ∈ cInt, z = G.origin + k * G.pitch

/-- A fast quiet speed with log within o(jump) of the grid. -/
structure Safe (V : 𝓡) : Prop where
  pos : 0 < V
  norm_lower : 1 < ‖V‖
  norm_upper : ‖V‖ ≤ G.top
  near : ∃ z, G.Center z ∧ clog V - z ≺ₐ jump

end Grid

/-- Choice of the speed grid. -/
class Selected where
  grid : Grid

export Selected (grid)

end HarmonicTransfer.ChargingGeometry

end

end OAI.MathematicalPhysics.NavierStokes
