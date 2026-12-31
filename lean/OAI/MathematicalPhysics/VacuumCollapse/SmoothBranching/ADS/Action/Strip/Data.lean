module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Years.PastFleet
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.PastLaunchScales
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIGeometry

/-!
# Incoming history

Core data for the strip construction (ADS, putting the incoming pulse into
the gauge). The short strip centered at launch has time coordinates
`time (-9)` to `time 6`. `seed` is the pump before this interval, the actual
gauged solution from `time (-1)`, and in between a gauged off-shell history.
`calm` is a smoother comparison history. Both are **total** phases, not
differences.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Strip

set_option autoImplicit false

@[expose] public section

noncomputable section

open Ultra Years

def time [Request] [Design] [Moment] (a : ℝ) : ℝ :=
  r0 + a * r2

theorem time_mono [Request] [Design] [Moment] : StrictMono time :=
  fun _ _ h => by simpa [time] using mul_lt_mul_of_pos_right h r2_pos

class Seed [Dial] [Fleet] where
  seed [Voyage] [UIdx] : Control → ESU → Phase
  calm [Voyage] [UIdx] : Control → ESU → Phase
  /-- Smooth offset of the sheet, as a function of time and unit direction. -/
  slide [Voyage] [UIdx] : Control → ℝ → V 3 → ℝ
  /-- Point-map from the action cylinder to launch coordinates. -/
  seam [Voyage] [UIdx] : Control → ESU → V 4

export Seed (seed calm slide seam)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Strip
