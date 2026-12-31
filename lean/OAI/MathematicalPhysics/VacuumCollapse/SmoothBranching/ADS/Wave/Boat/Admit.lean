module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.MachineHubFloor
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Door

/-!
# Admissibility for the station operator

Includes the conditions for invoking the screen solver. They are requested
over a range of strip options: we need to move among gauges for which we have
consistent phase-space dose readings. The primary extension option can
change upon refinement.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Boat

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Screen Echo

variable [Request] [Design] [Block] [Loom] [OptNorm] [SecNorm] [Tidy]

structure Admit (v : Boat) (d : Helm) (plate : Tray) (ext : Bool) (p : ℝ) : Prop
    extends v.Port plate ext p where
  bare : d.pilot = none → d = .natural
  enabled {q : Pilot} (hq : d.pilot = some q)
      {k : ℝ} (lower : c 114 ≤ k) (upper : k ≤ s 488)
      {mode : Bool} (extend : ext ≤ mode)
      {strip : Strip} (valid : (v.grid.plan plate mode p strip).Valid k) :
    Enabled q k (v.grid.plan plate mode p strip) v.actual v.target d.marks d.effective

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Boat
