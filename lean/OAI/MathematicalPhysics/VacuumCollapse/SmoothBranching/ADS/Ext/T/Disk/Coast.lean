module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.ScallopsTide
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Hall.RSiloHall

/-!
# Where disk actuators live

Geometry input for propagation by C-disk staves. The wing pads
stay inside the disk, and even a definite distance inside, determined
by a small fraction of the width of the last short-chord zone.

Also records what happens near that edge, even on its peculiar scale.
The far-disk canvas taper crosses the last short-chord zone strictly
inside its depth threshold. Though chords go in several directions,
and there can be two spots where they approach the edge, we can
arrange for primitive propagation to go *away* from the edge near
either spot. This is `Coast.water`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Disk

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc

variable [Request] [Design] [Forecast] [Zoom]

/-- Properties of where a disk wing lives. -/
structure Coast (h : Hall K) (s : Slip) (w : Wing K) : Prop where
  hit (z a) : w.hit z a = w.chart.pos a
  pad {x} : 0 < w.chart.pad x → 0.2 * s.dial.Hdiam ≤ h.level x
  level {x} : D.Geo.Lamp w x → 0.2 * s.dial.Hdiam ≤ h.level x
  danger {a} : 0 < w.shine a.1 → 0 < w.canvas a → w.canvas a ≠ 1 →
    h.level (w.chart.pos a) ≤ 0.5 * s.dial.Hdiam
  water {x y} : D.Geo.Swoop w y x → h.level y ≤ 0.01 * h.ann.quiet →
    h.level x ≤ h.level y ∧
    ∃ Y Z, D.Geo.Sight h.ann x Y ∧ D.Geo.Sight h.ann y Z ∧
      |Y - Z| ≤ 10 * (h.level y - h.level x)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Disk
