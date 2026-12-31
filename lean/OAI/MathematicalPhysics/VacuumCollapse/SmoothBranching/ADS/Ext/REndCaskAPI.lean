module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Cask
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.HarborClock
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Align.Backdrop

/-!
# Access to the chamber metric

After diagonalisation and setting up the EF exterior ('portrait'),
its physical metric, in core units, is exactly related by change of
coordinates to the metric on the chamber near trapping. In particular
the metric analysed in chamber coordinates in the trapping argument
`Reflect.Past.Sky` is the one used in launching the past geometry.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext

set_option autoImplicit false

public section

open Ultra Align

class PortraitCaskAPI [Request] [Design] [Scene] [Portraits] [Cask] : Prop where
  overlap : Ev (∃ (f : HarborClock) (offset : ℝ), f.Good ∧ ∀ (p : V 4),
    2.75 ≤ rad (sp p) → rad (sp p) ≤ 3.25 →
    corePhysical portrait.g p = Coord.pullback (f.cap ∘ Ax.shiftT offset) Cask.g p)

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext
