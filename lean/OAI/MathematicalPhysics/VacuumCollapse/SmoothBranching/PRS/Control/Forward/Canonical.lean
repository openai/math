module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Forward.RadarGeometry
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Theater.Online

/-!
# Profile theorems

In an online theater, change of representation preserves the required
estimates; also, we can prepare radar coordinates for the canonical
profile.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Forward

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open WJ Ultra EAlg Stab.Laser.Focus
open Filter
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

class Canonical : Prop where
  canon (w : Theater) (h : w.Online) (b : Bool) (P : Hy Pattern) :
    Pattern.Bank w.toLoc b P → Pattern.Canon w.toLoc b (P.toCanon w.site b)
  bounds (w : Theater) (h : w.Online) (b : Bool) (P : Hy Pattern) :
    Pattern.Canon w.toLoc b P → Pattern.Bounds w.toLoc b P

class RadarTheory : Prop where
  exists_radar (w : Theater) (h : w.Online) (b : Bool) (P : Hy Pattern) :
    Pattern.Canon w.toLoc b P → ∃ d : Hy (UnitID → Radar), Radar.All w.toLoc b P d

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Forward
