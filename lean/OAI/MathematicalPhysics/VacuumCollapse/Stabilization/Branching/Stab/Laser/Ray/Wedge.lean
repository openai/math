module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Ray.World
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Ray.Tail
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Ray

open scoped Names

open_stabilization_methods

/-!
# Ray cores through wedges

On built wedges we can use a fleet to all orders. For the laser
layout, we have the following clearance in addition: even in the
cap the lanes stay strictly within the longitudinal barrier.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser SmoothBranching.Stab.Laser.Ray

open Branching.Wedge SmoothBranching.Wedge Set Port.Control
open scoped ContDiff Matrix.Norms.Elementwise

/-- License on wedges. -/
structure Fleet.License {n : ℕ} (f : Fleet n) {θ : Turf}
    (s : Show θ) (ε : ℝ) : Prop where
  core {M : Mold} {u w : ℝ}
    (b : M.Built s.ref)
    (smooth : ∀ x ∈ M.D s.view 2 2, ContDiffAt ℝ ∞ f.g x)
    (hu : |u| < 2) (hw : |w| < 2) :
      f.Core (M.D s.view u w)
  clearance {M : Mold} {u w : ℝ}
    (b : M.Built s.ref)
    (small : M.rad < ε)
    (hu : |u| ≤ 2) (hw : |w| ≤ 2) :
      closure f.lanes ∩ M.cap u ⊆ M.D s.view u w ∪ source s.site.shell

class Layout.Wedges [Requested] [Base] [Layout] : Prop where
  license {e} : Requested.valid e →
    (Layout.fleet e).License (Base.show0 e) (Layout.ε e)
  tail {e} : Requested.valid e →
    (Layout.fleet e).Tail (Base.show0 e).toTake (Layout.cost e)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Ray
