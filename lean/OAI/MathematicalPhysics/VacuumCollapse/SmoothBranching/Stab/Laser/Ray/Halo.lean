module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Ray.Wedge

/-!
# Lane cutoff near the source

For choosing the wedge: close enough to the red ray, there are no
collisions, and all lanes are between two levels. Thus, for instance,
a small enough cap box about the red ray avoids collisions. And on
the lower band of the sector the jacket is flat.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Ray

set_option autoImplicit false

@[expose] public section

open Port.Control

/-- Clearance near the source. -/
structure Fleet.Halo {n : ℕ} {θ : Turf} (f : Fleet n) (τ : Take θ)
    (ε cost : ℝ) : Prop where
  collision {x} : x ∈ closure f.collision → ε < ‖τ.view.coord x‖
  lanes {x} : x ∈ closure f.lanes → ‖τ.view.coord x‖ ≤ ε →
    |τ.view.v x| ≤ (cost - 9) * τ.view.ρ x

class Layout.Haloes [Requested] [Base] [Layout] : Prop where
  halo {e} : Requested.valid e →
    (Layout.fleet e).Halo (Base.show0 e).toTake (Layout.ε e) (Layout.cost e)

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Ray
