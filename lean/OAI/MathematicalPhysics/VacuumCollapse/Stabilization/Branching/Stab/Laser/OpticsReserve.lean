module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Ray.Layout
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser

open scoped Names

open_stabilization_methods

/-!
# Collision footprint and reserve for optical readings
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser

namespace Ray.Fleet
open SmoothBranching.Stab.Laser.Ray SmoothBranching.Stab.Laser.Ray.Fleet

/-- Neighborhoods of interactions, including echoes. -/
def collision {n : ℕ} (f : Fleet n) : Set (V 4) :=
  {x | ∃ i k, x - f.step k ∈ f.diamond i f.maxT}

end Ray.Fleet

namespace Optics

open Port.Control

/-- A region to additionally protect from new holes; used for readings
along passive paths after the laser step. -/
structure Reserve [Base] [Ray.Layout] (e : Cal.Env) (W : Set (V 4)) : Prop where
  closed : IsClosed W
  periodic : Function.Periodic (· ∈ W) (tx (Base.show0 e).P 0)
  clears : Disjoint W (closure (Ray.Layout.fleet e).collision)
  clean : Disjoint W (Base.show0 e).site.shell.dirty

end Optics

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser
