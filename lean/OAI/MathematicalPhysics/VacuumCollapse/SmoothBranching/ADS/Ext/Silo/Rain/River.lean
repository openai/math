module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloWire

/-!
# Lane limits

See ADS. Before gluing, we have
one smooth limit metric per lane: the main result of running that
iteration to eternity. Here we name these metrics in lane coordinates.
The main one comes first; in particular we already have it when we go
to fill the private disks.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Rain

set_option autoImplicit false

@[expose] public section

noncomputable section

open Ultra Stage

/-- Limit metric of the main iteration (in compact Cartesian coordinates).
Relevant through the core shell up to a satellite boundary and main quiet
collar. -/
class River [Request] [Design] [Block] where
  g : Hy (Cloth ℝ)

/-- Limit metrics of the private iterations, in the corresponding frames. -/
class Lakes [Request] [Design] [Block] where
  g (i : DiskID) : Hy (Cloth ℝ)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Rain
