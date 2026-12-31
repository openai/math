module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Control.Pool
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sheet.GentleFixed
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Control

/-!
# Node pair clearance in the pool
-/

set_option autoImplicit false

@[expose] public section

open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Port

open Laser Cal

structure PoolPairs [Base] (e : Env) : Prop where
  /-- Any two occurrences in chronological position (fake geometry). -/
  pair {z : Base.Port e → Node} (hz : z ∈ Base.pool e)
    (i j : Base.Port e) (k l : ℤ) :
    let s := Base.show0 e
    let a := (z i).event + tx (k * s.P) 0
    let b := (z j).event + tx (l * s.P) 0
    a 0 < b 0 → s.site.shell.sheet.Pair s.site.shell.fi Geometry.Sector.R 1 a b

class PoolPairsAPI [Requested] [Base] : Prop where
  pairs {e : Env} : Requested.valid e → PoolPairs e

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Control
