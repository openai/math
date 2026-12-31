module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Control.Base
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Requested
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cal.Beams
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Cable
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Control

/-!
# Pool geometry, before clearance

At our selected base, an open pool of tuples of controller nodes. We
already ensure clearance against own echoes. Openness allows subsequent
perturbations for clearance against other nodes, marks and protected
curves.
-/

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

@[expose] public section

open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Port

open Laser Cal

structure PortTuple (e : Env) (s : Show e.θ) {I : Type} (z : I → Node) : Prop where
  time (i : I) : (z i).time ∈ Set.Ioo 0 s.P
  distinct : Function.Injective (fun i => (z i).time)
  patch (i : I) : (z i).event ∈ e.safety.patch
  notMem_locus (i : I) : (z i).event ∉ s.setup.locus
  tube (i : I) : rad (sp (z i).event) < e.farm.rho
  good (i : I) : (z i).Good s.site.i
  beam (i : I) : Beam e.farm s.site.shell (z i).event (z i).p
  clearI (i : I) : ClearI s.site.shell (z i).event (z i).p
  clearX (i : I) : ClearX (cap false) s.site.shell (z i).event (z i).p

structure PoolGood [Base] (e : Env) : Prop where
  nonempty : (Base.pool e).Nonempty
  isOpen : IsOpen (Base.pool e)
  tuple {z : Base.Port e → Node} : z ∈ Base.pool e → PortTuple e (Base.show0 e) z
  radius : 1 ≤ Base.radius e
  gain (i : Fin (Base.count e)) : Base.gain e i ≤ 0
  level_bound (i : Fin (Base.count e)) : ‖Base.level e i‖ ≤ 1/6
  readScale_ne (i : Pole.Passive e.n) : Base.readScale e i ≠ 0
  sendScale_ne (i : Pole.Passive e.n) : Base.sendScale e i ≠ 0

class PoolAPI [Requested] [Base] : Prop where
  good {e : Env} : Requested.valid e → PoolGood e

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Control
