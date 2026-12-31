module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Port.Control.Base
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Requested
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal.SiteBeams
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.Cable

/-!
# Pool geometry, before clearance

At our selected base, an open pool of tuples of controller nodes. We
already ensure clearance against own echoes. Openness allows subsequent
perturbations for clearance against other nodes, marks and protected
curves.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Port.Control

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

@[expose] public section

open Laser Cal

structure PortTuple (e : Env) (s : Show e.θ) {n : ℕ} (z : Fin n → Node) : Prop where
  time (i : Fin n) : (z i).time ∈ Set.Ioo 0 s.P
  distinct : Function.Injective (fun i => (z i).time)
  patch (i : Fin n) : (z i).event ∈ e.safety.patch
  notMem_locus (i : Fin n) : (z i).event ∉ s.setup.locus
  tube (i : Fin n) : rad (sp (z i).event) < e.farm.rho
  good (i : Fin n) : (z i).Good s.site.i
  beam (i : Fin n) : Beam e.farm s.site.shell (z i).event (z i).p
  clearI (i : Fin n) : ClearI s.site.shell (z i).event (z i).p
  clearX (i : Fin n) : ClearX (cap false) s.site.shell (z i).event (z i).p

structure PoolGood [Base] (e : Env) : Prop where
  nonempty : (Base.pool e).Nonempty
  isOpen : IsOpen (Base.pool e)
  tuple {z : Fin (Base.count e) → Node} : z ∈ Base.pool e → PortTuple e (Base.show0 e) z
  radius : 1 ≤ Base.radius e
  gain (i : Fin (Base.count e)) : Base.gain e i ≤ 0

class PoolAPI [Requested] [Base] : Prop where
  good {e : Env} : Requested.valid e → PoolGood e

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Port.Control
