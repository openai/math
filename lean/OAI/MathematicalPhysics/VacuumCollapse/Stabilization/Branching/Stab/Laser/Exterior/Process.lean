module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.Parade
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.GlobalKRawE
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.Process

/-!
# Realization on the overlap

On exterior-interior overlaps the exterior WKB ansatz is given exactly
by the edge view. This identification is needed both for the nonlinear
profiles themselves and the linear responses.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Exterior

open Filter Topology SmoothBranching.Ultra
open scoped ContDiff
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

open Branching.Stab.Laser.GlobalK SmoothBranching.Stab.Laser.GlobalK Branching.Stab.Port.Control SmoothBranching.Stab.Port.Control

variable [Base] [Ray.Layout] [Plan] [Keys] [Album.Base]
variable [Kit] [RawE] [Process]

class Mesh [Requested] : Prop where
  match_path {e} (he : Requested.valid e) (p : Hy (Cue e)) (hp : Ev (p ∈ disk e))
    (i : Fin (Base.count e)) :
    Ev (Set.EqOn ((key e).realize pulse.a (RawE.view p i))
      ((path e p).rep.eval pulse.K) ((key e).overlap i (8 * (key e).fleet.L)))
  match_response {e} (he : Requested.valid e) {r : Request e} (hr : Asked r)
    (i : Fin (Base.count e)) (j : Bool) :
    Ev (Set.EqOn ((key e).variation pulse.a (RawE.view r.point i) (RawE.dview r i j))
      (dEval pulse.K (path e r.point).rep (response r j).rep)
      ((key e).overlap i (8 * (key e).fleet.L)))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.Process
