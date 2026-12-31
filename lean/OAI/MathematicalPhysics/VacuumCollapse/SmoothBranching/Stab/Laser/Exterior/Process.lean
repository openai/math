module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Exterior.Parade
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.GlobalKRawE

/-!
# Realization on the overlap

On exterior-interior overlaps the exterior WKB ansatz is given exactly
by the edge view. This identification is needed both for the nonlinear
profiles themselves and the linear responses.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Exterior.Process

set_option autoImplicit false

@[expose] public section
noncomputable section

open Filter Topology Ultra
open scoped ContDiff
open scoped FastInstances FastInstances.Normed

open GlobalK Port.Control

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

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Exterior.Process
