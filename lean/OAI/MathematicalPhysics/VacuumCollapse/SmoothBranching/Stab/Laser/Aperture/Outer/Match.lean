module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.GlobalKRawE
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Aperture.Outer.Whole

/-!
# Overlap agreement on the exterior side
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Aperture.Outer

set_option autoImplicit false

open Filter
open scoped Topology ContDiff

noncomputable section

open Set Ultra EAlg
open scoped FastInstances Weyl.Fast

open GlobalK Port.Control Ray Exterior

class Match [Base] [Layout] [Plan] [Keys] [Album.Base] [Requested] [Kit] [Outer] [RawE] :
    Prop where
  realize {e : Cal.Env} (he : Requested.valid e) (p : Hy (Cue e))
      (hp : Ev (‖p‖ < 6)) (i : Fin (Base.count e)) :
    Ev (EqOn (path e p).u.uncurry
      ((key e).realize pulse.a (RawE.view p i))
      (patch e i ∩ (Layout.fleet e).clear))
  variation {e : Cal.Env} (he : Requested.valid e) (r : Request e)
      (hr : Due r) (i : Fin (Base.count e)) (j : Bool) :
    Ev (EqOn (response r (probe j)).u.uncurry
      ((key e).variation pulse.a (RawE.view r.point i) (RawE.dview r i j))
      (patch e i ∩ (Layout.fleet e).clear))

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Aperture.Outer
