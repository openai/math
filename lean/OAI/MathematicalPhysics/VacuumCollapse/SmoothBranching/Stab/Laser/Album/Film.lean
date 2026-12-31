module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.LaserBand
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Run.Playable
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Port.Control.Base

/-!
# Leading columns at the base station: expanding side

These are paired with the shrinking-side columns from Music.
See in particular Hl2 and Hn1.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Album

set_option autoImplicit false

@[expose] public section
noncomputable section

open Ultra
open scoped FastInstances Weyl.Fast

variable {θ : Turf}

def rollGauge : Gauge (Ha.Slots ℝ) :=
  Gauge.pi fun _ => Gauge.pi fun _ => Gauge.ofNorm

structure Scene (s : Run θ) (a : Album θ) : Prop where
  valid : s.east.Valid s.P a.xi
  periodic : Function.Periodic a.v s.P
  east : s.Eastward a.band.u a.v a.xi

structure Reel (s : Run θ) (z : ℂ) (a : Cx (Album θ)) : Prop where
  valid : s.east.ValidTwist s.P z⁻¹ (Cx.map xi a)
  shift (w : ℂ) (t : ℝ) : (a w).v (t + s.P) = (a (w*z⁻¹)).v t
  east (w : ℂ) : s.Eastward (a w).band.u (a w).v (a w).xi

structure Steady (a : Hy (Album θ)) : Prop where
  v : a.v ≲g[Ground.Iso (θ.xt / 20) Set.univ] 1
  xi : a.xi ≲g[rollGauge] 1

open Base
open Port.Control.Base (show0)

variable [Keys] [Base] [Port.Control.Base]

structure Pictures (e : Cal.Env) : Prop where
  scene (p : Cue e) : Scene (show0 e).toRun (beam e p)
  reel (z : ℂ) (hz : ‖z‖ = 1) (i : OKey e) :
    Reel (show0 e).toRun z (echo e z i)
  real (p : Hy (Cue e)) (hp : ‖p‖ ≲ 1) :
    Steady (beam e p)
  nil (z : Hy ℂ) (hz : Ev (‖z‖ = 1)) (i : OKey e) (w : Hy ℂ) (hw : ‖w‖ ≲ 1) :
    Steady (echo e z i w)

class Film [Requested] : Prop where
  pictures {e : Cal.Env} (he : Requested.valid e) : Pictures e

export Film (pictures)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Album
