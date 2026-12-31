module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.GlobalK.Key.PortControlPlayback
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Ray.Layout
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabPlayWedgeReference
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabSeamDefs
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Param
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.PoleWeather
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Control

/-!
# Macro controller after ray clearance

The controller can run at our station and any subsequent choice of a
suitable mold for the wedge and laser settings. It gives the local
and global through-node solves; the latter on an entire contour of
gain / twist.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Port
  SmoothBranching.Stab.Port.Control

open Branching.Stab.Laser SmoothBranching.Stab.Laser Laser.GlobalK Branching.Stab.Laser.Ray SmoothBranching.Stab.Laser.Ray SmoothBranching.Ultra

variable [Base] [Layout]

def socket (e : Cal.Env) (M : Wedge.Mold) (scale : Scale) (u : ℝ) : Key :=
  Key.station (Base.show0 e) (Layout.fleet e) (M.D (Base.show0 e).view u u) scale

structure Settings (e : Cal.Env) (M : Wedge.Mold) (scale : Scale)
    (δ r : Hy ℝ) (dev : Fin (Base.count e) → Hy Device) : Prop where
  built : M.Built (Base.show0 e).ref
  core : (socket e M scale 1).Core
  larger : (socket e M scale 1.5).Core
  time : Narrow scale.sub δ
  angle : Narrow scale.sub r
  design (i : Fin (Base.count e)) : Device.Design scale.sub (dev i) (Base.gain e i) r

class DeskAPI [Requested] [Tracks] [Pole.Lamp] : Prop where
  pocket {e : Cal.Env} (he : Requested.valid e)
    {M : Wedge.Mold} {scale : Scale} {δ r : Hy ℝ} {dev : Fin (Base.count e) → Hy Device}
    (set : Settings e M scale δ r dev) (i : Fin (Base.count e)) :
    (socket e M scale 1).Pocket i δ r (dev i)
  playback {e : Cal.Env} (he : Requested.valid e)
    {M : Wedge.Mold} {δ r : Hy ℝ} {dev : Fin (Base.count e) → Hy Device}
    (set : Settings e M pulse δ r dev) {R : ℝ} (hR : Base.radius e ≤ R)
    {border : Bool} {pot : Hy (Pole.Pot e.n)} {z : Hy ℂ}
    (pin : Ev ((Base.show0 e).Pinning R pot z border)) :
    (socket e M pulse 1).Playback (Base.show0 e) δ r dev (Pole.Lamp.source e)
      border z (fun i => Base.level e i pot)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Control
