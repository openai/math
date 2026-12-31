module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.GlobalK.Key.PortControlPlayback
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Ray.Layout.Layout
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabPlayWedgeReference
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabSeamDefs

/-!
# Macro controller after ray clearance

The controller can run at our station and any subsequent choice of a
suitable mold for the wedge and laser settings. It gives the local
and global through-node solves; the latter on an entire contour of
gain / twist.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Port.Control

set_option autoImplicit false

@[expose] public section

noncomputable section

open Laser Laser.GlobalK Laser.Ray Ultra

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

class DeskAPI [Requested] [Tracks] : Prop where
  pocket {e : Cal.Env} (he : Requested.valid e)
    {M : Wedge.Mold} {scale : Scale} {δ r : Hy ℝ} {dev : Fin (Base.count e) → Hy Device}
    (set : Settings e M scale δ r dev) (i : Fin (Base.count e)) :
    (socket e M scale 1).Pocket i δ r (dev i)
  playback {e : Cal.Env} (he : Requested.valid e)
    {M : Wedge.Mold} {scale : Scale} {δ r : Hy ℝ} {dev : Fin (Base.count e) → Hy Device}
    (set : Settings e M scale δ r dev) {R : ℝ} (hR : Base.radius e ≤ R)
    {z : Hy ℂ} {h : Hy ℝ}
    (pin : Ev (h ∈ Set.Icc (0 : ℝ) 1 ∧
      ‖z‖ ∈ Set.Icc (Real.exp (-2 * (Base.show0 e).γ * (Base.show0 e).P)) R ∧
      (h = 1 ∨ ‖z‖ = R))) :
    (socket e M scale 1).Playback (Base.show0 e) δ r dev z h

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Port.Control
