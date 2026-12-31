module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.LaserBand
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Solver
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Optics.Booth
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.GlobalK.Request
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Dual

/-!
# Spectral test at the approximate stations

Scope of Hm3. We test each piano trial on the detuning locus before final
correction. Use the pinned test only on the prescribed contour in gain
and twist; on the unit circle with controls we don't need the contour.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser

open SmoothBranching.Ultra
open Port.Control.Base (show0)
open Album.Base
open Optics.Booth (cmd)

variable [Keys] [Port.Control.Base] [Album.Base] [Piano] [Requested] [Optics.Booth]
variable {e : Cal.Env}

def trial (p : Hy (Cue e)) : Hy (Take e.θ) :=
  ((Piano.arc e).fn p).take (show0 e).toTake

structure Exposure (p : Hy (Cue e)) (z : Hy ℂ) (pinned test : Prop) : Prop where
  valid : Requested.valid e
  disk : Ev (‖p‖ < 5.3)
  tune : Ev ((trial p).tune (cmd e).rack = 0)
  pin : pinned → test
  control : ¬pinned → Ev (‖z‖ = 1)

/-- Active region, including the pole window. -/
abbrev Active (p : Hy (Cue e)) (z : Hy ℂ) (pinned : Prop) :=
  Exposure p z pinned (∃ b : Bool, Ev ((show0 e).Pinning (R e) p.1 z b))

/-- With specified border when pinned. -/
abbrev Ticket (p : Hy (Cue e)) (z : Hy ℂ) (pinned : Prop) (border : Bool) :=
  Exposure p z pinned (Ev ((show0 e).Pinning (R e) p.1 z border))

theorem Ticket.active {p : Hy (Cue e)} {z : Hy ℂ} {pinned : Prop} {b : Bool}
    (h : Ticket p z pinned b) : Active p z pinned :=
  ⟨h.valid, h.disk, h.tune, fun hp => ⟨b, h.pin hp⟩, h.control⟩

/-- Ordinary and unbordered pinned tests. -/
class Victory [Tracks] : Prop where
  duel {e : Cal.Env} {p : Hy (Cue e)} {z : Hy ℂ} {pin : Prop} (h : Ticket p z pin false) :
    Duel (trial p) (venue e + 4) z pin

namespace Active

variable {p : Hy (Cue e)} {z : Hy ℂ} {pinned : Prop}

theorem wider (h : Active p z pinned) : Ev (‖p‖ < 5.4) :=
  h.disk.mono fun a => a.trans (by norm_num)

theorem six (h : Active p z pinned) : Ev (‖p‖ < 6) :=
  h.disk.mono fun a => a.trans (by norm_num)

end Active

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Dual
