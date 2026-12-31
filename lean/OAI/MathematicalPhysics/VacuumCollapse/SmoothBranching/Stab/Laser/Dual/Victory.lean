module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.LaserBand
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Solver
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Optics.Booth
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.LaserGlobalKRequest

/-!
# Spectral test at the approximate stations

Scope of Hm3. We test each piano trial on the detuning locus before final
correction. Use the pinned test only on the prescribed contour in gain
and twist; on the unit circle with controls we don't need the contour.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Dual

set_option autoImplicit false

@[expose] public section

noncomputable section

open Ultra
open Port.Control.Base (show0)
open Album.Base
open Optics.Booth (cmd)

variable [Keys] [Port.Control.Base] [Album.Base] [Piano] [Requested] [Optics.Booth]
variable {e : Cal.Env}

def trial (p : Hy (Cue e)) : Hy (Take e.θ) :=
  ((Piano.arc e).fn p).take (show0 e).toTake

structure Active (p : Hy (Cue e)) (z : Hy ℂ) (pinned : Prop) : Prop where
  valid : Requested.valid e
  disk : Ev (‖p‖ < 5.3)
  tune : Ev ((trial p).tune (cmd e).rack = 0)
  pin : pinned → Ev ((show0 e).Pinning (R e) p.1 z)
  control : ¬pinned → Ev (‖z‖ = 1)

class Victory [Tracks] : Prop where
  duel {e : Cal.Env} {p : Hy (Cue e)} {z : Hy ℂ} {pin : Prop} (h : Active p z pin) :
    Duel (trial p) (venue e + 4) z pin

namespace Active
export Victory (duel)

variable {p : Hy (Cue e)} {z : Hy ℂ} {pinned : Prop}

theorem wider (h : Active p z pinned) : Ev (‖p‖ < 5.4) :=
  h.disk.mono fun a => a.trans (by norm_num)

theorem six (h : Active p z pinned) : Ev (‖p‖ < 6) :=
  h.disk.mono fun a => a.trans (by norm_num)

end Active

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Dual
