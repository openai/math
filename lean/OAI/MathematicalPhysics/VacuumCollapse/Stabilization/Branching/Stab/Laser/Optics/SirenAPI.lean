module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Globe
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Siren
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.MR.Field
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Frame.PickAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.TipAPI
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Optics

/-!
# Optical observations on the approximate arc

Before locking detuning. We can read at bridges via strong local convergence
(Ho, Xo). We'll also have a slow substitute near the red, allowing us to
read and control tip slots independently of bridge observations.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser

open SmoothBranching.Ultra
open Booth (cmd)
open Port.Control.Base (show0)
open scoped Topology SmoothBranching.FastInstances

variable [Port.Control.Base] [Booth] [Keys] [Piano]

/-- Piano take. -/
def now (e : Cal.Env) : Hy (Cue e → Take e.θ) :=
  fun p => ((Piano.arc e).fn p).take (show0 e).toTake

def hum [Keys.Index] (e : Cal.Env) : Hy (Cue e → V (Keys.d e)) :=
  fun p i => (now e p).tune (cmd e).rack (Keys.dkey e i)

def dhum [Keys.Index] (e : Cal.Env) : Hy (Cue e → Cue e → V (Keys.d e)) :=
  fun p v i => (now e p).dtune (cmd e).rack ((Piano.arc e).vel p v).u (Keys.dkey e i)

variable [Album.Base]

/-- Strong readings at the bridges; the velocity there, scaled back up,
shadows the chosen base column. -/
structure Hearing (e : Cal.Env) (p : Hy (Cue e)) : Prop where
  approach : MR.Approach e.θ.L (cmd e).rack.keep uf (fun _ => (now e p).u) (show0 e).u
  licensed : Ev (MR.Licensed (cmd e).rack (now e p).u)
  velocity {v : Hy (Cue e)} {v₀ : Cue e} (hv : Near (𝓝 v₀) v) :
    MR.Approach e.θ.L (cmd e).rack.keep uf
      (fun _ => pulse.σ⁻¹ • ((Piano.arc e).vel p v).u)
      (Album.Base.beam e v₀).band.u

class SirenAPI [Keys.Index] [Requested] : Prop where
  hearing {e : Cal.Env} (he : Requested.valid e)
    (p : Hy (Cue e)) (hp : Ev (‖p‖ < 5.4)) : Hearing e p
  siren {e : Cal.Env} (he : Requested.valid e) :
    Siren (e := e) 5.3 (fun p => p.2.1) (hum e) (dhum e)

/-- Slots stay close; the tip can be picked at halo cost (`Frame.PickAPI`).
The rate parameter itself is unchanged. -/
class PeriscopeAPI [Requested] : Prop where
  slot {e : Cal.Env} (he : Requested.valid e)
    (p : Hy (Cue e)) (hp : Ev (‖p‖ < 5.4)) (t : Hy ℝ) :
    ‖(now e p).frame t - (show0 e).frame t‖ ≲ pulse.σ
  close {e : Cal.Env} (he : Requested.valid e)
    (p : Hy (Cue e)) (hp : Ev (‖p‖ < 5.4)) :
    (show0 e).CloseTip (now e p)
  aim {e : Cal.Env} (he : Requested.valid e)
    (p : Hy (Cue e)) (hp : Ev (‖p‖ < 5.4)) :
    Frame.Aim pulse.poly (show0 e).P (e.θ.xt / 11)
      (show0 e).u (show0 e).rates (show0 e).frame
      (now e p).u (now e p).rates (now e p).frame

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Optics
