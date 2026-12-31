module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Gold
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Globe
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Door

/-!
# Closing on the expanding side

Lock allocator outputs by path adjustment. Besides this exact locking
we have a rank conclusion, both for real tangent variations and in the
limit for normalized single-column variations all around the circle.
See in particular Hn.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser

open SmoothBranching.Ultra
open Port.Control.Base (show0)
open scoped SmoothBranching.FastInstances SmoothBranching.Weyl.Fast

variable [Keys] [Port.Control.Base] [Optics.Booth] [Keys.Index]

def ring (e : Cal.Env) (a : Album e.θ) : Ha.Slots ℝ :=
  ((show0 e).east.expand a.xi).output a.v

def bell (e : Cal.Env) (a : Album e.θ) : V (Keys.o e) :=
  fun i => ring e a (Keys.okey e i).val.1 (Keys.okey e i).val.2

variable [Album.Base] [CutD] [FixM] [Next.East] [Door]

structure Grace (e : Cal.Env) : Prop where
  map : (tilt e).Good 3 4
  input : (Door.input e).Good 3 5.3
  other : Ev (∀ p ∈ Metric.ball 0 3, ((Door.input e).fn p).2.2.2 = p.2.2.2 ∧
    ∀ v, ((Door.input e).vel p v).2.2.2 = v.2.2.2)
  origin : Ev ((arc e).fn 0 = Album.Base.zero e)
  mute (p : Hy (Cue e)) (hp : Ev (‖p‖ < 3)) :
    Ev (ring e ((arc e).fn p) = 0)
  silent (p : Hy (Cue e)) (hp : Ev (‖p‖ < 3)) :
    Ev (∀ v, bell e ((arc e).vel p v) = 0)
  surj (p : Hy (Cue e)) (hp : Ev (‖p‖ < 3)) :
    Ev (Function.Surjective (fun v => bell e ((frame e).vel ((tilt e).fn p) v)))
  nil (p : Hy (Cue e)) (hp : Ev (‖p‖ < 3)) (z : Hy ℂ) (hz : Ev (‖z‖ = 1))
      (i j : OKey e) (w : ℂ) :
    bell e ((arc e).nil p z i w) j - pulse.σ * (if j = i then w.re else 0) ≺ pulse.σ

class API [Requested] : Prop where
  grace {e : Cal.Env} (he : Requested.valid e) : Grace e

export API (grace)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Door
