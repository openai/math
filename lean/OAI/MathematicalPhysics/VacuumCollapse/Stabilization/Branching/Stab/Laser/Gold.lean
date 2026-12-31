module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Fix
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Optics.Booth
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.PoleWeather
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser

/-!
# The repaired shrinking station

Detuning adjustment; rank and spectral conclusions for the corrected family.
See in particular Hm4 and Ho1.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser

open SmoothBranching.Ultra
open Port.Control.Base (show0)
open Optics.Booth (cmd)
open scoped SmoothBranching.FastInstances SmoothBranching.Weyl.Fast

namespace CutD

variable [Keys] [Port.Control.Base] [Optics.Booth] [Piano] [CutD]

/-- Pre-correction approximate station on the detuning zero locus. -/
def pre (e : Cal.Env) : Arc e (Band e.θ) :=
  (Piano.arc e).pre (tilt e)

structure Good (e : Cal.Env) : Prop where
  map : (tilt e).Good 5 5.3
  other : Ev (∀ p ∈ Metric.ball 0 5, ((tilt e).fn p).2.2 = p.2.2 ∧
    ∀ v, ((tilt e).vel p v).2.2 = v.2.2)
  tune (p : Hy (Cue e)) (hp : Ev (‖p‖ < 5)) :
    Ev ((((pre e).fn p).take (show0 e).toTake).tune (cmd e).rack = 0)

class API [Requested] : Prop where
  good {e : Cal.Env} (he : Requested.valid e) : Good e

export API (good)

end CutD

/-- No detuning; complete control; at full power, exclusion of
unstable poles except in the target disk (only when parking a group). -/
structure Prize {θ : Turf} [Cusp.Engine] [Tracks]
    (τ : Take θ) (r : Gear.Rack) {d : ℕ} (power : Pole.Pot d) : Prop where
  on : τ.On
  iso : (Ground.Iso (θ.S - 100) Set.univ).mem τ.u
  tape : Page.Built θ τ.tape
  tune : τ.tune r = 0
  circle : τ.Circle
  detune (a : r.nodes → ℝ) : ∃ p g, Page.Built θ p ∧ τ.Loop p g ∧ τ.dtune r g.u = a
  shade (h : power.1 = 1) : τ.Shade d

namespace FixM

variable [Keys] [Cusp.Engine] [Tracks] [FixM] [Port.Control.Base] [Optics.Booth]

def now (e : Cal.Env) : Hy (Cue e → Take e.θ) :=
  fun p => ((arc e).fn p).take (show0 e).toTake

structure Gold (e : Cal.Env) : Prop where
  prize (p : Hy (Cue e)) (hp : Ev (‖p‖ < 4.5)) : Ev (Prize (now e p) (cmd e).rack p.1)
  slot (p : Hy (Cue e)) (hp : Ev (‖p‖ < 4.5)) (t : Hy ℝ) :
    ‖(now e p).frame t - (show0 e).frame t‖ ≲ pulse.σ
  vel (p : Hy (Cue e)) (hp : Ev (‖p‖ < 4.5)) :
    Ev (∀ v, Page.Built e.θ ((arc e).vel p v).tape ∧
      (now e p).dtune (cmd e).rack ((arc e).vel p v).u = 0)
  nil (p : Hy (Cue e)) (hp : Ev (‖p‖ < 4.5))
      (z : Hy ℂ) (hz : Ev (‖z‖ = 1)) (i : OKey e) :
    Ev (∀ w, Page.Built e.θ ((arc e).nil p z i w).tape)

class Crown [Requested] : Prop where
  gold {e : Cal.Env} (he : Requested.valid e) : Gold e

export Crown (gold)

end FixM

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser
