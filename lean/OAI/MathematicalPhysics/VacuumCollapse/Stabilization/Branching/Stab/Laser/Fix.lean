module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Music
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Round
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser

/-!
# The canonical approximate arc; delivery of an exact shrinking arc

Full-chamber solutions after correction; we now have exact periodic waves,
exact derivatives and exact twisted waves. Here we give the interface headed
into the expanding-chamber stage. It keeps estimates on the field and on the
discrepancy in the field (also in the variations); it doesn't include
spectral and mark output.

See in particular Hm4.
-/

set_option genSizeOf false
set_option genInjectivity false
set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser

open Set SmoothBranching.Ultra
open scoped SmoothBranching.FastInstances SmoothBranching.Weyl.Fast

/-- Canonicalization in the shrinking chamber. -/
structure Band.Housed {θ : Turf} (b c : Band θ) : Prop where
  source : b.source = c.source
  page : b.page = c.page
  slots : b.slots = c.slots
  u : EqOn b.u.uncurry c.u.uncurry (sp ⁻¹' Ha.ki)
  cut (t : ℝ) : b.u t = Ha.shopI.cut (c.u t)

namespace Piano

open Port.Control.Base (show0)
open Album.Base

variable [Keys] [Cusp.Engine] [Port.Control.Base] [Album.Base] [Next.West] [Piano]

structure Good (e : Cal.Env) : Prop where
  house : Round.House (show0 e).toTake (venue e + 4) (arc e) 5.4
  origin : Ev ((arc e).fn 0 = (zero e).band)
  fn (p : Hy (Cue e)) (hp : Ev (‖p‖ < 5.4)) :
    Ev (Band.Housed ((arc e).fn p) ((Next.West.arc e).fn p))
  vel (p : Hy (Cue e)) (hp : Ev (‖p‖ < 5.4)) (v : Hy (Cue e)) (hv : ‖v‖ ≲ 1) :
    Ev (Band.Housed ((arc e).vel p v) ((Next.West.arc e).vel p v))
  nil (p : Hy (Cue e)) (hp : Ev (‖p‖ < 5.4)) (z : Hy ℂ) (hz : Ev (‖z‖ = 1))
      (i : OKey e) (w : Hy ℂ) (hw : ‖w‖ ≲ 1) :
    Ev (Band.Housed ((arc e).nil p z i w) ((Next.West.arc e).nil p z i w))

class API [Requested] : Prop where
  good {e : Cal.Env} (he : Requested.valid e) : Good e

export API (good)

end Piano

/-- Comparison to the pre-correction field. -/
structure Shadow {θ : Turf} (b c : Hy (Band θ)) : Prop where
  poly : b.u ≲g[pulse.poly, Ground.Iso θ.sound univ] 1
  small : b.u - c.u ≺₀g[pulse.poly, Ground.Iso (θ.sound - 1000) univ] 1

variable [Keys] [Cusp.Engine] [Tracks] {e : Cal.Env}

/-- Delivery quality on a parameter disk of radius `r`. -/
structure Fixed (τ : Take e.θ) (ref act : Arc e (Band e.θ)) (r : ℝ) : Prop where
  u_jets : Ev (Jets (Ground.Iso (e.θ.sound - 1000) univ) (Metric.ball 0 r)
    (fun p => (act.fn p).u) (fun p v => (act.vel p v).u))
  on (p : Hy (Cue e)) (hp : Ev (‖p‖ < r)) :
    Ev (((act.fn p).take τ).On)
  loop (p : Hy (Cue e)) (hp : Ev (‖p‖ < r)) :
    Ev (∀ v, ((act.fn p).take τ).Loop (act.vel p v).tape (act.vel p v).song)
  wind (p : Hy (Cue e)) (hp : Ev (‖p‖ < r))
      (z : Hy ℂ) (hz : Ev (‖z‖ = 1)) (i : OKey e) :
    Ev (((act.fn p).take τ).Wind z (Cx.map Band.tape (act.nil p z i))
      (Band.wind z (act.nil p z i)))
  base (p : Hy (Cue e)) (hp : Ev (‖p‖ < r)) :
    Shadow (act.fn p) (ref.fn p)
  vel (p : Hy (Cue e)) (hp : Ev (‖p‖ < r)) (v : Hy (Cue e)) (hv : ‖v‖ ≲ 1) :
    Shadow (act.vel p v) (ref.vel p v)
  nil (p : Hy (Cue e)) (hp : Ev (‖p‖ < r))
      (z : Hy ℂ) (hz : Ev (‖z‖ = 1)) (i : OKey e) (w : Hy ℂ) (hw : ‖w‖ ≲ 1) :
    Shadow (act.nil p z i w) (ref.nil p z i w)

theorem Fixed.pre {τ : Take e.θ} {ref act : Arc e (Band e.θ)} {r r' : ℝ}
    (h : Fixed τ ref act r) {t : Tilt e} (ht : t.Good r' r) :
    Fixed τ (ref.pre t) (act.pre t) r' where
  u_jets := (h.u_jets.and (ht.jets.and ht.maps)).mono fun ⟨h, hj, hm⟩ => h.comp hj hm
  on _ hp := h.on _ (ht.lt _ hp)
  loop _ hp := (h.loop _ (ht.lt _ hp)).mono fun h _ => h _
  wind _ hp := h.wind _ (ht.lt _ hp)
  base _ hp := h.base _ (ht.lt _ hp)
  vel _ hp _ hv := h.vel _ (ht.lt _ hp) _ (ht.safe _ _ hp hv)
  nil _ hp := h.nil _ (ht.lt _ hp)

namespace FixM

open Port.Control.Base (show0)

class API [Requested] [Piano] [CutD] [FixM] [Port.Control.Base] [Album.Base] : Prop where
  tilt {e : Cal.Env} (he : Requested.valid e) : (CutD.tilt e).Good 5 5.3
  origin {e : Cal.Env} (he : Requested.valid e) :
    Ev ((arc e).fn 0 = (Album.Base.zero e).band)
  fixed {e : Cal.Env} (he : Requested.valid e) :
    Fixed (show0 e).toTake ((Piano.arc e).pre (CutD.tilt e)) (arc e) 4.5

export API (fixed origin)

end FixM

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser
