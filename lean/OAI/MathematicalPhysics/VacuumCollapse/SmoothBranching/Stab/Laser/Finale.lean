module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Optics.ShutterAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabDeskLatch
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.PoleWeather
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Finale

open Stabilization

/-!
# Post-lock guarantees

Conclusions requested at the end of the allocator lock, for taking
to the shutter arc. Besides rank and spectral exclusion, this
includes high metric continuity along that final arc.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open Stabilization.Branching Stabilization.Branching.Stab Stabilization.Branching.Stab.Laser

open Ultra Stabilization.Branching.Cal Stabilization.Branching.Stab.Laser.Optics Stabilization.Branching.Stab.Laser.Optics.Booth
open Stabilization.Branching.Stab.Port.Control.Base (show0)
open scoped Topology FastInstances Weyl.Fast

variable [Keys] [Port.Control.Base] [SiteCore] [SiteData] [Tracks] [Cusp.Engine]

abbrev run (e : Env) (a : Album e.θ) : Run e.θ :=
  a.run (show0 e).toRun

def fabric (e : Env) (a : Album e.θ) :=
  Ha.plant (show0 e).site.g (show0 e).u (show0 e).v a.band.u a.v

abbrev console (e : Env) (a : Album e.θ) (site : Site) (c : Cmd) :
    Console e.θ :=
  ⟨⟨run e a, site⟩, c⟩

def disk (e : Env) : Set (Cue e) := Metric.ball 0 2

structure Tour (e : Env) (a : Cue e → Album e.θ) : Prop where
  along (p) (hp : p ∈ disk e) :
    TendsCOn (98 * e.θ.S / 100 : ℕ) (𝓝 p) (fun q => fabric e (a q)) (fabric e (a p)) Cyl.X
  knobs (p) (hp : p ∈ disk e) (i) : ContinuousAt (fun q => (a q).knobs i) p

variable [Booth] [Album.Base] [CutD] [FixM] [Next.East] [Door]

/-- The conclusions to take to the shutter arc. -/
structure Festival (e : Env) : Prop where
  map : (Door.tilt e).Good 3 4
  mount (p : Hy (Cue e)) (hp : Ev (‖p‖ < 3)) :
    Ev (Page.Built e.θ (run e ((Door.arc e).fn p)).tape ∧
      (p.1.1 = 1 → (run e ((Door.arc e).fn p)).Shade e.n) ∧
      ∀ site c,
        Portrait e (show0 e) (cmd e)
          ((Door.arc e).fn p) ((Door.arc e).vel p) site c →
        Latch e true (console e ((Door.arc e).fn p) site c))
  tour (t : Tilt e) (ht : t.Good 2 3) :
    Ev (Tour e (((Door.arc e).pre t).fn))

class FestivalAPI [Requested] : Prop where
  festival {e : Env} (he : Requested.valid e) : Festival e

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Finale
