module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.LaserBand
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabSeamDefs
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Ray.Layout
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Page.StabPageGauge
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser

open scoped Names

open_stabilization_methods

/-!
# Leading columns at the base station: shrinking side

As well as choosing the columns we set a generous box allowance. We can
solve arbitrary high seam faults on the unit circle, under this allowance
for the primitive page support. See also `Album.Media` below.

See in particular Hl1 and Hl2.
-/

set_option genSizeOf false
set_option genInjectivity false
set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser

open SmoothBranching.Ultra
open scoped SmoothBranching.FastInstances SmoothBranching.Weyl.Fast

variable {θ : Turf} [Tracks]

/-- Resolution of unit-circle seam faults with controlled primitive. -/
def Ctrl (τ : Take θ) (R : ℝ) : Prop :=
  ∀ (b : Budget) (z : Hy ℂ), Ev (‖z‖ = 1) →
    ∀ y : Hy (Cx (State θ)), y ≲g[b, (stGauge θ θ.high).cx] 1 →
      ∃ (x : Hy (Cx (State θ))) (p : Hy (Cx Page)),
        x ≲g[b, (stGauge θ θ.mid).cx] 1 ∧
        Ev (∀ w, Function.support (p w) ⊆ Page.box R) ∧
        (∀ k, p ≲g[b, (Page.gauge k).cx] 1) ∧
        Ev (τ.fault z x (Drive.wind z (Cx.map (Page.long θ).toLinearMap p)) = y)

namespace Band

/-- Uniform estimates accompanying one column (and its generated song). -/
structure Melody (τ : Take θ) (R : ℝ) (c : Hy (Band θ)) (s : Hy (Song θ)) : Prop where
  box : Ev (Function.support c.page ⊆ Page.box R)
  page (k : ℕ) : c.page ≲g[.base, Page.gauge k] 1
  slice : τ.slice 0 s ≲g[.base, stGauge θ θ.mid] 1

/-- Real loop column. -/
structure Voice (τ : Take θ) (R : ℝ) (c : Hy (Band θ)) : Prop where
  loop : Ev (τ.Loop c.tape c.song)
  melody : Melody τ R c c.song

/-- Column for one twist. -/
structure Choir (τ : Take θ) (R : ℝ) (z : Hy ℂ) (c : Hy (Cx (Band θ))) : Prop where
  unit : Ev (‖z‖ = 1)
  turns : Ev (τ.Wind z (Cx.map tape c) (wind z c))
  melody (w : Hy ℂ) (hw : ‖w‖ ≲ 1) : Melody τ R (c w) (wind z c w)

variable {τ : Take θ} {R : ℝ}

theorem Voice.unforced {c : Hy (Band θ)} (h : Voice τ R c) : Ev (c.source = 0) := by
  filter_upwards [h.loop] with _ hw
  exact congrArg (Drive.force ·) hw.1

theorem Choir.unforced {z : Hy ℂ} {c : Hy (Cx (Band θ))} (h : Choir τ R z c) :
    Ev (∀ w, (c w).source = 0) := by
  filter_upwards [h.turns] with _ hw
  intro w
  exact congrArg (fun p : Cx Drive => (p w).force) hw.1

end Band

namespace Album

open Base Branching.Stab.Laser.Ray SmoothBranching.Stab.Laser.Ray
open Port.Control.Base (show0)

variable [Keys] [Base] [Port.Control.Base] [Layout]

/-- Our base album represents the base station and provides good shrinking
columns. Also specifies two generous constants, `R` (spectral) and `venue`
(page box). -/
structure Good (e : Cal.Env) : Prop where
  base : (zero e).run (show0 e).toRun = (show0 e).toRun
  source : (zero e).band.source = 0
  box : Function.support (zero e).band.page ⊆ Page.box (venue e)
  rest (h : Pole.Pot e.n) : beam e (h,0,0,0) = 0
  real (p : Hy (Cue e)) (hp : ‖p‖ ≲ 1) :
    Band.Voice (show0 e).toTake (venue e) (beam e p).band
  nil (z : Hy ℂ) (hz : Ev (‖z‖ = 1)) (i : OKey e) :
    Band.Choir (show0 e).toTake (venue e) z (Cx.map band (echo e z i))
  ctrl : Ctrl (show0 e).toTake (venue e)
  large : max 1 (Port.Control.Base.radius e) < R e
  sun : 2 * Pole.sun (show0 e).P < R e
  roomy : Layout.cost e + 2 < venue e
  past : (show0 e).Un (Real.log (R e) / (show0 e).P) = ⊥

class Media [Requested] : Prop where
  good {e : Cal.Env} (he : Requested.valid e) : Good e

export Media (good)

end Album

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser
