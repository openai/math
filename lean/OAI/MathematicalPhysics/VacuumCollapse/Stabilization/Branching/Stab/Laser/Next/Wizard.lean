module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Next.Port
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Next.Edit
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Next

/-!
# Choosing the two exterior regions

The `Deck` configurations in which we use `StageAPI` to continue the
arc. We only need reference geometry, settings and column data here,
and do not use shooting or WKB estimates.
-/

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Next

open Branching.Ha SmoothBranching.Ha Branching.WJ SmoothBranching.WJ Branching.EAlg SmoothBranching.EAlg Branching.Ground SmoothBranching.Ground SmoothBranching.Ultra Set
open scoped Topology Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed

sb_fix_matrix

open Port.Control.Base (show0)
open Ray.Layout

class Wizard where
  west : Cal.Env → Deck
  east : Cal.Env → Deck
  /-- West columns must continue a little beyond the original chamber. -/
  wand (e : Cal.Env) : Album e.θ →ₗ[ℝ] State

namespace Deck

variable (d : Deck)

/-- Inner cutoff: one on active, changing within the apron. -/
def hem (x : Sp) := Real.smoothTransition (1 + 2 * (d.h x + d.depth))

end Deck

def West.target (θ : Turf) := θ.L ^ 2
def West.reserve (θ : Turf) := θ.S + 8500 * θ.B
def East.target (θ : Turf) := θ.L
def East.reserve (θ : Turf) := θ.pitch + 3 * θ.L

namespace Wizard

def westCol {θ : Turf} (w : Album θ →ₗ[ℝ] State) : Album θ →ₗ[ℝ] Request :=
  LinearMap.prod 0 w

def eastCol {θ : Turf} : Album θ →ₗ[ℝ] Request :=
  Album.xi.prod Album.v

section

variable [Keys] [Album.Base]

structure Columns (e : Cal.Env) (d : Deck) (n : ℕ) (M : Album e.θ →ₗ[ℝ] Request) : Prop where
  beam (p : Hy (Cue e)) (hp : ‖p‖ ≲ 1) :
    d.Column (fuel n) (M (Album.Base.beam e p))
  shifts (p : Hy (Cue e)) (hp : ‖p‖ ≲ 1) :
    Ev (Shifts d.active (tx d.P 0) (M (Album.Base.beam e p)).2.uncurry)
  nil (z : Hy ℂ) (hz : Ev (‖z‖ = 1)) (i : OKey e) (w : Hy ℂ) (hw : ‖w‖ ≲ 1) :
    d.Column (fuel n) (M (Album.Base.echo e z i w))

end

/-- Configuration in the shrinking chamber. No feedback on the annulus;
we can use a blank setup with matching local settings. -/
structure Shrinking {θ : Turf} (s : Run θ) (m : Wedge.Mold) (b : Beam)
    (d : Deck) (w : Album θ →ₗ[ℝ] State) : Prop where
  equipped : d.Equipped (West.target θ) (West.reserve θ)
  radius : d.R ∈ Ioo 0.133 0.134
  depth : d.depth = 2
  height (x : Sp) (hx : rad (sp x) ≤ d.R) : d.h x = 3 * m.f x
  period : d.P = s.P
  beam : d.beam = b
  rate : d.rate = -1
  dial : d.ξ = 0
  locus : d.setup.locus = ∅
  localS : d.setup.localS = s.setup.localS
  reference (x : Sp) (hx : rad (sp x) < 0.133) :
    d.u.uncurry x = d.hem x • s.u.uncurry x
  column (a : Album θ) :
    EqOn (w a).uncurry a.band.u.uncurry (West.zone m)

/-- Configuration in the expanding chamber. The inner apron lies
around the overlap, where switching is regular at the base. -/
structure Expanding {θ : Turf} (s : Run θ) (d : Deck) : Prop where
  equipped : d.Equipped (East.target θ) (East.reserve θ)
  radius : d.R = s.cap
  period : d.P = s.P
  rate : d.rate = 1
  dial : d.ξ = s.xi
  setup : d.setup = s.east
  zone : d.active = East.zone s.cap
  shadow (x : Sp) (hx : x ∈ d.field) :
    d.h x < 0 ↔ radF (sp x) < 0.130
  apron (x : Sp) (hx : x ∈ closure d.apron) :
    radF (sp x) ∈ Ioo 0.122 0.133 ∧ Sliced (switched s.u x)
  reference : EqOn d.u.uncurry s.v.uncurry d.active
  switched (x : Sp) (hx : x ∈ d.shadow) :
    d.u.uncurry x = d.hem x • (across s.u).uncurry x
  /-- Stability on this deck gives back a guarded expanding chamber. -/
  guarded (ξ : Hy Dial) (u : Hy State)
      (h : d.Forecast W ξ u) (hs : Ev (d.Stable ξ u)) :
    Ev (StudioE s.east ξ s.cap u ⊤ s.P ∧ Guard θ s.east ξ s.cap u s.P)

variable [Keys] [Album.Base] [Port.Control.Base] [Suit]
  [Fill.Rim] [Wizard]

structure Ready (e : Cal.Env) : Prop where
  shrinking : Shrinking (show0 e).toRun (Fill.rim e) (Suit.beam e) (west e) (wand e)
  expanding : Expanding (show0 e).toRun (east e)
  sky : Ray.LitSky (show0 e) (west e).beam (east e).beam
  west_col : Columns e (west e) (West.target e.θ) (westCol (wand e))
  east_col : Columns e (east e) (East.target e.θ) eastCol

class API [Requested] : Prop where
  ready {e : Cal.Env} (he : Requested.valid e) : Ready e

export API (ready)

end Wizard

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Next
