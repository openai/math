module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Next.Deck
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Ray.World
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Across
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Guard
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Canon
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Fill.Data
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Next

/-!
# Two exterior extensions of the laser arc

Here are the interfaces for Hn in the laser campaign (also Xo, Ah).
* `West.API`: after filling to the cap, continue to the outer rim of the
  shrinking chamber. This gives another `Round`. We keep track of some
  asymptotic data in `Eyepatch` and `Beacon`.
* `East.API`: once we have corrected solutions, continue through
  the expanding chamber. We have a `Passage` (the exact conditions
  on the expanded side) as well as asymptotics.

## Roadmap

Compare paper IV from `iv:N2` (choosing a fixed spacelike rim)
through `iv:Hn4` (correction and stability in the expanding chamber),
toward `iv:Hn1.2` (continuation with prescribed variations). Also
paper I Xo1 and Ah3 on versions with exterior outflow. Rather than
quote an all-purpose continuation theorem, the campaign produces items
as needed, in stages. Notably we handle the enlargement past the original
overlap by a **separate shrinking stage** (before full correction),
with its own outflow, instead of adapting expanding coordinates to
the new rim.

* `Wizard.Annulus`: geometric choices and background checks on
  the two stages, `Wizard.API`; `Deck` has the common setup.
* `Edit` (`StageAPI`): continuation call with WKB data on the collar
  as input; geometry during passage (in particular packet flight)
  plays a key role. `Sail.Vessel`: using this solver on arcs, including
  variations.
* `Sail.Splice`: the shrinking stage, `West.API`. The output still
  allows reduced source. Besides asymptotics it has WKB portal data
  for further analysis of the linearization. Internally retain WKB
  certificates through a slightly extended switch overlap.
* `Sail.East`: the expanding stage, `East.API`. Switch inputs
  (also WKB, `Weld`); guard includes ancient homogeneous uniqueness
  for the exact corrected solutions.
* Asymptotics at end of `Deck`. `Glint` uses a clear region to specify where
  we need accuracy of many derivatives against the slow guide, not the
  WKB oscillations; see `East.clean` for this region on the expanding
  side.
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
open Album.Base Ray.Layout

/-! ## Asymptotics -/

abbrev Glint := GlintAt pulse
abbrev Haze := HazeAt pulse

section arc

variable [Keys] {e : Cal.Env}

/-- Asymptotics of the continued arc relative to a base state and a
desired guide arc. -/
structure Eyepatch (zone : Set Sp) (clear : Hy (Set Sp))
    (base : State) (a guide : Arc e State) (r : ℝ) : Prop where
  haze (p : Hy (Cue e)) (hp : Ev (‖p‖ < r)) :
    Haze zone (e.θ.L - 50) (a.fn p - base).uncurry
  fn (p : Hy (Cue e)) (hp : Ev (‖p‖ < r)) :
    Glint zone clear (e.θ.L - 50) (a.fn p - guide.fn p).uncurry
  grad (p : Hy (Cue e)) (hp : Ev (‖p‖ < r)) (s : Sting e) (hs : s.Good) :
    Glint zone clear (e.θ.L - 50) (a.grad p s - guide.grad p s).uncurry

theorem Eyepatch.pre {zone : Set Sp} {clear : Hy (Set Sp)} {base : State}
    {a guide : Arc e State} {r r' : ℝ} {t : Tilt e} (h : Eyepatch zone clear base a guide r)
    (ht : t.Good r' r) : Eyepatch zone clear base (a.pre t) (guide.pre t) r' where
  haze _ hp := h.haze _ (ht.lt _ hp)
  fn _ hp := h.fn _ (ht.lt _ hp)
  grad p hp s hs := by
    simp only [Arc.grad_pre]
    exact h.grad _ (ht.lt _ hp) _ (ht.change p hp s hs)

end arc

/-! ## Shrinking-chamber continuation -/

namespace West

def zone (m : Wedge.Mold) : Set Sp :=
  {x | rad (sp x) < 0.133 ∧ -2/3 < m.f x}

variable [Keys] {e : Cal.Env}

/-- Where we continue, connection to the `Deck` framework and its WKB
portal. The height has the expected form, and we have equality for
the LC. -/
def Beacon (τ : Take e.θ) (m : Wedge.Mold) (a : Arc e State) (r : ℝ) :=
  ∃ (d : Deck) (q b : ℕ), d.Firm q b ∧ d.rate ≤ 0 ∧ 0.133 < d.R ∧ d.depth = 2 ∧
    (∀ x : Sp, rad (sp x) ≤ 0.133 → d.h x = 3 * m.f x) ∧
    EqOn (τ.scene.lc τ.u).uncurry (d.lc d.ξ d.u).uncurry (zone m) ∧
    ∀ p : Hy (Cue e), Ev (‖p‖ < r) →
      ∃ u : Hy State, d.Forecast W d.ξ u ∧ d.Portal pulse d.ξ u ∧
        Ev (EqOn (τ.scene.lc (a.fn p)).uncurry (d.lc d.ξ u).uncurry (zone m))

section

variable {θ : Turf}

/-- Agreement with previous round on the cap. -/
structure Echo (m : Wedge.Mold) (b c : Band θ) : Prop where
  u : EqOn b.u.uncurry c.u.uncurry (m.cap 0)
  page : b.page = c.page
  slots : b.slots = c.slots

end

structure Resonance (τ : Take e.θ) (m : Wedge.Mold)
    (a old : Arc e (Band e.θ)) (r : ℝ) : Prop where
  fn (p : Hy (Cue e)) (hp : Ev (‖p‖ < r)) :
    Ev (Echo m (a.fn p) (old.fn p))
  grad (p : Hy (Cue e)) (hp : Ev (‖p‖ < r)) (s : Sting e) (hs : s.Good) :
    Ev (Echo m (a.grad p s) (old.grad p s))
  env (p : Hy (Cue e)) (hp : Ev (‖p‖ < r)) :
    Ev (τ.scene.env (a.fn p).u = τ.scene.env (old.fn p).u)
  lc (p : Hy (Cue e)) (hp : Ev (‖p‖ < r)) :
    Ev (EqOn (τ.scene.lc (a.fn p).u).uncurry (τ.scene.lc (old.fn p).u).uncurry (m.cap 0))

variable [Cusp.Engine] [Port.Control.Base] [Album.Base] [Suit]
  [Fill.Rim] [Fill.Data] [West]

def order (θ : Turf) := θ.S + 8000 * θ.B

structure Good (e : Cal.Env) : Prop where
  round : Round (show0 e).toTake (venue e + 4) (arc e) 5.4 (order e.θ) (fun _ => sp ⁻¹' ki)
  copy : Ev (Band.Copy ((arc e).fn 0) (zero e).band (sp ⁻¹' ki))
  echo : Resonance (show0 e).toTake (Fill.rim e) (arc e) (Fill.arc e) 5.4
  scope : Eyepatch (zone (Fill.rim e)) {x | 1 < (Suit.beam e).ρ x} (show0 e).u
    ((arc e).map Band.u) ((Album.guide e).map (Band.u.comp Album.band)) 5.4
  beacon : Beacon (show0 e).toTake (Fill.rim e) ((arc e).map Band.u) 5.4

class API [Requested] : Prop where
  good {e : Cal.Env} (he : Requested.valid e) : Good e

export API (good)

end West

/-! ## Expanding-chamber continuation -/

def East.zone (cap : ℝ) : Set Sp := {x | radF (sp x) ∈ Ioo 0.123 cap}

def East.order (θ : Turf) := θ.pitch + θ.L

section ordinary
variable {θ : Turf}

/-- Regular fields in the expanding chamber. -/
structure Admitted (θ : Turf) (cap : ℝ) (v : State) : Prop where
  iso : (Iso (East.order θ) univ).mem v
  per : v.Per univ
  canon (t) : canonE cap (v t) = v t

/-- The exact conditions at one solution (see Hn). -/
structure Passport (s : Run θ) : Prop extends Admitted θ s.cap s.v where
  studio : StudioE s.east s.xi s.cap s.v ⊤ s.P
  guard : Guard θ s.east s.xi s.cap s.v s.P
  periodic : Function.Periodic s.v s.P
  pairing : Pairing s.east s.xi s.cap s.u s.v

/-- Conditions on one variation. -/
structure Route (s : Run θ) (d : Album θ) : Prop extends Admitted θ s.cap d.v where
  variation : Variation s.east s.xi s.cap s.u s.v d.band.u d.v d.xi

end ordinary

variable [Keys] {e : Cal.Env}

structure Passage (s : Run e.θ) (a : Arc e (Album e.θ)) (r : ℝ) : Prop where
  jets : Ev (Jets (Iso (East.order e.θ) univ) (Metric.ball 0 r)
    (fun p => (a.fn p).v) (fun p h => (a.vel p h).v))
  poly (p : Hy (Cue e)) (hp : Ev (‖p‖ < r)) :
    (a.fn p).v ≲g[pulse.poly, Iso (East.order e.θ) univ] 1
  passport (p : Hy (Cue e)) (hp : Ev (‖p‖ < r)) :
    Ev (Passport ((a.fn p).run s))
  vel (p : Hy (Cue e)) (hp : Ev (‖p‖ < r)) :
    Ev (∀ h, Route ((a.fn p).run s) (a.vel p h) ∧ Function.Periodic (a.vel p h).v s.P)
  nil (p : Hy (Cue e)) (hp : Ev (‖p‖ < r)) (z : Hy ℂ) (hz : Ev (‖z‖ = 1)) (i : OKey e) :
    Ev (∀ w, Route ((a.fn p).run s) (a.nil p z i w) ∧
      ∀ t, (a.nil p z i w).v (t + s.P) = (a.nil p z i (w * z⁻¹)).v t)

theorem Passage.pre {s : Run e.θ} {a : Arc e (Album e.θ)} {r r' : ℝ} {t : Tilt e}
    (h : Passage s a r) (ht : t.Good r' r) :
    Passage s (a.pre t) r' where
  jets := (h.jets.and (ht.jets.and ht.maps)).mono fun ⟨h, j, m⟩ => h.comp j m
  poly _ hp := h.poly _ (ht.lt _ hp)
  passport _ hp := h.passport _ (ht.lt _ hp)
  vel _ hp := (h.vel _ (ht.lt _ hp)).mono fun h _ => h _
  nil _ hp := h.nil _ (ht.lt _ hp)

namespace East

/-- Region behind the packet near the mirror horizon. -/
def clean [Port.Control.Base] (e : Cal.Env) : Hy (Set Sp) :=
  {x | (show0 e).site.shell.rev.sheet.gap (Cyl.revT x) < pulse.K ^ (-0.125 : ℝ)}

variable [Port.Control.Base] [Album.Base] [CutD] [FixM] [East]

class API [Requested] : Prop where
  origin {e : Cal.Env} (he : Requested.valid e) : Ev ((Door.frame e).fn 0 = zero e)
  passage {e : Cal.Env} (he : Requested.valid e) :
    Passage (show0 e).toRun (Door.frame e) 4
  scope {e : Cal.Env} (he : Requested.valid e) :
    Eyepatch (zone (show0 e).cap) (clean e) (show0 e).v
      ((Door.frame e).map Album.v)
      (((Album.guide e).pre (CutD.tilt e)).map Album.v) 4

export API (origin passage scope)

end East

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Next
