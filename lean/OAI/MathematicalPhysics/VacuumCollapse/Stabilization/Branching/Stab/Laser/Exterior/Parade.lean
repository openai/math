module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.Press
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.Register
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.GlobalK.Request
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior

/-!
# Exterior profiles, including linear responses

`Process` and `Finale` register profiles from the laser expansion. We certify
these before clipping in a microscopic neighborhood of the red. For
example this records full regularity of the profile fields around points
of the exterior, all the way through the moving wedge, and the leading
dependence of the slow profile on the amplitude knobs.

For a linear response the certificates still use families over the knob
disk: one just takes constant families. There is no joint dependence
required on where or how we request a linear response.

-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Exterior

open Filter Topology SmoothBranching.Ultra
open scoped ContDiff
open scoped Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise
sb_fix_matrix

open Branching.EAlg SmoothBranching.EAlg Branching.Stab.Laser.Next SmoothBranching.Stab.Laser.Next
open Branching.Stab.Laser.GlobalK (Request)

variable [Keys] {e : Cal.Env}

/-- Slow profile and wave in the exterior. -/
class Process where
  root (e : Cal.Env) : Lilt e.θ
  path (e : Cal.Env) : Hy (Cue e → Scroll e.θ)
  response {e : Cal.Env} (r : Request e) : Hy (Duo (Scroll e.θ))
  /-- Updated target after paying the actuator coefficients in a bordered request. -/
  bforce {e : Cal.Env} (r : Request e) : Hy (Cx (Ground (Ten ℝ)))

/-- Added oscillatory tape. -/
class Finale where
  gloss (e : Cal.Env) : Hy (Cue e → Plus)
  glossPair {e : Cal.Env} (r : Request e) : Hy (Duo Plus)

def disk (e : Cal.Env) := Metric.ball (0 : Cue e) 6

/-- A linear request at a point on the disk. -/
structure Asked [Album.Base] [Port.Control.Base] (r : Request e) : Prop where
  good : r.Good (Album.Base.R e)
  linear : r.kind ≠ .nonlinear
  disk : Ev (‖r.point‖ < 6)

def finalForce [Process] (r : Request e) : Hy (Cx (Ground (Ten ℝ))) :=
  if r.border then Process.bforce r else r.force

/-- The two target fields in a request, scaled to physical units. -/
def rhs [Process] (r : Request e) : Hy (Duo TenField) :=
  fun i => pulse.a ^ 4 • ((finalForce r) (Duo.key i)).uncurry

def actuator (r : Request e) : Hy (Duo EnvFn) :=
  fun i => pulse.a ^ 4 • (r.act (Duo.key i)).uncurry

def voicing {θ : Turf} (a : Album θ) : TenField × SlotsFn θ :=
  (a.band.u.uncurry, a.band.slots)

variable [Process]

namespace Process

/-- The base response at a request point, as a constant family. -/
def spot (r : Request e) : Hy (Cue e → Scroll e.θ) := fun _ => path e r.point

def pair (r : Request e) : Hy (Cue e → Duo (Scroll e.θ)) := fun _ => response r

end Process

namespace Finale

variable [Finale]

def path (e : Cal.Env) : Hy (Cue e → Parade e.θ) :=
  fun p => ⟨Process.path e p, gloss e p⟩

def response (r : Request e) : Hy (Duo (Parade e.θ)) :=
  fun i => ⟨Process.response r i, glossPair r i⟩

def spot (r : Request e) : Hy (Cue e → Parade e.θ) := fun _ => path e r.point

def pair (r : Request e) : Hy (Cue e → Duo (Parade e.θ)) := fun _ => response r

end Finale

namespace Process

variable [Album.Base] [Port.Control.Base] [Ray.Layout] [Plan] [Mount]

/-- Exterior leading terms, regularity and echo laws of profiles. -/
structure Compliant (e : Cal.Env) (φ₀ : Scalar) : Prop where
  origin : (board e).Root (Album.Base.zero e).band.page (root e)
  start : Ev ((board e).Start φ₀ (root e) (path e 0))
  roll : (board e).Roll φ₀ (disk e) (path e)
  pages : Ev (Board.SmoothNotes (disk e) (fun p => (path e p).l.pages))
  ahead : ∃ c : Hy (Cue e → Lilt e.θ),
    (board e).Ahead (disk e) (root e) (fun p => (path e p).l) c ∧
    Ev (∀ p ∈ disk e, (board e).Reads (voicing (Album.Base.beam e p)) (c p))
  pair_roll {r : Request e} : Asked r → (board e).RollPair r.twist (disk e) (spot r) (pair r)
  pinned {r : Request e} : Asked r → r.kind = .pin → Ev (∀ i, (response r i).l.pages = 0)
  pair_ahead {p : Hy (Cue e)} {z : Hy ℂ} {j : OKey e} : Asked (.nil p z j) →
    ∃ c : Hy (Duo (Lilt e.θ)),
      (board e).AheadPair z (disk e) (root e) (fun _ => (path e p).l)
        (fun _ i => (response (.nil p z j) i).l) (fun _ => c) ∧
      Ev (∀ i, (board e).Reads (voicing (Album.Base.echo e z j (Duo.key i))) (c i))
  target {r : Request e} : Asked r →
    Request.TargetOK (Port.Control.Base.show0 e) r.twist (finalForce r) r.act
  diamond {r : Request e} : Asked r → ∀ i,
    Ev (∀ z, Set.EqOn ((finalForce r) z).uncurry (r.force z).uncurry
      ((board e).fleet.diamond i (15 * (board e).fleet.L)))

end Process

namespace Finale

variable [Finale] [Port.Control.Base]

open Port.Control.Base (show0)

/-- Actual (sensor-derived) setting field. -/
def env (e : Cal.Env) : Hy (Cue e → EnvFn) :=
  fun p => ((show0 e).scene.env (Ground.curry ((path e p).u pulse.K))).uncurry

def spotEnv (r : Request e) : Hy (Cue e → EnvFn) := fun _ => env e r.point

/-- Setting variation, including the request. -/
def denv (r : Request e) : Hy (Cue e → Duo EnvFn) :=
  fun _ i =>
    let v := path e r.point
    ((show0 e).scene.denv (Ground.curry (v.u pulse.K))
      (Ground.curry (v.du (response r i) pulse.K))).uncurry + actuator r i

variable [Album.Base] [Ray.Layout] [Plan] [Mount]

/-- Added tape rate, setting fields, defects. -/
structure Valid (e : Cal.Env) : Prop where
  quiet : Ev ((board e).Quiet (gloss e 0))
  trim : (board e).Trim (disk e) (path e)
  pages : Ev (Board.SmoothNotes (disk e) (fun p => (gloss e p).pages))
  press : (board e).Press (disk e) (Process.path e) (env e)
  accurate : (board e).Accurate (disk e) (path e) (env e)
  change : (board e).All .base pulse.σ 1 (disk e)
    (fun p => env e p - (board e).key.param)
  pair_trim {r : Request e} : Asked r → (board e).TrimPair r.twist (disk e) (spot r) (pair r)
  pinned {r : Request e} : Asked r → r.kind = .pin → Ev (∀ i, (glossPair r i).pages = 0)
  pair_press {r : Request e} : Asked r → (board e).PressPair r.twist (disk e)
    (Process.spot r) (Process.pair r) (spotEnv r) (denv r) (fun _ => rhs r)
  pair_accurate {r : Request e} : Asked r → (board e).AccuratePair r.twist (disk e)
    (spot r) (pair r) (spotEnv r) (denv r) (fun _ => rhs r)

end Finale

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior
