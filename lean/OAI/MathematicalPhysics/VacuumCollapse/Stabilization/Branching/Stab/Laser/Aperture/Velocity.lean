module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Round
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JetAt
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Aperture

/-!
# Velocity on the parameter path

We give a criterion at joint high regularity for an approximate solution
arc. The joint bounds are through high (standard) orders, in path
parameter and spacetime together. Unit-twist nilpotent solutions along
the arc are inputs; the velocity and the fact that it solves (to required
accuracy) are outputs.
-/

@[expose] public section

set_option autoImplicit false

open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser

open Filter
open scoped Topology ContDiff

noncomputable section

open Set SmoothBranching.Ultra Branching.EAlg SmoothBranching.EAlg
open scoped SmoothBranching.FastInstances SmoothBranching.Weyl.Fast

variable [Keys] [Cusp.Engine] {e : Cal.Env}

/-- Initial regularity level for the path. -/
def order (θ : Turf) : ℕ := θ.S + 11000 * θ.B

local notation "P" => Cue e

/-- High joint regularity at a parameter value. -/
structure High (τ : Take e.θ) (b : Hy (P → Band e.θ)) (p : Hy P) : Prop where
  u (x : Hy (V 4)) : JetAt pulse.poly (e.θ.S - 80) 1
    (fun (q,y) => (b q).u.uncurry y) (p,x)
  slots (t : Hy ℝ) : JetAt pulse.poly (e.θ.pitch + 10) 1
    (fun (q,y) => (b q).slots y) (p,t)
  page (x : Hy (V 3)) : AllJetAt pulse.poly 1
    (fun (q,y) => (b q).page y) (p,x)
  page_smooth : Ev (∀ x, ContDiffAt ℝ ∞ (fun (q,y) => (b q).page y) (p,x))
  source (x : Hy (V 4)) : JetAt pulse.poly (order e.θ + 20) 1
    (fun (q,y) => (b q).source.uncurry y) (p,x)
  negligible (x : Hy (V 4)) : jnorm (order e.θ + 20)
    (fun (q,y) => (b q).source.uncurry y) (p,x) ≺₀[pulse.poly] 1
  rem (x : Hy (V 4)) : JetAt pulse.poly (order e.θ + 20) 1
    (fun (q,y) => ((b q).take τ).rem.uncurry y) (p,x)

/-- High-quality nonlinear path. -/
structure Cradle (τ : Take e.θ) (R : ℝ) (b : Hy (P → Band e.θ)) (r : ℝ)
    (z : Hy (P → Set (V 4))) : Prop where
  chair (p : Hy P) (hp : Ev (‖p‖ < r)) : Band.Chair τ R (order e.θ) (b p) (z p)
  time (p : Hy P) (hp : Ev (‖p‖ < r)) : Ev (Band.Time τ.P (b p))
  high (p : Hy P) (hp : Ev (‖p‖ < r)) : High τ b p
  persists (p : Hy P) (hp : Ev (‖p‖ < r)) : Ev (∀ x ∈ z p, ∀ᶠ q in 𝓝 p, x ∈ z q)
  good (p : Hy P) (hp : Ev (‖p‖ < r)) : Ev (∀ x ∈ z p, Reduced.Good ((b p).u.uncurry x))
  locus (p : Hy P) (hp : Ev (‖p‖ < r)) : Ev (τ.setup.locus ⊆ z p)

open scoped Matrix Matrix.Norms.Elementwise SmoothBranching.FastInstances.Elementwise in
/-- Actual velocities at a parameter value. -/
structure Actual (τ : Take e.θ) (b : P → Band e.θ) (p v : P) (db : Band e.θ) : Prop where
  u (x : V 4) : db.u.uncurry x = fderiv ℝ (fun q => (b q).u.uncurry x) p v
  slots (t : ℝ) : db.slots t = fderiv ℝ (fun q => (b q).slots t) p v
  page (x : V 3) : db.page x = fderiv ℝ (fun q => (b q).page x) p v
  source (x : V 4) : db.source.uncurry x =
    fderiv ℝ (fun q => (b q).source.uncurry x) p v
  rem (x : V 4) : (db.drem ((b p).take τ) db.repeats).uncurry x =
    fderiv ℝ (fun q => ((b q).take τ).rem.uncurry x) p v
  env (x : V 4) : (τ.scene.denv (b p).u db.u).uncurry x =
    fderiv ℝ (fun q => (τ.scene.env (b q).u).uncurry x) p v

def Recorded (τ : Take e.θ) (a : Arc e (Band e.θ)) (r : ℝ) : Prop :=
  Ev (∀ p, ‖p‖ < r → ∀ v, Actual τ a.fn p v (a.vel p v))

structure Voices (τ : Take e.θ) (R : ℝ) (a : Arc e (Band e.θ)) (r : ℝ)
    (zone : Hy (P → Set (V 4))) : Prop where
  nil (p : Hy P) (hp : Ev (‖p‖ < r))
    (z : Hy ℂ) (hz : Ev (‖z‖ = 1)) (i : OKey e) (w : Hy ℂ) (hw : ‖w‖ ≲ 1) :
    Band.Follow ((a.fn p).take τ) R (order e.θ) (a.nil p z i w)
      (Band.whirl z (a.nil p z i) w) (zone p)
  twist (p : Hy P) (hp : Ev (‖p‖ < r))
    (z : Hy ℂ) (hz : Ev (‖z‖ = 1)) (i : OKey e) :
    Ev (Band.Twist τ.P z (a.nil p z i))

class VelocityAPI : Prop where
  velocity {e : Cal.Env} {τ : Take e.θ} {R r : ℝ} {a : Arc e (Band e.θ)}
    {z : Hy (Cue e → Set (V 4))}
    (base : τ.Basic) (off : τ.k = 0) (support : 0 < R)
    (c : Cradle τ R a.fn r z)
    (voices : Voices τ R a r z) :
    ∃ v, Recorded τ {a with vel := v} r ∧
      Round τ R {a with vel := v} r (order e.θ) (fun p => z p)

export VelocityAPI (velocity)

end

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Aperture
