module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Equations
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Pull
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinCoeff

/-!
# Hypotheses of the local periodic theory

An augmented play at a periodic solution is a `Host` when the domain
has admissible regularity and is outflow (with margins described below),
the transport test holds at sufficiently high levels and the starting
seam state is at least at the first tested level. We also require settings
and rate hypotheses.

Rates are constant and may be either fixed or permitted to vary; the
default case here fixes rates. To tune them one checks that outflow is
still robust in this larger class (`CanTune`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug

set_option autoImplicit false
@[expose] public section
noncomputable section

open Set Filter Topology
open Source (Config)

variable {c : Config}

/-- Invariant working range. -/
def Working (c : Config) (k : ℕ) := c.r + 1 ≤ k ∧ k ≤ workHi c

/-- Local barrier, differential positive on future timelike vectors. -/
def Barrier (D : Set (X 4)) (g : Mat 4) (x : X 4) : Prop :=
  ∃ f : X 4 → ℝ, DifferentiableAt ℝ f x ∧
    (∀ᶠ y in 𝓝[D] x, f y ≤ f x) ∧
    ∀ v, Timelike g dtCov v → 0 < fderiv ℝ f x v

namespace Play

variable (p : Play c)

/-- Constraint on nearby rates. -/
def RateOK (move : Bool) (v : Cyl.Rates) : Prop := move = false → v = p.rates

/-- Outflow-barrier requirement at a single time. Test on a configuration by
comparing spatial jets on one aligned slice only. That configuration is
aligned by imposing precisely the spatial frame velocity equation.
The form here is equally usable for fully periodic, shifted, tiled and
frozen configurations. -/
def Guard (move : Bool) (δ : ℝ) : Prop :=
  ∀ (t : ℝ) (q : Play c), q.D = p.D → p.RateOK move q.rates →
    q.Ok {t} → q.Reg {t} c.W q.path →
    HasDerivAt q.pose (q.velocity t).pose t →
    (∀ w : List (Fin 3), w.length ≤ c.N + 20 → ∀ y ∈ p.slice t,
      ‖pds w (q.aligned ∘ X.cons t) y - pds w (p.aligned ∘ X.cons t) y‖ < δ) →
    ∀ x ∈ frontier p.D, x 0 = t → Barrier p.D (q.aligned x) x

def Out (move : Bool) := ∃ δ > 0, p.Guard move δ

abbrev CanTune := p.Out true

/-- Lab linearized local equation (feedback readings not differentiated). -/
def eqn := p.frozen.eWave p.g

/-- Same equation after composing unknowns with the alignment chart. -/
def alignedEqn := p.eqn.align p.phi

end Play

open scoped Matrix.Norms.Elementwise

/-- Phase ray staying in a moving domain for the indicated time. -/
def Stays (D : Set (X 4)) (Q : X 4 → Wave.WP) (a b : ℝ) (e : Bool) (z : Ray.Phase 3) : Prop :=
  z.2 ≠ 0 ∧ Ode.Flows (fun r => Ray.hamil (Wave.ham Q e r)) a b z ∧
    ∀ t ∈ Icc a b, Ray.event t (Wave.traj Q e a t z) ∈ D

/-- Asymptotic transport test. -/
def Decay {ι : Type} [Fintype ι] [DecidableEq ι]
    (D : Set (X 4)) (L : ℝ) (Q : Wave.LinearEq ι) (k : ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ e z, Stays D Q.prin 0 (n*L) e z →
    ‖Wave.weightedTransport Q e k 0 (n*L) z‖ ≤ ε

namespace Play

variable (p : Play c)

/-- Transport test for a host, in aligned coordinates. -/
def Damped : Prop :=
  ∀ k : ℕ, c.r + 1 ≤ k → k ≤ high c → Decay p.D p.L p.alignedEqn k

/-- Hypotheses of the periodic estimates. -/
structure Host : Prop where
  stage : p.Valid
  settings : p.Settings
  feed : p.feed.Good c
  solves : p.Solves
  data : p.HasData (c.r + 1) 0
  out : p.Out false
  damped : p.Damped

end Play

/-- Permitted infinitesimal variation of the rates. -/
def Feed.Allowed {E : Type} [Zero E] (move : Bool) (u : Feed E) :=
  move = false → u.speed = 0

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug
