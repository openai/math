module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabPhiEntry
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabSeamDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cx
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Play

open scoped Names

open_stabilization_methods

/-!
# Renderer contract

This is a playback step, with ranks, starting at a rough solution and
approximated equipment. See Hc, Hf and Hg.

We allow finite-dimensional side inputs and outputs (rows), including
rows tested on just twisted linearizations. `Edit` describes the accuracy
required when passing to the approximating settings/output maps; it uses
only low-order gauges `Low`.

The achieved ranks are on **played** variations, as opposed to unrestricted
variations at the rough solution.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching SmoothBranching.Stab

open Branching.EAlg SmoothBranching.EAlg SmoothBranching.Ultra Set Phi
open scoped SmoothBranching.Cx ENat SmoothBranching.FastInstances

local notation "F" => Ground (Ten ℝ)

/-! ## Qualified fields and convergence -/

structure OK (q : Gauge F) (P : ℝ) (u : F) : Prop where
  canon : Canon u
  periodic : Function.Periodic u P
  mem : q.mem u

structure WindOK (q : Gauge F) (P : ℝ) (z : ℂ) (u : Cx F) : Prop where
  canon : ∀ w, Canon (u w)
  twist : u.Twist P z
  mem : q.cx.mem u

section

variable {A B J : Type}
  [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup J] [NormedSpace ℝ J]

structure PairNear (q : Gauge F) (P : ℝ) (x : F × A) (y : Hy (F × A)) : Prop where
  seed : OK q P x.1
  actual : Ev (OK q P y.1)
  field : y.1 - x.1 ≺₀g[q] 1
  aux : ‖y.2 - x.2‖ ≺₀ 1

variable {θ : Turf}

abbrev NearPoint (τ : Take θ) (a : A) :=
  PairNear (Low θ θ.xhi univ) τ.P (τ.u, a)

structure WindNear (q : Set ℝ → Gauge F) (P : ℝ) (z : ℂ) (z' : Hy ℂ)
    (x : Cx F × Cx A) (y : Hy (Cx F × Cx A)) : Prop where
  seed : WindOK (q univ) P z x.1
  actual : Ev (WindOK (q univ) P z' y.1)
  size : y.1 ≲g[(q univ).cx] 1
  field (a b : ℝ) (h : a < b) : y.1 - x.1 ≺₀g[(q (Icc a b)).cx] 1
  aux : ‖y.2 - x.2‖ ≺₀ 1

/-! ## Side conditions -/

variable (A B J)

/-- Linear row tests. We use different sets of rows for periodic and genuinely
twisted directions. At the seed, the genuinely twisted tests will be run even
at 1 (limit of twists). -/
structure Rows where
  periodic : F × A →ₗ[ℝ] B
  circle : ℂ → (Cx F × Cx A) →ₗ[ℝ] Cx J

structure Cut where
  setup : Ha.Setup
  output : F × A → B
  rows : F × A → Rows A B J

variable {A B J}

structure Edit (τ : Take θ) (a : A) (D : Rows A B J) (σ : Hy (Cut A B J)) : Prop where
  zero : ‖σ.output (τ.u, a)‖ ≺₀ 1
  secant {y y' : Hy (F × A)} {v : F × A} {δ : Hy ℝ} :
    NearPoint τ a y → NearPoint τ a y' → Ev (0 < δ) → δ ≺₀ 1 →
    PairNear (Low θ θ.xlo univ) τ.P v (δ⁻¹ • (y - y')) →
    ‖δ⁻¹ • (σ.output y - σ.output y') - D.periodic v‖ ≺₀ 1
  periodic {y : Hy (F × A)} {v : F × A} {v' : Hy (F × A)} :
    NearPoint τ a y → PairNear (Low θ θ.xlo univ) τ.P v v' →
    ‖(σ.rows y).periodic v' - D.periodic v‖ ≺₀ 1
  circle {y : Hy (F × A)} {z : ℂ} {z' : Hy ℂ} {v : Cx F × Cx A}
      {v' : Hy (Cx F × Cx A)} :
    ‖z‖ = 1 → Ev (‖z'‖ = 1 ∧ z' ≠ 1) → ‖z' - z‖ ≺₀ 1 →
    NearPoint τ a y → WindNear (Low θ θ.xlo) τ.P z z' v v' →
    ‖(σ.rows y).circle z' v' - D.circle z v‖ ≺₀ 1

/-! ## Rough seed hypotheses -/

def LinearWave (τ : Take θ) (u f : F) : Prop :=
  ∀ t, EqOn (τ.dF u t) (f t) Ha.ki

structure Exposed (τ : Take θ) (D : Rows A B J) : Prop where
  force {z : ℂ} (hz : ‖z‖ = 1) {f : Cx F}
      (hf : WindOK (Ground.Iso (θ.pct 88) univ) τ.P z f) :
    ∃ v : Cx F, WindOK (Ground.Iso (θ.pct 74) univ) τ.P z v ∧
      ∀ w, LinearWave τ (v w) (f w)
  periodic (b : B) (r : Frame.Rates) :
    ∃ (v : F) (c : A), OK (Ground.Iso (θ.pct 74) univ) τ.P v ∧
      LinearWave τ v 0 ∧ D.periodic (v, c) = b ∧ τ.signal v = r
  circle {z : ℂ} (hz : ‖z‖ = 1) (j : Cx J) :
    ∃ (v : Cx F) (c : Cx A), WindOK (Ground.Iso (θ.pct 74) univ) τ.P z v ∧
      (∀ w, LinearWave τ (v w) 0) ∧ D.circle z (v, c) = j

variable [Cusp.Engine] [Gear.Climate]

structure Seed (r : Gear.Rack) (τ : Take θ) : Prop where
  live : τ.Live (θ.pct 90)
  iso : (Ground.Iso (θ.pct 90) univ).mem τ.u
  eqn (t : ℝ) : EqOn (τ.F t) 0 Ha.ki
  mellow : τ.Mellow r

structure Upgrade (r : Gear.Rack) (τ : Take θ) (a : A) (σ : Hy (Cut A B J)) : Prop where
  setup : Ev (σ.setup.RightI ⊤ τ.P)
  approx : Ha.Setup.Approx (θ.pct 90) τ.setup σ.setup
  detune {y : Hy (F × A)} :
    NearPoint τ a y → Ev (σ.output y = 0) → Ev (∀ n ∈ r.nodes, r.detune (Ha.met y.1) n = 0)

/-! ## Output -/

variable [Tracks]

def voice : Cx (Song θ) →ₗ[ℂ] Cx F :=
  Cx.map (Body.u.comp Song.body)

structure Plays (σ : Cut A B J) (s : Take θ) (a : A) : Prop where
  tape : Page.Built θ s.tape
  on : s.On
  output : σ.output (s.u, a) = 0
  circle : s.Circle
  periodicRank (b : B) :
    ∃ (p : Page) (g : Song θ) (c : A), Page.Built θ p ∧ s.Loop p g ∧
      (σ.rows (s.u, a)).periodic (g.u, c) = b
  circleRank {z : ℂ} (hz : ‖z‖ = 1) (h : z ≠ 1) (j : Cx J) :
    ∃ (p : Cx Page) (g : Cx (Song θ)) (c : Cx A), (∀ w, Page.Built θ (p w)) ∧
      s.Wind z p g ∧ (σ.rows (s.u, a)).circle z (voice g, c) = j

structure Result (τ : Take θ) (a : A) (σ : Hy (Cut A B J))
    (s : Hy (Take θ)) (c : Hy A) : Prop where
  period : Ev (s.P = τ.P)
  scene : Ev (s.scene = σ.setup.shrink)
  damp : Ev (s.damp = τ.damp)
  freq : Ev (s.k = τ.k)
  cut : Ev (s.cut = τ.cut)
  rates : Ev (s.rates = τ.rates)
  near : NearPoint τ a (s.u, c)
  slots : s.slots - τ.slots ≺₀g[Gauge.ofNorm.cube (θ.xt / 50) univ] 1
  plays : Ev (Plays σ s c)

end

/-- The playback step. -/
class RenderAPI [Cusp.Engine] [Gear.Climate] [Tracks] : Prop where
  render {A B J : Type}
      [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
      [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
      [NormedAddCommGroup J] [NormedSpace ℝ J] [FiniteDimensional ℝ J]
      {θ : Turf} {r : Gear.Rack} {τ : Take θ} {D : Rows A B J} {a : A}
      {σ : Hy (Cut A B J)} :
    Seed r τ → Exposed τ D → Upgrade r τ a σ → Edit τ a D σ →
    ∃ (s : Hy (Take θ)) (c : Hy A), Result τ a σ s c ∧ Ev (s.Mellow r)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Play
