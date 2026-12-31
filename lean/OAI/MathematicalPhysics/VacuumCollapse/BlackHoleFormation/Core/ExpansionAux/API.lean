module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Decay.CoreDecay
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.BulkAPI

/-!
# Solver on the expansion chamber with exponential synchronization

Variant of the auxiliary Einstein solver in the SB library. Here we don't ask
for output of `Gate.Input` (with its slow-growth approximants and attenuation
assumptions to support smooth vacuum passage); we only ask for finite
regularity and solution to the reduced equation near the core. The core damping
certificate (`RobustCore`) is provided as is, instead of assuming collection
to a finite set of rays and transport estimates to ensure such damping.

We can thus solve with inputs uniformly close to the station without requiring
increasing accuracy toward the deep tail. Moreover we show that exponential
synchronization of two inputs on the tail — after a time shift by any number
of periods — implies exponential synchronization of the outputs. This is how
the solver preserves asymptotic echo.

We reuse `Gate.Aux.Site` (ignore `rays`, `src`), `Row` (ignore the budget `δ`),
and `Solver`.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.ExpansionAux

set_option autoImplicit false

noncomputable section

open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix

open SmoothBranching.Gate SmoothBranching.Gate.Auxiliary SmoothBranching.PDE Set Filter
open scoped Matrix Matrix.Norms.Elementwise ContDiff Topology
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed

sb_fix_matrix

local notation "X" => V 4
local notation "M" => Mat 4 4

/-- `k` is the working order for tracking the station, `m` the
additional regularity target; the station needn't be that smooth. -/
structure BaseReady (k m : ℕ) (s : Site) : Prop where
  order : 40 ≤ k
  le : k ≤ m
  period_pos : 0 < s.P
  per : BiPer s.P s.g
  settings_per : BiPer s.P s.S
  cd : ContDiff ℝ (k+6 : ℕ) s.g
  settings_sm : ContDiff ℝ ∞ s.S
  sliced : ∀ x, Sliced (s.g x)
  ramps : Ramps s.P s.K (fun x => (s.g x)⁻¹)
  core : ∀ j ≤ m+4, RobustCore s.P s.K
    (Einstein.metricCoeff ∘ stationSample s.g s.S) j

def Quiet (s : Site) (w : ℝ) : Prop :=
  ∀ x ∈ Metric.thickening w s.K,
    Ein.F s.S (fun y => Real.exp (stationScale y) • s.g y) x = 0

structure BufferClock (s : Site) (b : ℝ) : Prop where
  radius : b ∈ Ioo 0 (1/2)
  temporal : ∀ x, rad (sp x) = b →
    (Cone.ofSlice (s.g x)).temporal (grad (fun y => rad (sp y)) x)

structure Inputs (k : ℕ) (s : Site) (η : ℝ) (p : Row) : Prop where
  smooth : ContDiff ℝ ∞ p.g
  smooth_scale : ContDiff ℝ ∞ p.σ
  smooth_lam : ContDiff ℝ ∞ p.lam
  space : PerOn univ p.g
  space_dσ : PerOn univ p.dσ
  space_lam : PerOn univ p.lam
  symm : ∀ x, (p.g x).IsSymm
  close : ∀ x, jnorm (k+6) (p.g - s.g) x ≤ η
  close_dσ : ∀ x, jnorm (k+6) (p.dσ - grad stationScale) x ≤ η
  close_lam : ∀ x, jnorm (k+6) p.lam x ≤ η

structure ExpansionSuccess (k : ℕ) (s : Site) (w b ε : ℝ) (a : Solver) (p : Row) : Prop where
  good : a.good p
  sliced : ∀ x, Sliced (a.solve p x)
  close : ∀ x, jnorm k (a.solve p - p.g) x ≤ ε
  solves : ∀ x ∈ Metric.thickening (w/2) s.K, p.residual s (a.solve p) x = 0
  buffer {o : ℝ} :
    (∀ x ∈ Metric.thickening w s.K, x 0 < o → rad (sp x) ≤ b → p.residual s p.g x = 0) →
    ∀ x, x 0 < o → rad (sp x) ≤ b → a.solve p x = p.g x

def Sync {E : Type} [SeminormedAddCommGroup E] (T : ℝ) (f g : X → E) : Prop :=
  Decay (comap (fun x => x 0) atBot) (fun x => x 0) (fun x => f x - g (tx T 0 + x))

structure SolverOK (k m : ℕ) (s : Site) (w : ℝ) (a : Solver) : Prop where
  cd {p : Row} : ContDiff ℝ k p.g → ContDiff ℝ k (a.solve p)
  space {p : Row} : PerOn univ p.g → PerOn univ (a.solve p)
  success {b ε} :
    BufferClock s b → 0 < ε → ∃ η > 0, ∀ {p}, Inputs k s η p → ExpansionSuccess k s w b ε a p
  tends {p : ℕ → Row} {q : Row} :
    (∀ i, a.good (p i)) → a.good q →
    TendsCOn k atTop (fun i => (p i).g) q.g univ →
    TendsCOn 1 atTop (fun i => (p i).dσ) q.dσ univ →
    TendsCOn 0 atTop (fun i => (p i).lam) q.lam univ →
    TendsCOn k atTop (fun i => a.solve (p i)) (a.solve q) univ
  sync {p q : Row} {T : ℝ} :
    (∃ n : ℤ, T = n * s.P) → a.good p → a.good q →
    Sync T p.g q.g → Sync T p.dσ q.dσ → Sync T p.lam q.lam →
    Sync T (a.solve p) (a.solve q)
  higher {p : Row} :
    ContDiff ℝ ∞ p.g → ContDiff ℝ ∞ p.σ → ContDiff ℝ ∞ p.lam →
    (∃ C, ∀ x, jnorm (m+6) p.g x ≤ C) →
    (∃ C, ∀ x, jnorm (m+6) p.dσ x ≤ C) →
    (∃ C, ∀ x, jnorm (m+6) p.lam x ≤ C) →
    ContDiff ℝ m (a.solve p)

class SolverAPI : Prop where
  solver {k m s} : BaseReady k m s →
    ∀ᶠ w in 𝓝[>] (0 : ℝ), Quiet s w → ∃ a, SolverOK k m s w a

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.ExpansionAux
