module

public import OAI.Optimization.Langlands.CellProfit
public import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.LimPD
public import OAI.NumberTheory.Langlands.CutTilt

/-!
Properties obtained from a rank limit of charts, under bounded energy.
-/

public section
universe u v w

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Entangle

open Optimization.Langlands

open Filter Topology
open scoped ENNReal Matrix.Norms.Elementwise

variable {I : Type u} {U : UFrame I}
  {L : I → Type v} [∀ i, CompleteLattice (L i)] [∀ i, Ranked (L i)]
  {M : Type w} [CompleteLattice M] [Ranked M]
  {s : I → ℝ}
  {ι : Type} [Fintype ι]

variable (q : RankLimit U L s M) (c : ∀ i, Chart (L i) ι) (d : Chart M ι)

/-- Pointwise relaxation at PD, including further properties even at
singular tests. At those tests the scalar relaxation may have larger domain
than the interior tests, so it is *not* required to be bottom outside
`d.reg`. Payoffs are still computed on the interior domain. -/
structure LimAll : Prop extends LimPD q c d where
  closed : d.Closed
  attain : ∀ x, d.reg x → ∃ a, q a = x ∧ Got q c d a
  bot : Got q c d ⊥
  top : Got q c d ⊤
  /-- The scalar relaxation cannot improve the degree at a regular cut,
  even at a singular test. -/
  upper : ∀ X ∈ tests ι, ∀ a, d.reg (q a) →
    ∀ b : ℝ, d.d X (q a) < b →
      ∀ᶠ i in U.f, (c i).reg (a i) → s i * (c i).d X (a i) < b
  /-- Global profit convergence at every test. -/
  call : ∀ X ∈ tests ι, ∀ t,
    Tendsto (fun i => s i * rawProfit (c i).reg ((c i).d X) t)
      U.f (𝓝 (rawProfit d.reg (d.d X) t))
  /-- Any fixed list of regular limit charges (without recovery conditions
  on their representatives). -/
  charge : ∀ X ∈ tests ι, ∀ J : CutTilt (∀ i, L i),
    J.Uses (fun a => d.reg (q a)) → ∀ t,
    Tendsto (fun i => s i * rawProfit (c i).reg
        ((c i).d X + (J.refMap (fun x => x i)).bonus) t)
      U.f (𝓝 (rawProfit d.reg (d.d X + (J.refMap q).bonus) t))
  /-- Interval profit convergence, on recovering endpoints, at all tests. -/
  interval : ∀ X ∈ tests ι, ∀ {a b : ∀ i, L i}, Got q c d a → Got q c d b →
    ∀ (h : ∀ i, a i ≤ b i) (h' : q a ≤ q b) (t : ℝ),
      Tendsto (fun i => s i * cellProfit (c i).reg ((c i).d X) (h i) t)
        U.f (𝓝 (cellProfit d.reg (d.d X) h' t))

end OAI.NumberTheory.Langlands.FundamentalCurve.Entangle
