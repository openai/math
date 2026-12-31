module

public import OAI.Optimization.Langlands.CellProfit
public import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.LimPD

/-!
Recovery and interval evaluation hypotheses at the regular points of some
limit chart. Weaker than LimAll. Useful after restriction to a face.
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

structure WitnessPost : Prop where
  upper : ∀ X ∈ tests ι, ∀ a, d.reg (q a) →
    ∀ b : ℝ, d.d X (q a) < b →
      ∀ᶠ i in U.f, (c i).reg (a i) → s i * (c i).d X (a i) < b
  intervalRec : ∀ {x y}, d.reg x → d.reg y →
    ∀ (h : x ≤ y),
      ∃ a b, q a = x ∧ q b = y ∧ Got q c d a ∧ Got q c d b ∧
        ∃ h' : ∀ i, a i ≤ b i, ∀ X ∈ tests ι, ∀ t,
          Tendsto (fun i => s i * cellProfit (c i).reg ((c i).d X) (h' i) t)
            U.f (𝓝 (cellProfit d.reg (d.d X) h t))

end OAI.NumberTheory.Langlands.FundamentalCurve.Entangle
