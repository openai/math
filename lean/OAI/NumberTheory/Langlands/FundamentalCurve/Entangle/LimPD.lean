module

public import OAI.NumberTheory.Langlands.RankLimit.Relaxes.Relax
public import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.Chart

/-!
Rank ultralimit of a varying chart: the simultaneous recovery relation.
-/

@[expose] public section

noncomputable section
universe u v w

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Entangle

open Filter Topology
open scoped ENNReal Matrix.Norms.Elementwise

variable {I : Type u} {U : UFrame I}
  {L : I → Type v} [∀ i, CompleteLattice (L i)] [∀ i, Ranked (L i)]
  {M : Type w} [CompleteLattice M] [Ranked M]
  {s : I → ℝ}
  {ι : Type} [Fintype ι]

variable (q : RankLimit U L s M) (c : ∀ i, Chart (L i) ι) (d : Chart M ι)

open Classical in
def Chart.extD (c : Chart M ι) (X : Test ι) (x : M) : EReal :=
  if c.reg x then ↑(c.d X x) else ⊥

/-- A regular sequence attaining its simultaneous degrees. -/
structure Got (x : ∀ i, L i) : Prop where
  regular : ∀ᶠ i in U.f, (c i).reg (x i)
  reg : d.reg (q x)
  tendsto : ∀ X, Tendsto (fun i => s i * (c i).d X (x i)) U.f (𝓝 (d.d X (q x)))

/-- Pointwise relaxation at *interior* tests. -/
structure LimPD : Prop where
  relax : ∀ X ∈ interior (tests ι), q.Relaxes (fun i => (c i).extD X) (d.extD X)

end OAI.NumberTheory.Langlands.FundamentalCurve.Entangle
