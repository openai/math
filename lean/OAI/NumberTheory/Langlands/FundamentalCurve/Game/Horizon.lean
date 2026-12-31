module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Game.Graph
public import OAI.NumberTheory.Langlands.FundamentalCurve.Far

/-! Horizon criterion at game level. -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Game

open Context

variable {G : Ground} [G.Places] {k : Type} [Field k] (g : Game G k)

/-- The horizon criterion `fc:binary:horizon` for observables. -/
structure Horizon (γ : Ultrafilter G.Far) : Prop where
  criterion {p} (x : g.Chart (two G.Z p)) {F : Pattern G.Z}
    (h : F.IsCutoff) :
    G.Tests g.depth F (g.op₂ x) ↔
      ∀ a, (F a : EReal) ≤ Ground.farOrder γ g.depth (g.op₂ x) a

/-- The horizon criterion is available above any eligible prime ultrafilter. -/
def HasHorizon : Prop :=
  ∀ β, GoodBeta β → ∃ γ : Ultrafilter G.Far, γ.map Ground.Far.prime = β ∧ g.Horizon γ

end OAI.NumberTheory.Langlands.FundamentalCurve.Game
