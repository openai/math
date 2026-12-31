module

public import OAI.NumberTheory.Langlands.FundamentalCurve.PairingUniform
public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Stage.ClockSeed.ClockCore

/-!
# Seed clock property on the game

The mask packs beyond one exceptional row after any record. We use this
for descent of clocks and in pricing.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Game

open Forms CategoryTheory

variable {k : Type} [Field k] {G : Ground} {A : Arena G}
local notation "Unary" => Context.free G.Z 1

/-- Packing property of unary seed clock in all contexts. -/
def Packs (g : Game G k) (s : Scores A g.R) (C : (g.stage Unary).ClockSeed) : Prop :=
  ∀ {c : Context G.Z} (u : c ⟶ Unary) (r : g.Plan u)
      (I : Finset g.pool.I), r C.row ∉ I →
    ∀ (f : ℕ → g.Chart c) (cost : ℕ → ℝ),
      (∀ i, f i ∈ (g.stage c).word I) → (∀ i, 1 ≤ cost i) →
      g.Uniform s c f cost → (C.atRecord (g.subst u) r).mask.Packs f cost

end OAI.NumberTheory.Langlands.FundamentalCurve.Game
