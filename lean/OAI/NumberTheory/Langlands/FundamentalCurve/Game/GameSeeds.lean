module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Game.SeedClock

/-!
# Clock supply API
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Game

variable {G : Ground} {A : Arena G} {k : Type} [Field k]

local notation "OneCtx" => Context.free G.Z 1

/-- For any choice of pairwise comaximal gates in the unary chart there
is a seed clock, packing beyond one row uniformly through the game. -/
def Seeds (g : Game G k) (s : Scores A g.R) : Prop :=
  ∀ (r : ℕ → g.Chart OneCtx), (∀ p q, p ≠ q → ∃ u v, r p*u+r q*v = 1) →
    ∃ C : (g.stage OneCtx).ClockSeed, C.clock.r = r ∧ g.Packs s C

end OAI.NumberTheory.Langlands.FundamentalCurve.Game
