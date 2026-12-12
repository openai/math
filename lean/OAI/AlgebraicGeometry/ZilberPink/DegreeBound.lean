module

public import OAI.AlgebraicGeometry.ZilberPink.Conclusions
public import OAI.AlgebraicGeometry.ZilberPink.Pink

@[expose] public section

namespace OAI.AlgebraicGeometry.ZilberPink
open AG
open OAI.NumberTheory.Transcendence.Analytic

/-- Theorem 1.1. Each mixed Shimura variety and projective immersion admits a
computable bound on the sum of degrees of all optima. -/
def DegreeBound : Prop :=
  ∀ (S : Type) [Var S] (special : Set S → Prop) (cm : Set S),
    Pink.IsMixed S special cm →
      SpecialSpec special ∧
      ∀ {n : ℕ} (j : S → CP (Fin n)), Imm j → RecursiveBound special j

end OAI.AlgebraicGeometry.ZilberPink
