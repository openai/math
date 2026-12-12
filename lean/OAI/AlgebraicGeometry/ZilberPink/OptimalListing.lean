module

public import OAI.AlgebraicGeometry.ZilberPink.Conclusions
public import OAI.AlgebraicGeometry.ZilberPink.Canonical

@[expose] public section

namespace OAI.AlgebraicGeometry.ZilberPink
open AG
open OAI.NumberTheory.Transcendence.Analytic

/-- Theorem 1.2. At a fixed immersion over the algebraic numbers, a single
computable function lists the optima, their defects and their special closures. -/
def OptimalListing : Prop :=
  ∀ (S : Type) [Var S] [QForm S] [ConnectedSpace S] (special : Set S → Prop),
    Pink.IsCanonical S special →
      SpecialSpec special ∧
      ∀ {n : ℕ} (j : S → CP (Fin n)), Imm j → QMorph j → Algorithm special j

end OAI.AlgebraicGeometry.ZilberPink
