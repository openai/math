module

public import OAI.NumberTheory.ABC.Obstruction
public import OAI.NumberTheory.ABC.Cost.Data

/-!
# Assembly specification

End result of §8: probes and certificates give transport data at any
required height relative to log dimensions. Compare Proposition
'Assembly'.
-/

@[expose] public section

namespace OAI.NumberTheory.ABC.Assembly

/-- Probes with polynomial certificates give transport data. -/
def Spec : Prop :=
  ∀ (σ : Scale) (seed : Seed σ) (K : Type) [Field K] [NumberField K],
    seed.GivesProbes K → ∀ h₀ : ℝ, ∃ d : Cost.Data K σ, (∀ i, d.Wins i) ∧ d.Tall h₀ ∧ d.Decodable

end OAI.NumberTheory.ABC.Assembly
