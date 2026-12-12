module

public import OAI.NumberTheory.ABC.Vanishing.Statement

@[expose] public section

namespace OAI.NumberTheory.ABC.Effective.Line

open ABC.Witt ABC.Vanishing Filter

def Nonvanishing : Prop :=
  ∀ {ε : ℝ} {s T : ℕ} [NeZero s], 0 < ε → ε ≤ 1/100 →
    40 ≤ ε * Real.log s → 2 ≤ s → s^6 + 2 ≤ T →
    ∀ᶠ p : ℕ in atTop,
      ∀ [Fact p.Prime] {K : Type} [Field K] [CharP K p] [PerfectRing K p]
        (c : Fin 3 → Matrix (Fin 2) (Fin 2) (Witt.W p s K)),
        (∀ i, ∃ d : Matrix (Fin 2) (Fin 2) (Witt.W p s K), c i * d = 1) →
        ∀ x y : Witt.W p s K, W.base y ≠ 0 →
        (∀ i, W.base (c i 0 1) - W.base x / W.base y * W.base (c i 1 1) ≠ 0) →
        ∃ f, TargetGood ε (T * (p:ℝ)^(s-1)) c f ∧ waeval ![x,y] f ≠ 0

end OAI.NumberTheory.ABC.Effective.Line
