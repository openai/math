module

public import OAI.NumberTheory.BirchSwinnertonDyer.CATBasic

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.CAT

/-- Metric inequality from the two shifted rank bounds.
`a b c d` are hubs. -/
def CrossingIneq (X : Type*) [PseudoMetricSpace X] : Prop :=
  ∀ {t u p q : ℝ}, 0 < t → 0 < u → 0 < p → 0 < q →
    2 * (t^2 + u^2) < p^2 + q^2 →
    ∀ x x' y y' a b c d : X,
      t * dist x x' + u * dist y y' ≤
        max (t * (dist x a + dist x' b) + u * (dist y a + dist y' b) + p * dist a b)
            (t * (dist x c + dist x' d) + u * (dist y' c + dist y d) + q * dist c d)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.CAT
