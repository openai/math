module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.RAIN.Stage
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Salon.Study

/-!
# Vertical Jensen inequality

For the usual local measurement
setting (with its literal realization), a component price with varying
scores and vertical full-request signals, at any number of sites.
`Show` specifies the kit ingredients, cash (surroundings), variations.
Conclusion: price on sufficiently accurate approximants is well defined,
locally constant and satisfies comparison if locally bounded above.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.RAIN

open Oscillator OC Literal Vertical Filter

/-- Statement corresponding to measurements:J:main. -/
def JensenClaim : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {N L H T : Type} [Nontrivial N]
    (c : LocalScene p N) {I},
    Bridge c.D c.budget I c.reader → Compatible c.D.toPrice c.good c.budget I →
    ∀ [Finite L] [Finite H] [Finite T] (sh : Show c L H T),
      (∀ u s, (sh.kit u s).Good ∧ (sh.stamp s).Legal (sh.kit u s).osc) ∧
      Salon.Vertical sh.pay

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.RAIN
