module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing.Duel
public import OAI.NumberTheory.Langlands.AbelLength

/-!
# Duels for unsliced tensor categories
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Junction

open scoped Ac

/-- If the kit treats every arrow as free, bounds objects trivially,
and rank is a length: synchronization without slope slicing. -/
def PlainTheorem : Prop :=
  ∀ (C : Ac.{0}) [Tensor C] [Abel C] [Measured C] (k : Kit C)
      {I : Type} (t : Timer I) (o : Observation I C),
    (∀ X, k.rank X = len C X) → (∀ X, k.fits X 0) →
    (∀ {X Y} (f : Mor X Y), k.Free f) →
    o.Law t k → Pricing.HasDuels t k o

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Junction
