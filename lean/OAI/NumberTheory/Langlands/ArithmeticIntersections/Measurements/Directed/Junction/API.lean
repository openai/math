module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Junction.Source
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing.Duel

/-!
# Interface theorem for directed junctions in arithmetic bundles
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Junction

open Arith

/-- Clock-level directed junction theorem. -/
def DuelTheorem : Prop :=
  ∀ (R : Arith) [Compatible R] (_ : R.Place)
      (C : Tensor.OnStamp (Tensor.stamp R.B)) (k : Kit C.cat)
      {I : Type} (t : Timer I) (o : Observation I C.cat),
    Source R C k o → o.Law t k → Pricing.HasDuels t k o

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Junction
