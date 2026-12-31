module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimePlaces.PlacesValid
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimeMotion
public import OAI.NumberTheory.Langlands.IsSparse.SparseDefs

/-! Prime motion validity (horizon condition separate). -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimeMotion

variable {R : Arith} {P : PrimePlaces R} {G : Type} [MeasurableSpace G] [TopologicalSpace G]

structure Valid (m : PrimeMotion P G) : Prop where
  places : P.ValidOn m.retained
  sparse : IsSparse m.retainedᶜ
  continuous {p} : p ∈ m.retained → Continuous (m.h p)
  measurable (p) : Measurable (m.h p)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimeMotion
