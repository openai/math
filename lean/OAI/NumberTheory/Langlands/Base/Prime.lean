module

public import OAI.NumberTheory.Langlands.Base.Basic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimePlaces

/-! Prime places. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.Base

/-- Designated rational prime places and canonical specialization. -/
@[instance_reducible] def P (B : Base) : _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimePlaces B.R :=
  { place := B.prime, spec := fun p => (B.prime p).canSpec }

end OAI.NumberTheory.Langlands.Base
