module

public import OAI.NumberTheory.Langlands.ED.Physical.Voyager
public import OAI.NumberTheory.Langlands.LevelHeight
public import OAI.NumberTheory.Langlands.Valid

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ED.Physical

open ArithmeticIntersections
open scoped ComplexConjugate



def Stations [Division] : Prop :=
  ∀ (B : Base) [B.Valid],
    ∃ t : Tests B.R, IsPhysical B.heightScalar t ∧ Voyager B.heightScalar t

end OAI.NumberTheory.Langlands.ED.Physical
