module

public import OAI.NumberTheory.Langlands.ED.Physical.Station
public import OAI.NumberTheory.Langlands.Base.Transport
public import OAI.NumberTheory.Langlands.Base.Good

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ED.Physical

open ArithmeticIntersections
open scoped ComplexConjugate

variable [Division]

def Found (B : Base) : Prop :=
  B.heightScalar.Valid ∧
  ∃ p, IsPhysical B.heightScalar p ∧ Voyager B.heightScalar p

def Available : Prop :=
  ∀ (A : Base) [A.R.Full] [A.R.Trimmed], A.Ordinary →
    ∀ {D}, A.R.SeparatesAbove D →
    (∃ B : Base, B.Valid ∧ Found B ∧
      ∃ m : A.R.Map B.R, m.Strong ∧ A.Preserves B m) ∧
    ∀ {Λ}, A.R.EC Λ → Found A

end OAI.NumberTheory.Langlands.ED.Physical
