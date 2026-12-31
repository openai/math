module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Persistence.Horizon
public import OAI.NumberTheory.Langlands.Base.Sector

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Persistence.Horizon

open Arith EN

variable {K : LabelKit} {B : Base} [HaveSys] {F : Regs K.groupoid B.R}
    {p : Nat.Primes} (D : Horizon (B.prime p) F)

/-- Pasting on sectors for regular states. -/
def Paste : Prop :=
  ∀ (L : LField) {A} (x : FinPlace L → State D.loc A), (∀ v, D.reg (x v)) →
    ∃ y, D.reg y ∧ ∀ ω, D.eval ω y = D.eval ω (x (B.sector p ω L))

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Persistence.Horizon

