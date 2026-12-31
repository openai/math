module

public import OAI.NumberTheory.Langlands.Law.InkAPI
public import OAI.NumberTheory.Langlands.ActionA.Internal
public import OAI.NumberTheory.Langlands.ActionA.ModuleRestrict

/-! # Benches admissible over a smaller coefficient system -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.RC

open scoped Ac
open Law

variable {A K : Ac.{0}}
  [Tensor K] [Abel K] [Measured K] [Tensor A] [Abel A] [Measured A]

def Admits (j : TFun A K) (b : Bench K) : Prop :=
  (b.S.restrict j).IsRealizable

end OAI.NumberTheory.Langlands.ArithmeticShtukas.RC
