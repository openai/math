module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EC
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.NeutralCat
public import OAI.NumberTheory.Langlands.TensorBattery
public import Mathlib.Order.Filter.CardinalInter

/-!
# Large battery
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac


open Filter

class LargeBatteryAPI : Prop where
  cardinal {R : Arith} [NeutralTensor R] {Λ : Cardinal.{0}} :
    R.EC Λ → CardinalInterFilter (batteryFilter (len R.N)) Λ.ord.cof

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
