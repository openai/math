module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Igniter
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve.Auric.Inertial.Lead
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve.Auric.Inertial.Pogo
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve.Bronze

/-! # Reactor fields -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve

open LatticeModifications Emission Reservoir _root_.CategoryTheory
open scoped Water CloudYears
variable [WaterLaw] {K : Ac.{0}} [Tensor K] {ι : Type} {S : Theme ι}
  {A : ι → Cloud} [∀ i, QLinear (A i).C] {U : UFrame ι}

open Mountain

namespace Auric.Inertial

variable {x : Auric K S A U} (X : x.Inertial)

def Spun : Prop :=
  ∀ w r, 0 < r → ∃ a, X.Whirls X (X.ribbon w a) r ∧
    Scalary (heights (x.dial w)) (X.ribbon w a).h r

end Auric.Inertial

namespace Bronze

variable [Probe.PricingAPI] {M : Type} (b : Bronze K S A U M)

def Reactor : Prop :=
  ∀ (X : b.X.Inertial) (Y : b.Y.Inertial),
    X.fee = b.feeX → Y.fee = b.feeY → X.Spun → Y.Spun →
      X.LeadsOften Y b.o.d b.r

end Bronze
