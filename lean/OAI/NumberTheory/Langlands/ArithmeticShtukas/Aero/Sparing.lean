module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero.ClaimThrifty.Savers
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero.Frugal
import OAI.NumberTheory.Langlands.ArithmeticShtukas.MotionKitClosure
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Estate.MotionEndClosure

/-!
# Claim thrift via the motion law

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero

open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup Couture _root_.Filter _root_.Topology

variable {F : Type} [Field F] [NumberField F] {g : Config F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [Serre.Available.{0}] [Brew] [Blend] [VelocityKit.{0}] [Reamp.{0}]

set_option backward.isDefEq.lazyProjDelta false

theorem claim_thrift (W : Hanger g) [HasDonors g W.T.K] :
    ClaimThrifty W := by
  let := motionKit
  exact claim_proof (fun e => e.motionLaw.toPayrollLaw)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero
