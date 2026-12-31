module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.AccoladeLaw
public import OAI.NumberTheory.Langlands.Law.Join

import OAI.NumberTheory.Langlands.LatticeModifications.MileageClosure
import OAI.NumberTheory.Langlands.LatticeModifications.TackPackFabric
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Plaudits
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.CurtainClosure
import OAI.NumberTheory.Langlands.Law.CoreClosure
import OAI.NumberTheory.Langlands.ArithmeticShtukas.MotionKitClosure

/-!
# Payroll accolades
-/

public section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas
open LatticeModifications Emission Lab

attribute [local instance]
  bareDepotLaw motionKit

set_option backward.isDefEq.lazyProjDelta false in
theorem AccoladeLaw.proved {N : Ac.{0}} [Tensor N] [Abel N] [Measured N]
    [TensorMeasured N] [AllLengths N]
    (join : Law.JoinPrinciple N) : AccoladeLaw N := by
  have := CurtainLaw.proved join
  obtain ⟨_,_⟩ := haveMileage join
  have : Fabric N := cloth
  exact accoladeLaw N

end OAI.NumberTheory.Langlands.ArithmeticShtukas
