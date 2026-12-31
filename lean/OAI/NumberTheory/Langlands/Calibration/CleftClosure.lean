module

public import OAI.NumberTheory.Langlands.Calibration.CleftAPI
public import OAI.NumberTheory.Langlands.Law.Join
import OAI.NumberTheory.Langlands.Calibration.Cleft.Step
import OAI.NumberTheory.Langlands.Law.CoreClosure
import OAI.NumberTheory.Langlands.Law.EnvelopeClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Lifting.DeformClosure

/-! Binary gluing step from joining. -/

namespace OAI.NumberTheory.Langlands.Calibration

open LatticeModifications

public theorem cleftAPI {A : Ac.{0}} [Tensor A] [Abel A] [Measured A] [TensorMeasured A]
    (join : Law.JoinPrinciple A) : CleftAPI A := by
  have := Lifting.deformationAPI
  exact Cleft.api join

end OAI.NumberTheory.Langlands.Calibration
