module

public import OAI.NumberTheory.Langlands.Calibration.VibratoAPI
public import OAI.NumberTheory.Langlands.Law.Join
import OAI.NumberTheory.Langlands.Calibration.Vibrato.Induction
import OAI.NumberTheory.Langlands.Law.CoreClosure
import OAI.NumberTheory.Langlands.Law.EnvelopeClosure
import OAI.NumberTheory.Langlands.Price.DeformationClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Lifting.DeformClosure
import OAI.NumberTheory.Langlands.Calibration.Local
import OAI.NumberTheory.Langlands.Calibration.CleftClosure

/-! Vibrato criterion from joining. -/

namespace OAI.NumberTheory.Langlands.Calibration

open LatticeModifications

public theorem vibratoAPI {A : Ac.{0}} [Tensor A] [Abel A] [Measured A] [TensorMeasured A]
    [AllLengths A] (join : Law.JoinPrinciple A) : VibratoAPI A := by
  have := Price.deformation_closed
  have := Lifting.deformationAPI
  have := localAPI join
  have := cleftAPI join
  exact Vibrato.api join

end OAI.NumberTheory.Langlands.Calibration
