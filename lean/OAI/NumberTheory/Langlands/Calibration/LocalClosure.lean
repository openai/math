module

public import OAI.NumberTheory.Langlands.Calibration.API
public import OAI.NumberTheory.Langlands.Law.Main
import OAI.NumberTheory.Langlands.Calibration.Local
import OAI.NumberTheory.Langlands.Law.CoreClosure
import OAI.NumberTheory.Langlands.Law.EnvelopeClosure
import OAI.NumberTheory.Langlands.Law.JoinClosure
import OAI.NumberTheory.Langlands.Price.DeformationClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Lifting.DeformClosure

/-! Local calibration from a seed. -/

namespace OAI.NumberTheory.Langlands.Calibration

open LatticeModifications

public theorem local_closed {A : Ac.{0}} [Tensor A] [Abel A] [Measured A] [TensorMeasured A]
    [AllLengths A] (join : Law.JoinPrinciple A) : LocalAPI A := by
  have := Price.deformation_closed
  have := Lifting.deformationAPI
  exact localAPI join

public theorem local_seed {A : Ac.{0}} [Tensor A] [Abel A] [Measured A] [TensorMeasured A]
    [QLinear A] [AllLengths A] (s : HasSeed A) : LocalAPI A := by
  exact local_closed (Law.JoinAPI.join s)

end OAI.NumberTheory.Langlands.Calibration
