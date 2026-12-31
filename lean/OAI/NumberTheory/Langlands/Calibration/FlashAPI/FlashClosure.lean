module

public import OAI.NumberTheory.Langlands.Calibration.FlashAPI
public import OAI.NumberTheory.Langlands.Law.Main
import OAI.NumberTheory.Langlands.Calibration.Flash
import OAI.NumberTheory.Langlands.Law.CoreClosure
import OAI.NumberTheory.Langlands.Law.EnvelopeClosure
import OAI.NumberTheory.Langlands.Law.JoinClosure
import OAI.NumberTheory.Langlands.Price.DeformationClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Lifting.DeformClosure
import OAI.NumberTheory.Langlands.BUP.UltraClosure

namespace OAI.NumberTheory.Langlands.Calibration

open LatticeModifications

public theorem FlashAPI.proved {A : Ac.{0}} [Tensor A] [Abel A] [Measured A] [TensorMeasured A]
    [AllLengths A] (join : Law.JoinPrinciple A) : FlashAPI A := by
  have := BUP.law_closed
  have := Price.deformation_closed
  have := Lifting.deformationAPI
  exact flashAPI join

public theorem FlashAPI.seed {A : Ac.{0}} [Tensor A] [Abel A] [Measured A] [TensorMeasured A]
    [QLinear A] [AllLengths A] (s : HasSeed A) : FlashAPI A := by
  exact FlashAPI.proved (Law.JoinAPI.join s)

end OAI.NumberTheory.Langlands.Calibration
