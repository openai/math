module

public import OAI.NumberTheory.Langlands.Calibration.DyeAPI
public import OAI.NumberTheory.Langlands.Law.Main
import OAI.NumberTheory.Langlands.Calibration.Dye
import OAI.NumberTheory.Langlands.Law.CoreClosure
import OAI.NumberTheory.Langlands.Law.EnvelopeClosure
import OAI.NumberTheory.Langlands.Law.JoinClosure
import OAI.NumberTheory.Langlands.Price.DeformationClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Lifting.DeformClosure
import OAI.NumberTheory.Langlands.BUP.UltraClosure

namespace OAI.NumberTheory.Langlands.Calibration

open LatticeModifications

public theorem DyeAPI.proved {A : Ac.{0}} [Tensor A] [Abel A] [Measured A] [TensorMeasured A]
    [AllLengths A] (join : Law.JoinPrinciple A) : DyeAPI A := by
  have := BUP.law_closed
  have := Price.deformation_closed
  have := Lifting.deformationAPI
  exact dyeAPI join

public theorem DyeAPI.seed {A : Ac.{0}} [Tensor A] [Abel A] [Measured A] [TensorMeasured A]
    [QLinear A] [AllLengths A] (s : HasSeed A) : DyeAPI A := by
  exact DyeAPI.proved (Law.JoinAPI.join s)

end OAI.NumberTheory.Langlands.Calibration
