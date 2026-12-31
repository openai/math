module

public import OAI.NumberTheory.Langlands.Calibration.SwayAPI
public import OAI.NumberTheory.Langlands.Law.Main
import OAI.NumberTheory.Langlands.Calibration.Sway
import OAI.NumberTheory.Langlands.Law.CoreClosure
import OAI.NumberTheory.Langlands.Law.EnvelopeClosure
import OAI.NumberTheory.Langlands.Law.JoinClosure
import OAI.NumberTheory.Langlands.Price.DeformationClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Lifting.DeformClosure

/-! Calibration gluing from a seed. -/

namespace OAI.NumberTheory.Langlands.Calibration

open LatticeModifications

public theorem sway_closed {A : Ac.{0}} [Tensor A] [Abel A] [Measured A] [TensorMeasured A]
    [AllLengths A] (join : Law.JoinPrinciple A) : SwayAPI A := by
  have := Price.deformation_closed
  have := Lifting.deformationAPI
  exact Swing.swayAPI join

public theorem sway_seed {A : Ac.{0}} [Tensor A] [Abel A] [Measured A] [TensorMeasured A]
    [QLinear A] [AllLengths A] (s : HasSeed A) : SwayAPI A := by
  exact sway_closed (Law.JoinAPI.join s)

end OAI.NumberTheory.Langlands.Calibration
