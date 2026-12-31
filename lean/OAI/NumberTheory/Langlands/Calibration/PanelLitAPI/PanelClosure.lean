module

public import OAI.NumberTheory.Langlands.Calibration.PanelLitAPI.PanelAPI
public import OAI.NumberTheory.Langlands.Law.Main
import OAI.NumberTheory.Langlands.Calibration.Panel
import OAI.NumberTheory.Langlands.Calibration.LocalClosure
import OAI.NumberTheory.Langlands.Calibration.Hinged
import OAI.NumberTheory.Langlands.Law.CoreClosure
import OAI.NumberTheory.Langlands.Law.EnvelopeClosure
import OAI.NumberTheory.Langlands.Law.JoinClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Lifting.DeformClosure
import OAI.NumberTheory.Langlands.Price.BrodyProof
import OAI.NumberTheory.Langlands.Price.RelationClosure
import OAI.NumberTheory.Langlands.Probe.Closure

/-! Panel closure. -/

namespace OAI.NumberTheory.Langlands.Calibration

open LatticeModifications

public theorem PanelLitAPI.proved {A : Ac.{0}} [Tensor A] [Abel A] [Measured A] [TensorMeasured A]
    [AllLengths A] (join : Law.JoinPrinciple A) : PanelLitAPI A := by
  have := Price.relationAPI_closed
  have := hingeAPI
  have := local_closed join
  have := Lifting.deformationAPI
  have := Price.brody_closed
  exact panelLitAPI join

public theorem PanelLitAPI.seed {A : Ac.{0}} [Tensor A] [Abel A] [Measured A] [TensorMeasured A]
    [QLinear A] [AllLengths A] (s : HasSeed A) : PanelLitAPI A := by
  exact PanelLitAPI.proved (Law.JoinAPI.join s)

end OAI.NumberTheory.Langlands.Calibration
