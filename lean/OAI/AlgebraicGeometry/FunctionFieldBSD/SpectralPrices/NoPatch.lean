module

public import OAI.NumberTheory.Transcendence.Tensor.Diagonal.PatchSpec
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.PhaseA
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.DiskPanel
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.DiskRouting
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.GrammarStep
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.HostSimulate
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.PhaseBOutput
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.SeparatorConstruction
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.SeparatorMeso
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.SeparatorNumeric
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.SeparatorTree

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Prices

open OAI.NumberTheory.Transcendence.Tensor.Diagonal

public theorem no_patch {flavor : Flavor} [Working flavor] : ¬ PatchRule := by
  have := HasNames.assemblyStep
  have := HasOpenLift.assemblyStep
  have := HasSeparator.assemblyStep
  have := SparseGenus.assemblyStep
  have := Graded.Numeric.assemblyStep
  have := HasMeso.assemblyStep
  have := HasPanelCert.assemblyStep
  intro patch
  have h := PatchImpliesCompression.stepFlavor patch
  exact diagonal_impossible Host.stepFlavor
    (CompressionImpliesPhaseA.stepFlavor h)
    (Recut.stepFlavor h)

end OAI.AlgebraicGeometry.FunctionFieldBSD.Prices
