module

public import OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Basic
import OAI.NumberTheory.Transcendence.Arith.Geometry.Transference
import OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Square
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.DiskPanel
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.DiskRouting
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.Final
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.GrammarStep
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.HostSimulate
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.PatchFinish
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.PhaseA
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.PhaseBOutput
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.SeparatorConstruction
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.SeparatorMeso
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.SeparatorNumeric
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.SeparatorTree
import OAI.NumberTheory.Transcendence.Tensor.Robust.Final
import OAI.NumberTheory.Transcendence.Tensor.Tropical.Crossing
import OAI.NumberTheory.Transcendence.Tensor.WireGeometry.Crossing
import OAI.NumberTheory.Transcendence.Tensor.WireGeometry.Kirsz

open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Tensor

public theorem OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Laws.hwAssembled :
    OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Laws := by
  have transfer := @Arith.TransferLaws.assemblyStep
  have geometry := @WireGeometry.PriceGeometry.assemblyStep
  have metric := @WireGeometry.MetricResults.assemblyStep
  have host := @Diagonal.Host.assemblyStep
  have patch := @Diagonal.CrossingImpliesPatch.assemblyStep
  have names := @Diagonal.HasNames.assemblyStep
  have panel := @Diagonal.HasPanelCert.assemblyStep names
  have lift := @Diagonal.HasOpenLift.assemblyStep
  have sparse := @Diagonal.SparseGenus.assemblyStep
  have sep := @Diagonal.HasSeparator.assemblyStep
  have compress := @Diagonal.PatchImpliesCompression.assemblyStep panel lift sparse sep
  have numeric := @Diagonal.Graded.Numeric.assemblyStep
  have meso := @Diagonal.HasMeso.assemblyStep numeric
  have phaseA := @Diagonal.CompressionImpliesPhaseA.assemblyStep sparse meso
  have phaseB := @Diagonal.Recut.assemblyStep
  have cross := @Diagonal.NoCrossing.assemblyStep host patch compress phaseA phaseB
  have obstruct := @Tropical.assemblyStepBlock geometry metric cross
  have robust := @RobustPrice.assemblyStep obstruct
  exact @OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.of_estimates transfer robust geometry
