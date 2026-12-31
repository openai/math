module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.DiagonalVolume.Volume
import OAI.NumberTheory.Langlands.ArithmeticIntersections.DiagonalVolume.VolumeProof
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ClosureKernel

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.DiagonalVolume

/-- P1 `transfer:volume`. -/
public theorem volumeTheorem : VolumeTheorem := by
  exact @volumeTheorem_of_kernelAPI KernelAPI.proved

end OAI.NumberTheory.Langlands.ArithmeticIntersections.DiagonalVolume
