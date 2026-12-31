module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.WaveSpec
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Wave.WaveExists
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Wave.WaveExt
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Wave.WaveCost

/-!
# Wave construction theorem

Closure file.
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

theorem waveTheory : WaveTheory := by
  exact {
    dist_ext := Wave.dist_ext
    construction := Wave.construction
    cost := Wave.cost
  }

end OAI.NumberTheory.Langlands.ArithmeticIntersections
