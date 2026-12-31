module

public import OAI.Analysis.AsymptoticField.Point

/-!
# Optional instance cache for packet calculations

For the optional `FastPack` instances. Aliases via `NormEstimates.ScopedInstances`.
-/

open OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

namespace HarmonicTransfer

open Analysis.AsymptoticField

public meta section

/-- Cache commonly-used instances for a complex star algebra (packet, field,
or a similar type). Uses the normed-space paths of `NormEstimates.ScopedInstances`; also
caches ring, topology and star structures. -/
scoped macro "fast_pack " E:term:max : command => `(
  cached_instances high $E
    [NormedCommRing,
      NormedRing := NormedCommRing.toNormedRing,
      CommRing := NormedCommRing.toCommRing,
      Ring := CommRing.toRing,
      CommSemiring := CommRing.toCommSemiring,
      Semiring := Ring.toSemiring]
    []

  -- Choose this path to match parameters of Pack constructions
  -- (specialized from NormedCommRing).
  cached_group high $E :=
    @NonUnitalNormedRing.toNormedAddCommGroup _
      (@NonUnitalNormedCommRing.toNonUnitalNormedRing _ NormedCommRing.toNonUnitalNormedCommRing)
  cached_action high 𝓡 $E
  cached_action high 𝓒 $E

  cached_instances high $E
    [One, Mul, NormedAlgebra 𝓡, NormedAlgebra 𝓒,
      Algebra 𝓡, Algebra 𝓒, HasDistribNeg, Star, StarRing]
    [CompleteSpace, IsUltrametricDist, ContinuousMul, NormedStarGroup, StarModule 𝓒])

end

end HarmonicTransfer

end OAI.MathematicalPhysics.NavierStokes
