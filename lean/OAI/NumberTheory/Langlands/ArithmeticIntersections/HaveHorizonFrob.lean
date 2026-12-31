module

public import OAI.NumberTheory.Langlands.ArtinLaw

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Horizon
import OAI.NumberTheory.Langlands.RamPrimes
import OAI.NumberTheory.Langlands.PNT.ClosureChebotarev

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

public theorem haveHorizonFrob : HaveHorizonFrob := by
  have := PNT.chebotarev
  refine ⟨finite_ramPrimes, ?_, ?_⟩
  · intro K _ _ _
    simpa using horizonFrob (K := K) (s := Set.univ) (by simp)
  · intro K _ _ _
    exact horizonFrob (by simpa using finite_ramPrimes K)

end OAI.NumberTheory.Langlands.ArithmeticIntersections
