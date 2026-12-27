module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.Fog
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.EulerQ
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Coefficient
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EllDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.Ops
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Away.Duet
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Braid
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Offdiag

/-!
# The coinvariants Euler factor
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC

theorem ash_charpoly (E : EC ℚ) {p q : Nat.Primes} (h : p ≠ q) :
    LinearMap.charpoly
        ((q.val : ℚ_[p])⁻¹ • (E.cof.atPrime q p).V.ash (localFrob ℚ_[q])) =
      (E.eulerQ q).map (algebraMap ℚ ℚ_[p]) := by
  exact (P6.Away.ash_poly _ _ h (E.selfDualAt q p)).trans ((P6.SampleSeed.ell E).offdiag h)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC
