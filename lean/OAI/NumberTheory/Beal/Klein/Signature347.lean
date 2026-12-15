import OAI.NumberTheory.Beal.Klein.HeightExclusion
import OAI.NumberTheory.Beal.Klein.Physical
import OAI.NumberTheory.Beal.Klein.Geometry
import OAI.NumberTheory.Beal.Klein.Initial
import OAI.NumberTheory.Beal.Klein.Sieve
import OAI.NumberTheory.Beal.Klein.Conclude
import OAI.NumberTheory.Beal.Klein.Verify

/-!
# (3,4,7) after the height bound

-/

namespace OAI.NumberTheory.Beal.Klein

/-- No primitive solution to U⁴ + V³ = Z⁷ in nonzero signed integers
with height ≤ 2²⁴⁰. -/
theorem finite347 : HeightExclusion := by
  have := physicalTheory
  have := geometryTheory
  intro u v z eqn hu hv hz gcd ub vb zb
  exact Elimination.conclude Sieve.boxGoal (Initial.candidateGoal Sieve.siftGoal)
    Elimination.verified ⟨u, v, z, eqn, hu, hv, hz, gcd, ub, vb, zb⟩

end OAI.NumberTheory.Beal.Klein
