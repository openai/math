module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.QuadVp
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.QuadGeom

/-!
# Existence of quadratic twists
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC

/-- Quadratic twists exist. This doesn't require primitivity or goodness. For primitive
characters ramified only at good primes see `GeometricTwist.twist` for all Euler factors. -/
theorem exists_twist (E : EC ℚ) {d : ℕ} [NeZero d] (χ : DirichletCharacter ℤ d) :
    ∃ T, E.GeometricTwist T χ := by
  exact exists_twist_impl χ E

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC
