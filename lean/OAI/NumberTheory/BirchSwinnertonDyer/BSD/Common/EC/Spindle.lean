module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Turn
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Exponential
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Gather

/-!
# Modular parametrization

After scaling by a rational tangent vector, every cusp symbol
lands in the period lattice. Thus the exponential of the primitive
is invariant at exact level and sends every cusp to zero.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

public theorem BSD.Common.EC.spindle (E : BSD.Common.EC ℚ) :
    ∃ v : E.Lie, v ≠ 0 ∧ ∀ u, E.bob u • E.lieExtend ℂ v ∈ E.betti := by
  exact E.gather

end OAI.NumberTheory.BirchSwinnertonDyer
