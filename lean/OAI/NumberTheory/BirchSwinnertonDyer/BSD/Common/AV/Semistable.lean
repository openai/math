module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Model
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.SemiAV
public import Mathlib.Analysis.Normed.Algebra.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Semistable

/-!
# Potential semistable reduction
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV

/-- An abelian variety over a local field acquires semistable reduction
over some finite extension (inside the indicated algebraic closure). -/
theorem potential_semistable
    {F : Type} [NontriviallyNormedField F] [LocalFld F]
    (A : AV F)
    (Ω : Type) [NontriviallyNormedField Ω] [NormedAlgebra F Ω] [IsAlgClosure F Ω] :
    ∃ (E : IntermediateField F Ω) (_ : FiniteDimensional F E) (_ : LocalFld E),
      (A.bc (algebraMap F E)).special.neutral.IsSemiAV := by
  exact SemistableImpl.acquire A Ω

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV
