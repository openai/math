module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalGalois
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalRam

/-! One fact about inertia-fixed elements; wrapper to heavier local field theory. -/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
open scoped LocalNorm

lemma exists_norm_inertia {F : Type} [NontriviallyNormedField F] [LocalFld F]
    (x : AlgebraicClosure F) (h : ∀ σ ∈ localInertia F, σ x = x) :
    ∃ y : F, ‖x‖ = ‖y‖ := by
  exact exists_norm_eq_of_inertia_fixed x h

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
