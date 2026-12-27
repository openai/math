module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FunctionField
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Intersection.Generic

/-!
# Degree of multiplication by n, positivity on Hom
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory AlgebraicGeometry

namespace BSD.Common.GS

variable {K : Type} [Field K]

lemma genericDegree_nsmul (A : GS K) [A.IsAV]
    [AlgebraicGeometry.IsIntegral A.scheme.left]
    (n : ℕ) [IsDominant (n • (𝟙 A : A ⟶ A)).space.scheme.left] :
    (n • (𝟙 A : A ⟶ A)).space.genericDegree = n ^ (2*A.dim) := by
  exact Intersection.Embedding.genericDegree_nsmul A n


lemma exists_positive_quad (A B : GS K) [A.IsAV] [B.IsAV] :
    ∃ q : (A ⟶ B) → ℕ,
      (∀ f g, q (f+g) + q (f-g) = 2*(q f+q g)) ∧ (∀ f, f ≠ 0 → 0 < q f) := by
  exact Intersection.Embedding.exists_positive_quad A B

end BSD.Common.GS

end OAI.NumberTheory.BirchSwinnertonDyer
