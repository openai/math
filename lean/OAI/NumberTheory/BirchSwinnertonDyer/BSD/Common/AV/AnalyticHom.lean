module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Exponential
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FullFaith.Graph

/-!
# Fullness of base change and complex analytification

* A homomorphism after base change from an algebraically closed field descends.
* A period-compatible linear map over ℂ comes from an algebraic homomorphism.

For `hom_desc_ac`, specialize the homomorphism and check agreement on the
dense set of prime-to-characteristic torsion points. For `hom_of_lattice`,
exponentiate the linear map and take the Zariski closure of its graph. The
key step is to show that projection from this closure to the source is an
isomorphism.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV

/-- A homomorphism after field extension of an algebraically closed field descends. -/
theorem hom_desc_ac {K L : Type} [Field K] [Field L] [IsAlgClosed K]
    (A B : AV K) (i : K →+* L) (u : (A.bc i).Hom (B.bc i)) :
    ∃ v : A.Hom B, v.bc i = u := by
  exact FullFaith.desc A B i u

/-- A linear map preserving period lattices comes from an algebraic homomorphism. -/
theorem hom_of_lattice (E F : AV ℂ) (l : E.Lie →ₗ[ℂ] F.Lie)
    (h : ∀ x ∈ E.lattice, l x ∈ F.lattice) :
    ∃ v : E.Hom F, v.lie = l := by
  exact FullFaith.exists_hom E F l h

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV
