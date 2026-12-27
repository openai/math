module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.ArtinTwists


set_option autoImplicit false

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8
open Abelian
open scoped ComplexConjugate

def Variance : Prop :=
  ∃ (F : Type) (_ : Field F) (_ : NumberField F) (_ : IsGalois ℚ F)
    (A : Points ℚ) (e : A.Coeff) (χ ψ : Representation ℂ Gal(F/ℚ) ℂ),
    A.IsAV ∧ IsIdempotentElem e ∧
    (∀ g, ψ g 1 = conj (χ g 1)) ∧
    (∃ D, IsArtin A e ψ D ∧ ∃ c, D.HasLeading 0 c) ∧
    (∃ D, IsArtin A e χ D ∧ ∃ n c, 0 < n ∧ D.HasLeading n c)

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8
