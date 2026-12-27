module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Polarization
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.ZarhinMatrix

/-!
# Zarhin's trick

For B = A⁴ the abelian variety B × Bᵛ admits a principal polarization.
We write the fourth power as the square of the square.
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV

open CategoryTheory

variable {K : Type} [Field K]

theorem zarhin (A : AV K) :
    let B := (A.prod A).prod (A.prod A)
    let Y := B.prod B.dual
    ∃ f : Y.Hom Y.dual, IsPolarization f ∧ IsIso f := by
  exact zarhin_impl A

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV
