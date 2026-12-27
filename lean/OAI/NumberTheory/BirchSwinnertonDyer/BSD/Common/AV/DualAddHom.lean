module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.DualDual

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

namespace AV
variable {K : Type} [Field K]

open Classical in
/-- Standalone additive version of `dualHom` (with hypothetical fallback zero
to avoid depending on duality results in definitions). -/
def dualAddHom (A B : AV K) : A.Hom B →+ B.dual.Hom A.dual :=
  if h : ∀ f g : A.Hom B, dualHom (f+g) = dualHom f + dualHom g then
    AddMonoidHom.mk' dualHom h else 0

end AV
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
