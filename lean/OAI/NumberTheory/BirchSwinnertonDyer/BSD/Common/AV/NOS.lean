module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.Local
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.NOS.Proof

/-!
# Néron–Ogg–Shafarevich criterion
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV

variable {F : Type} [NontriviallyNormedField F] [LocalFld F] (A : AV F)

theorem good_iff (ℓ : Nat.Primes) (hℓ : (ℓ.val : LocalRes F) ≠ 0) :
    A.Good ↔ localInertia F ≤ (A.ρV ℓ).ker := by
  exact NOS.good_iff A ℓ hℓ

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV
