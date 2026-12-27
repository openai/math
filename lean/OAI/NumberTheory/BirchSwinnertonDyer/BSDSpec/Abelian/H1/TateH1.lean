module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.TracePlusTate
public import OAI.NumberTheory.BirchSwinnertonDyer.Conversion
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.ComparatorAbelianProjective

/-!
# Rho comparison between homological conventions
-/

set_option autoImplicit false

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.H1

open Trace BSD.Common

variable {K : Type} [Field K] [CharZero K]
  (A : GS K) [A.IsAV] (ℓ : Nat.Primes) [Algebra ℚ_[ℓ] ℂ]
  (H : H1 A.spec ℓ)

lemma dual_iso_tateRep : (Rho.of H.ρ).dual.Iso (A.tateRep ℓ) := by
  obtain ⟨e, _⟩ := H.eval_aux A.asAVBundle
  exact ⟨e.symm⟩

lemma iso_dual_tateRep : (Rho.of H.ρ).Iso (A.tateRep ℓ).dual :=
  (Rho.of H.ρ).dual_dual.symm.trans (H.dual_iso_tateRep A ℓ).dual

lemma dim_tate : (Rho.of H.ρ).dim = 2 * A.dim := by
  rw [(H.iso_dual_tateRep A ℓ).dim_eq, Rho.dim_dual, GS.dim_tateRep]

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.H1
