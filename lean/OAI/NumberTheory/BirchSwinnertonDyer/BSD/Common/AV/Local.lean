module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.GS
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CyclicInertia
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Model
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalGalois
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LocalAV

/-!
# Local fields: unramifiedness and dimensions
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV

variable {F : Type} [NontriviallyNormedField F] [LocalFld F] (A : AV F)

/-- Over a local field, good reduction implies unramifiedness
(at any coefficient prime different from the residue characteristic). -/
theorem localUnram_ρT (h : A.Good) (ℓ : Nat.Primes) (hℓ : (ℓ.val : LocalRes F) ≠ 0) :
    localInertia F ≤ (A.ρT ℓ).ker := by
  exact LocalAVImpl.unram A h ℓ hℓ

/-- Dimension of inertia invariants (also for open Galois subgroups)
does not depend on the auxiliary coefficient prime. -/
theorem finrank_inertia_eq
    (S : Subgroup (GalAbs F)) (hS : IsOpen (S : Set (GalAbs F)))
    (ℓ ℓ' : Nat.Primes) (hℓ : (ℓ.val : LocalRes F) ≠ 0) (hℓ' : (ℓ'.val : LocalRes F) ≠ 0) :
    Module.finrank ℚ_[ℓ] (inertiaSpace (A.ρV ℓ) (S ⊓ localInertia F)) =
      Module.finrank ℚ_[ℓ'] (inertiaSpace (A.ρV ℓ') (S ⊓ localInertia F)) := by
  exact LocalAVImpl.finrank_eq A S hS ℓ ℓ' hℓ hℓ'

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV
