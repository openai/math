module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.AllDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.NatHom.IsIsogeny.Isogeny
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RepresentationTheory.Character
public import Mathlib.RepresentationTheory.Semisimple
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.All.AllImpl

/-!
# Faltings over number fields, every prime

Semisimplicity and full faithfulness with complex coefficients
(i.e. the p-adic Tate module viewed through any embedding of its
coefficient field in the complex numbers). Isogeny criteria by Tate
realization and by Hom ranks.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Function
open _root_.Representation (IsSemisimpleRepresentation)
open Module (finrank)
open scoped TensorProduct RepNotation

namespace BSD.Common.GS

variable {K : Type} [Field K] [NumberField K] (A B : GS K) [A.IsAV] [B.IsAV]
  (p : Nat.Primes) [Algebra ℚ_[p] ℂ]

theorem ρVC_isSemisimple : IsSemisimpleRepresentation (A.ρVC p) := by
  exact All.ρVC_isSemisimple A p

theorem vpcHom_bijective : Bijective (A.vpcHom B p) := by
  exact All.vpcHom_bijective A B p

theorem finrank_intertwiningMap_ρVC :
    finrank ℂ (A.ρVC p →ᵣ B.ρVC p) = finrank ℤ (A ⟶ B) := by
  exact All.finrank_intertwiningMap_ρVC A B p

theorem injective_onVpC_hom : Injective (fun f : A ⟶ B => f.onVpC p) := by
  exact All.injective_onVpC_hom A B p

variable {A B} in
theorem isIsogeny_iff_bijective_onVpC (f : A ⟶ B) :
    f.IsIsogeny ↔ Bijective (f.onVpC p) := by
  exact All.isIsogeny_iff_bijective_onVpC p f

theorem isogenous_iff_ρVC_equiv :
    A.Isogenous B ↔ Nonempty (A.ρVC p ≃ᵣ B.ρVC p) := by
  exact All.isogenous_iff_ρVC_equiv A B p

theorem isogenous_iff_ρVC_character :
    A.Isogenous B ↔ (A.ρVC p).character = (B.ρVC p).character := by
  exact All.isogenous_iff_ρVC_character A B p

theorem finrank_hom_comm :
    finrank ℤ (A ⟶ B) = finrank ℤ (B ⟶ A) := by
  exact All.finrank_hom_comm A B

theorem finrank_hom_le :
    2 * finrank ℤ (A ⟶ B) ≤ finrank ℤ (A ⟶ A) + finrank ℤ (B ⟶ B) := by
  exact All.finrank_hom_le A B

theorem isogenous_iff_finrank_hom :
    A.Isogenous B ↔
      2 * finrank ℤ (A ⟶ B) = finrank ℤ (A ⟶ A) + finrank ℤ (B ⟶ B) := by
  exact All.isogenous_iff_finrank_hom A B

end BSD.Common.GS

end OAI.NumberTheory.BirchSwinnertonDyer
