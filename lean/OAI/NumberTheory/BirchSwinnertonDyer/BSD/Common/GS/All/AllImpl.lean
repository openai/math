module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.AllDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.NatHom.IsIsogeny.Isogeny
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RepresentationTheory.Character
public import Mathlib.RepresentationTheory.Semisimple
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.HomFinite
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Rigidity
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Rho.Shape
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.SS
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Finite
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Complex
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.TracePlusTate
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.PoleAPI

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSDSpec.Trace
open CategoryTheory Function
open _root_.Representation (IsSemisimpleRepresentation)
open Module (finrank)
open scoped TensorProduct RepNotation

namespace BSD.Common.GS.All
variable {K : Type} [Field K]

variable [NumberField K] (A B : GS K) [A.IsAV] [B.IsAV] (p : Nat.Primes) [Algebra ℚ_[p] ℂ]

private lemma constant (q : Nat.Primes) [Algebra ℚ_[q] ℂ] :
    (A.tateRep p).ss.homDim (A.tateRep p).ss = (A.tateRep q).ss.homDim (A.tateRep q).ss := by
  let := choices K
  have hp := A.pure_tateRep p
  have hq := A.pure_tateRep q
  have e := A.agreeRoots_tateRep p q
  exact hp.homDim_eq hp hq hq e e

private lemma value :
    (A.tateRep p).ss.homDim (A.tateRep p).ss = finrank ℤ (A ⟶ A) := by
  obtain ⟨q, h⟩ := (Rigidity.large_end A).exists
  let := padicComplex q
  rw [constant A p q, ← (A.tateRep q).semisimple_iff.mp h.1]
  exact Rigidity.finrank_eq A A q h.2

private lemma end_result :
    IsSemisimpleRepresentation (A.ρVC p) ∧ Surjective (A.vpcHom A p) := by
  have inj := Rigidity.injective_end A p
  have hi := LinearMap.finrank_le_finrank_of_injective inj
  have v : finrank ℂ (ℂ ⊗[ℤ] (A ⟶ A)) = (A.tateRep p).ss.homDim (A.tateRep p).ss := by
    rw [Module.finrank_baseChange, value]
  rw [v] at hi
  have eq := ((A.tateRep p).homDim_le_ss (A.tateRep p)).antisymm hi
  exact ⟨(A.tateRep p).semisimple_iff.mpr eq,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (v.trans eq.symm)).mp inj⟩

lemma ρVC_isSemisimple : IsSemisimpleRepresentation (A.ρVC p) :=
  (end_result A p).1

lemma vpcHom_bijective : Bijective (A.vpcHom B p) :=
  ⟨(Rigidity.from_prod A B p).1, (Rigidity.from_prod A B p).2 (end_result _ p).2⟩

lemma finrank_intertwiningMap_ρVC :
    finrank ℂ (A.ρVC p →ᵣ B.ρVC p) = finrank ℤ (A ⟶ B) :=
  Rigidity.finrank_eq A B p (vpcHom_bijective A B p).2

private lemma full : Rigidity.Full A B p :=
  ⟨(vpcHom_bijective A A p).2, (vpcHom_bijective A B p).2,
   (vpcHom_bijective B A p).2, ρVC_isSemisimple A p, ρVC_isSemisimple B p⟩

lemma injective_onVpC_hom : Injective (fun f : A ⟶ B => f.onVpC p) :=
  Rigidity.injective_onVpC_hom A B p

variable {A B} in
lemma isIsogeny_iff_bijective_onVpC (f : A ⟶ B) :
    f.IsIsogeny ↔ Bijective (f.onVpC p) :=
  Rigidity.isIsogeny_iff_bijective_onVpC p (full A B p) f

lemma isogenous_iff_ρVC_equiv :
    A.Isogenous B ↔ Nonempty (A.ρVC p ≃ᵣ B.ρVC p) :=
  Rigidity.isogenous_iff_ρVC_equiv A B p (full A B p)

lemma isogenous_iff_ρVC_character :
    A.Isogenous B ↔ (A.ρVC p).character = (B.ρVC p).character :=
  Rigidity.isogenous_iff_ρVC_character A B p (full A B p)

private lemma homDim : finrank ℤ (A ⟶ B) = (A.tateRep p).homDim (B.tateRep p) :=
  (finrank_intertwiningMap_ρVC A B p).symm

private lemma semi : (A.tateRep p).Semisimple :=
  ρVC_isSemisimple A p

lemma finrank_hom_comm :
    finrank ℤ (A ⟶ B) = finrank ℤ (B ⟶ A) := by
  let ℓ : Nat.Primes := ⟨2, Nat.prime_two⟩
  let := padicComplex ℓ
  rw [homDim A B ℓ, homDim B A ℓ]
  exact (semi A ℓ).homDim_comm (semi B ℓ)

lemma finrank_hom_le :
    2 * finrank ℤ (A ⟶ B) ≤ finrank ℤ (A ⟶ A) + finrank ℤ (B ⟶ B) := by
  let ℓ : Nat.Primes := ⟨2, Nat.prime_two⟩
  let := padicComplex ℓ
  rw [homDim A B ℓ, homDim A A ℓ, homDim B B ℓ]
  exact Rho.two_mul_homDim_le _ _ (semi A ℓ) (semi B ℓ)

lemma isogenous_iff_finrank_hom :
    A.Isogenous B ↔
      2 * finrank ℤ (A ⟶ B) = finrank ℤ (A ⟶ A) + finrank ℤ (B ⟶ B) := by
  let ℓ : Nat.Primes := ⟨2, Nat.prime_two⟩
  let := padicComplex ℓ
  rw [homDim A B ℓ, homDim A A ℓ, homDim B B ℓ, isogenous_iff_ρVC_equiv A B ℓ]
  exact Rho.iso_iff_homDim _ _ (semi A ℓ) (semi B ℓ)

end BSD.Common.GS.All

end OAI.NumberTheory.BirchSwinnertonDyer
