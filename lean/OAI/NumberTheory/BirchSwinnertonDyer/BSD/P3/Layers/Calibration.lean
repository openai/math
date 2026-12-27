module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Layers.API
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Laurent.Layers.Calibration
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spec.Survey
import Mathlib.FieldTheory.Galois.Infinite
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ByPlace

/-!
# Calibrating the tableau
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Layers

open Common
open BSDSpec.Laurent.Layers

open BSDSpec SAC Provision
open GalAbs (embedding restrict)
open IntermediateField

variable {K : Type} [Field K] [NumberField K] [Places K] {S : Finset Nat.Primes}
  (two : HasTwo S) (i : Qbar →ₐ[ℚ] AlgebraicClosure K)
  (h : FieldUnram ℚ K S) (r : Ref K)

private lemma fixed_field {L : Type} [Field L] [NumberField L] [Places L] [Algebra K L]
    (J : Level (GalS K S))
    (j : AlgebraicClosure K →ₐ[K] AlgebraicClosure L)
    (u : FieldUnram K L S) (range_j : (GalS.restrict S j).range = J.toSubgroup) :
    ∃ k : L →ₐ[ℚ] Qbar,
      ∀ z, z ∈ Set.range k ↔ ∀ g, GalS.proj K S g ∈ J → restrict i g z = z := by
  let k := (GalAbs.liftEquiv i).symm.toAlgHom.comp ((embedding j).restrictScalars ℚ)
  refine ⟨k, fun z => ?_⟩
  have comm (x) : i (k x) = embedding j x :=
    (GalAbs.liftEquiv i).apply_symm_apply _
  calc
    z ∈ Set.range k ↔ i z ∈ (embedding j).fieldRange :=
      ⟨by rintro ⟨x,rfl⟩; exact ⟨x,(comm x).symm⟩,
        by rintro ⟨x,hx⟩; exact ⟨x,i.injective ((comm x).trans hx)⟩⟩
    _ ↔ ∀ g, GalS.proj K S g ∈ J → g (i z) = i z := by
      rw [← InfiniteGalois.fixedField_fixingSubgroup (embedding j).fieldRange, ← GalAbs.range_restrict,
        ← GalRam.comap_range_restrict j u, range_j, mem_fixedField_iff]
      rfl
    _ ↔ _ := by
      refine forall_congr' fun g => imp_congr_right fun _ => ?_
      have e : i (restrict i g z) = g (i z) := GalAbs.restrict_apply ..
      rw [← e]
      exact i.injective.eq_iff

lemma calibrated :
    Calibrated (Spec.nation i h r) (tableau two r) where
  supply := (tableau_claims two r).supply
  arch v := by
    rw [tableau_arch]
    rcases v with ⟨v,hv⟩
    cases v with
    | finite w =>
      exact ⟨(by rintro ⟨u,hu⟩; cases hu), fun a => ((at_finite w).not_arch a).elim⟩
    | infinite w =>
      exact ⟨fun _ => at_infinite w, fun _ => ⟨w,rfl⟩⟩
  mu e he g z hz := by
    have : NeZero e := ⟨SupportedOn.ne_zero he⟩
    show restrict i g z = z ^ ((tableau two r).mu e (GalS.proj K S g)).val.val
    rw [cycMod_spec _ hz, tableau_mu two r he, cycMod_galRestrict]
  nu v e he g z hz := by
    have : NeZero e := ⟨he⟩
    show restrict i (restrict (r v.val) g) z = _
    rw [cycMod_spec _ hz, tableau_nu, cycMod_galRestrict, cycMod_galRestrict]
  size J := by
    obtain ⟨L,_,_,_,_,j,u,hj,m⟩ := tableau_size two r J
    obtain ⟨k,hk⟩ := fixed_field i J j u hj
    exact ⟨L,_,_,k,m,hk⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Layers
