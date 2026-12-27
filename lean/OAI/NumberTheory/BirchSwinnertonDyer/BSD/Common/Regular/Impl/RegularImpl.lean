module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Regular.Impl.Domain
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.RingTheory.RegularLocalRing.Polynomial
import Mathlib.RingTheory.RingHom.StandardSmooth
import Mathlib.RingTheory.Unramified.LocalRing

/-!
# Regularity of smooth algebras and stalks
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Regular.Impl

open Algebra IsLocalRing

variable (R S : Type) [CommRing R] [CommRing S] [Algebra R S]

variable [IsRegularRing R]

open Localization

lemma of_etale [Etale R S] : IsRegularRing S := by
  have := EssFiniteType.isNoetherianRing R S
  rw [isRegularRing_iff]
  intro q hq
  let p := q.under R
  let := AtPrime.algebraOfLiesOver p q
  have hm : Ideal.map (algebraMap (Localization.AtPrime p) (Localization.AtPrime q)) (maximalIdeal (Localization.AtPrime p))
      = maximalIdeal (Localization.AtPrime q) := by
    rw [← AtPrime.map_eq_maximalIdeal, Ideal.map_map, ← IsScalarTower.algebraMap_eq]
    exact ((isUnramifiedAt_iff_map_eq R p q).mp inferInstance).2
  have le : ringKrullDim (Localization.AtPrime p) ≤ ringKrullDim (Localization.AtPrime q) := by
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height p,
      IsLocalization.AtPrime.ringKrullDim_eq_height q, WithBot.coe_le_coe,
      Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown p q]
    exact le_self_add
  rw [← IsRegularLocalRing.spanFinrank_maximalIdeal] at le
  apply IsRegularLocalRing.of_spanFinrank_maximalIdeal_le
  rw [← hm]
  refine le_trans ?_ le
  rw [Nat.cast_le]
  exact Ideal.spanFinrank_map_le_of_fg _ (IsNoetherian.noetherian _)

lemma of_std [IsStandardSmooth R S] : IsRegularRing S := by
  have h : (algebraMap R S).IsStandardSmooth := by
    rw [RingHom.isStandardSmooth_algebraMap]; infer_instance
  obtain ⟨n,g,-,hg⟩ := h.exists_etale_mvPolynomial
  let := g.toAlgebra
  have : Etale _ S := hg
  exact of_etale (MvPolynomial (Fin n) R) S

lemma of_local [EssFiniteType R S] [FormallySmooth R S] [IsLocalRing S] :
    IsRegularRing S := by
  obtain ⟨A,M,_,_⟩ := (essFiniteType_iff_exists_subalgebra R S).mp inferInstance
  let p := (maximalIdeal S).under A
  have : IsLocalization p.primeCompl S :=
    IsLocalization.of_le M _ (fun a ha h => h (IsLocalization.map_units S (⟨a,ha⟩ : M)))
      (fun _ hx => of_not_not hx)
  have : IsSmoothAt R p := FormallySmooth.of_equiv
    ((IsLocalization.algEquiv p.primeCompl S (Localization.AtPrime p)).restrictScalars R)
  have : FinitePresentation R A := FinitePresentation.of_finiteType.mp inferInstance
  obtain ⟨f,hf,_⟩ := IsSmoothAt.exists_notMem_isStandardSmooth R p
  have := of_std R (Away f)
  have le : Submonoid.powers f ≤ p.primeCompl := Submonoid.powers_le.mpr hf
  let := IsLocalization.localizationAlgebraOfSubmonoidLe (Away f) S _ _ le
  have := IsLocalization.localization_isScalarTower_of_submonoid_le (Away f) S _ _ le
  have := IsLocalization.isLocalization_of_submonoid_le (Away f) S _ _ le
  exact of_localization (Away f) S (p.primeCompl.map (algebraMap A _))

public theorem of_essSmooth [EssFiniteType R S] [FormallySmooth R S] :
    IsRegularRing S := by
  have := EssFiniteType.isNoetherianRing R S
  rw [isRegularRing_iff]
  intro p hp
  have : FormallySmooth S (Localization.AtPrime p) := .of_isLocalization p.primeCompl
  have := FormallySmooth.comp R S (Localization.AtPrime p)
  have := EssFiniteType.comp R S (Localization.AtPrime p)
  have := of_local R (Localization.AtPrime p)
  exact .of_isRegularRing_of_isLocalRing _

open CategoryTheory AlgebraicGeometry

public theorem stalk {X : Scheme} (f : X ⟶ Spec (.of R)) [AlgebraicGeometry.Smooth f] (x : X) :
    IsRegularRing (X.presheaf.stalk x) := by
  let A := Γ(Spec (.of R), ⊤)
  have : IsRegularRing A := IsRegularRing.of_ringEquiv
    (show R ≃+* A from (Scheme.ΓSpecIso (.of R)).symm.commRingCatIsoToRingEquiv)
  obtain ⟨U,hU,hx,-⟩ := exists_isAffineOpen_mem_and_subset
    (show x ∈ (⊤ : X.Opens) from trivial)
  let := (f.appLE ⊤ U le_top).hom.toAlgebra
  have : Algebra.Smooth A Γ(X,U) :=
    Smooth.smooth_appLE f (isAffineOpen_top _) hU le_top
  have := of_essSmooth A Γ(X,U)
  have := hU.isLocalization_stalk ⟨x,hx⟩
  let := (X.presheaf.germ U x hx).hom.toAlgebra
  exact of_localization Γ(X,U) _ (hU.primeIdealOf ⟨x,hx⟩).asIdeal.primeCompl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Regular.Impl
