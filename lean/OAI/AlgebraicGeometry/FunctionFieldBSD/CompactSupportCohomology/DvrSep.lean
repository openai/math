module

public import Mathlib.RingTheory.DedekindDomain.IntegralClosure
public import OAI.NumberTheory.Transcendence.Deep.Et.Hensel

import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import OAI.NumberTheory.Transcendence.Deep.Et.Integral

/-!
# Relative separable closedness on completing the local DVR

An immediate extension of a henselian discretely valued field has
no nontrivial separable subextension: use finiteness and locality
of the integral closure, then Nakayama.
-/

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Elle
namespace Dense

open IsLocalRing Function

variable {R A : Type} [CommRing R] [CommRing A] [Algebra R A]
    [IsLocalRing A] [IsDomain A]
    (π : R) (hne : algebraMap R A π ≠ 0)
    (hn : ¬ IsUnit (algebraMap R A π))
    (ha : ∀ y : A, ∃ x, algebraMap R A π ∣ y - algebraMap R A x)
include hne hn ha

lemma nakayama [IsLocalRing R] {S : Type} [CommRing S] [IsDedekindDomain S] [IsLocalRing S]
    [Algebra R S] [Module.Finite R S] (f : S →ₐ[R] A) :
    Surjective (algebraMap R S) := by
  have loc : (maximalIdeal A).comap f = maximalIdeal S := by
    refine eq_maximalIdeal (Ideal.IsPrime.isMaximal inferInstance ?_)
    have hm : algebraMap R S π ∈ (maximalIdeal A).comap f := by
      rw [Ideal.mem_comap, f.commutes]
      exact hn
    intro e
    rw [e, Ideal.mem_bot] at hm
    exact hne (by rw [← f.commutes, hm, map_zero])
  apply (Algebra.linearMap R S).surjective_of_surjective_comp_mkQ (maximalIdeal R)
    (jacobson_eq_maximalIdeal _ bot_ne_top).ge
  intro z
  obtain ⟨y,rfl⟩ := Submodule.mkQ_surjective _ z
  obtain ⟨x,w,e⟩ := ha (f y)
  have hd : algebraMap R S π ∣ y - algebraMap R S x := by
    rcases ValuationRing.dvd_total (algebraMap R S π) (y - algebraMap R S x) with h|⟨t,h⟩
    · exact h
    have hu : IsUnit (f t) := by
      refine isUnit_iff_exists_inv'.mpr ⟨w, mul_left_cancel₀ hne ?_⟩
      rw [mul_one, ← mul_assoc, ← e, ← f.commutes, ← f.commutes,
        ← map_sub, ← map_mul, ← h]
    have tu : IsUnit t := by
      rw [← notMem_maximalIdeal, ← loc, Ideal.mem_comap]
      exact notMem_maximalIdeal.mpr hu
    rw [h]
    simpa using mul_dvd_mul_left (y - algebraMap R S x) (tu.dvd : t ∣ 1)
  refine ⟨x, Eq.symm ?_⟩
  rw [LinearMap.comp_apply, ← sub_eq_zero, ← map_sub, ← LinearMap.mem_ker, Submodule.ker_mkQ,
    Algebra.linearMap_apply]
  obtain ⟨z,hz⟩ := hd
  rw [hz, ← Algebra.smul_def]
  exact Submodule.smul_mem_smul (fun u => hn (u.map _)) trivial

open IntermediateField

public theorem dvr_sep [IsDedekindDomain R] [HenselianLocalRing R] [IsIntegrallyClosed A]
    {K L : Type} [Field K] [Field L] [Algebra R K] [IsFractionRing R K]
    [Algebra A L] [IsFractionRing A L] [Algebra R L] [IsScalarTower R A L]
    [Algebra K L] [IsScalarTower R K L] (y : L) (hy : IsSeparable K y) :
    ∃ x : K, algebraMap K L x = y := by
  let E := K⟮y⟯
  have : FiniteDimensional K E := adjoin.finiteDimensional hy.isIntegral
  have : Algebra.IsSeparable K E := (isSeparable_adjoin_simple_iff_isSeparable K L).mpr hy
  let S := integralClosure R E
  have : IsDedekindDomain S := integralClosure.isDedekindDomain R K E
  have : Module.Finite R S := IsIntegralClosure.finite R K E S
  have : IsLocalRing S := OAI.NumberTheory.Transcendence.Hensel.local_of_domain R

  let i : S →ₐ[R] L := (E.val.restrictScalars R).comp S.val
  let j := IsScalarTower.toAlgHom R A L
  have mem (x : S) : i x ∈ j.range :=
    IsIntegrallyClosed.isIntegral_iff.mp
      (((Algebra.IsIntegral.isIntegral (R := R) x).map i).tower_top (A := A))
  let e := AlgEquiv.ofInjective j (IsFractionRing.injective A L)
  have rs := nakayama π hne hn ha (e.symm.toAlgHom.comp (i.codRestrict j.range mem))

  have : IsFractionRing S E := IsIntegralClosure.isFractionRing_of_finite_extension R K E S
  obtain ⟨a,b,_,hab⟩ := IsFractionRing.div_surjective S (⟨y,mem_adjoin_simple_self K y⟩ : E)
  obtain ⟨a,rfl⟩ := rs a
  obtain ⟨b,rfl⟩ := rs b
  let c := algebraMap R K a / algebraMap R K b
  have : algebraMap K E c = ⟨y,mem_adjoin_simple_self K y⟩ := by
    unfold c
    rw [← hab, map_div₀]
    simp only [← IsScalarTower.algebraMap_apply]
  exact ⟨c, congrArg E.val this⟩

end Dense
end OAI.AlgebraicGeometry.FunctionFieldBSD.Elle
