module

public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.LocalRing.ResidueField.Defs
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.AdicCompletion.Basic
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.AdicCompletion.Noetherian
import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
import Mathlib.RingTheory.LocalRing.Quotient
import Mathlib.RingTheory.Jacobson.Ring

/-!
# Curve selection

Given an affine finite-type integral scheme over a complete DVR with finite residue field,
a point of the special fiber, and a nonempty open in the generic fiber, take the valuation
ring V of the algebraic closure (of the fraction field). There is a V-point landing
generically in that open and specializing into the closure of the given point.

For the finiteness argument cf. `OAI/NumberTheory/BirchSwinnertonDyer/BSD/Common/FiniteHeight/FinitePart.lean`.
-/

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.NOS

open IsLocalRing Function

universe u
variable {A : Type u} [CommRing A]

section Curve

variable [IsNoetherianRing A] [IsLocalRing A]

/-- A local noetherian domain whose generic point is open has dimension at most one.
Here stated as: minimal primes above a nonzero nonunit defining that open include
the maximal ideal. -/
lemma pit [IsDomain A] (g : A) (hne : g ≠ 0) (hg : g ∈ maximalIdeal A)
    (h : ∀ p : Ideal A, p.IsPrime → p ≠ ⊥ → g ∈ p) :
    maximalIdeal A ∈ (Ideal.span {g}).minimalPrimes := by
  have hf := Ideal.finite_minimalPrimes_of_isNoetherianRing A (Ideal.span {g})
  suffices hh : (maximalIdeal A : Set A) ⊆ ⋃ p ∈ (hf.toFinset : Set (Ideal A)), (p : Set A) by
    obtain ⟨p,hp,hmp⟩ := (Ideal.subset_union_prime (f := id) ⊥ ⊥ (by
      intro p hp _ _
      exact (hf.mem_toFinset.mp hp).1.1)).mp hh
    have hp' := hf.mem_toFinset.mp hp
    rwa [Ideal.IsMaximal.eq_of_le inferInstance hp'.1.1.ne_top hmp]
  intro t ht
  by_cases hn : t = 0
  · obtain ⟨p,hp,_⟩ := Ideal.exists_minimalPrimes_le ((Ideal.span_singleton_le_iff_mem _).mpr hg)
    exact Set.mem_biUnion (hf.mem_toFinset.mpr hp) (hn ▸ p.zero_mem)
  obtain ⟨p,hp,_⟩ := Ideal.exists_minimalPrimes_le ((Ideal.span_singleton_le_iff_mem _).mpr ht)
  have tp := p.span_singleton_le_iff_mem.mp hp.1.2
  have hp' := hp.1.1
  have gp := h p hp' (by rintro rfl; exact hn tp)
  refine Set.mem_biUnion (x := p) (hf.mem_toFinset.mpr ?_) tp
  refine ⟨⟨hp',p.span_singleton_le_iff_mem.mpr gp⟩, ?_⟩
  rintro q ⟨hq,hgq⟩ hqp
  by_contra hle
  have h₁ := Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ p hp
  have h₂ := Ideal.height_strict_mono_of_isPrime_of_isPrime (hqp.lt_of_not_ge hle)
  have hq' := Ideal.height_eq_zero_iff_eq_bot.mp (Order.lt_one_iff.mp (h₂.trans_le h₁))
  subst q
  exact hne ((Ideal.span_singleton_le_iff_mem _).mp hgq)

lemma slice_ideal [IsDomain A] (g : A) (hne : g ≠ 0) :
    ∃ I : Ideal A, I.IsPrime ∧ Ideal.Quotient.mk I g ≠ 0 ∧
      ∀ p : Ideal (A ⧸ I), p.IsPrime → p ≠ ⊥ → Ideal.Quotient.mk I g ∈ p := by
  obtain ⟨I,⟨hI,hg⟩,hmax⟩ := wellFounded_gt.has_min {I : Ideal A | I.IsPrime ∧ g ∉ I}
    ⟨⊥,inferInstance,hne⟩
  refine ⟨I,hI,fun h ↦ hg (Ideal.Quotient.eq_zero_iff_mem.mp h),?_⟩
  intro p hp hp'
  by_contra hn
  apply hmax (p.comap (Ideal.Quotient.mk I)) ⟨hp.comap _,hn⟩
  refine lt_of_le_not_ge ?_ ?_
  · intro x hx
    change Ideal.Quotient.mk I x ∈ p
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx]
    exact p.zero_mem
  · intro h
    apply hp'
    refine bot_unique ?_
    intro z hz
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective z
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (h hz)

end Curve

variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [IsAdicComplete (maximalIdeal R) R]

section Fin

open AdicCompletion

lemma fin_of_rad [Algebra R A] [IsLocalRing A] [IsNoetherianRing A] [Finite (ResidueField A)]
    (hl : (maximalIdeal R).map (algebraMap R A) ≤ maximalIdeal A)
    (hr : maximalIdeal A ≤ ((maximalIdeal R).map (algebraMap R A)).radical) :
    Module.Finite R A := by
  let I := maximalIdeal R
  let J := I • (⊤ : Submodule R A)
  have ih : IsHausdorff I A := IsHausdorff.map_algebraMap_iff.mp
    (IsHausdorff.of_isLocalRing _ _ (ne_top_of_le_ne_top (Ideal.IsPrime.ne_top inferInstance) hl))
  have ifin : Finite (A ⧸ J) := by
    rw [show J = _ from Ideal.smul_top_eq_map I]
    exact (finite_quotient_iff (I := I.map (algebraMap R A))).mpr
      (Ideal.exists_pow_le_of_le_radical_of_fg hr (Ideal.fg_of_isNoetherianRing _))
  obtain ⟨n,g,hg⟩ := Module.Finite.exists_fin' R (A ⧸ J)
  have ip : IsPrecomplete I (Fin n → R) := by
    have h : Surjective (algebraMap R (AdicCompletion I R)) := AdicCompletion.of_surjective I R
    refine of_surjective_iff.mp fun x ↦ ?_
    obtain ⟨x,rfl⟩ := ofTensorProduct_surjective_of_finite I _ x
    obtain ⟨x,rfl⟩ := TensorProduct.mk_surjective R _ _ h x
    exact ⟨x, by rw [TensorProduct.mk_apply, ofTensorProduct_tmul, one_smul]⟩
  obtain ⟨f,rfl⟩ := Module.projective_lifting_property J.mkQ g J.mkQ_surjective
  exact .of_surjective f (surjective_of_mkQ_comp_surjective (I := I) hg)

end Fin

variable [Algebra R A] [IsDomain A]
variable (V Ω : Type u) [CommRing V] [IsDomain V] [IsLocalRing V] [IsIntegrallyClosed V]
  [Field Ω] [IsAlgClosed Ω] [Algebra R V] [Algebra V Ω] [Algebra R Ω] [IsScalarTower R V Ω]
  [IsFractionRing V Ω] [IsLocalHom (algebraMap R V)] [Module.IsTorsionFree R V]
include Ω

section Local

variable [IsNoetherianRing A] [IsLocalRing A] [Finite (ResidueField A)]

lemma slice_curve (hl : maximalIdeal R ≤ (maximalIdeal A).comap (algebraMap R A))
    (t : A) (π : R) (hπ : π ∈ maximalIdeal R) (hne : t * algebraMap R A π ≠ 0)
    (h : ∀ p : Ideal A, p.IsPrime → p ≠ ⊥ → t * algebraMap R A π ∈ p) :
    ∃ f : A →ₐ[R] V, f t ≠ 0 ∧ maximalIdeal A ≤ (maximalIdeal V).comap f := by
  obtain ⟨ht,hn⟩ := mul_ne_zero_iff.mp hne
  have hm := pit _ hne (Ideal.mul_mem_left _ t (hl hπ)) h
  have hu (p : Ideal A) (hp : p.IsPrime) (hne : p ≠ ⊥) : maximalIdeal A ≤ p :=
    hm.2 ⟨hp,p.span_singleton_le_iff_mem.mpr (h p hp hne)⟩ (le_maximalIdeal hp.ne_top)
  have : Module.IsTorsionFree R A := by
    rw [Module.isTorsionFree_iff_algebraMap_injective, RingHom.injective_iff_ker_eq_bot]
    by_contra nh
    have := RingHom.ker_isPrime (algebraMap R A)
    exact hn (show π ∈ RingHom.ker _ from (eq_maximalIdeal (IsPrime.to_maximal_ideal nh)).symm ▸ hπ)
  have : Module.Finite R A := by
    apply fin_of_rad (Ideal.map_le_iff_le_comap.mpr hl)
    rw [Ideal.radical_eq_sInf, le_sInf_iff]
    rintro p ⟨hle,hp⟩
    exact hu p hp (by rintro rfl; exact hn (hle (Ideal.mem_map_of_mem _ hπ)))
  have : Module.IsTorsionFree R Ω := by
    rw [Module.isTorsionFree_iff_algebraMap_injective, IsScalarTower.algebraMap_eq R V Ω]
    exact (IsFractionRing.injective V Ω).comp (Module.isTorsionFree_iff_algebraMap_injective.mp
      inferInstance)
  obtain ⟨f⟩ : Nonempty (A →ₐ[R] V) := by
    let f : A →ₐ[R] Ω := IsAlgClosed.lift
    let v := IsScalarTower.toAlgHom R V Ω
    have hv (a : A) : f a ∈ v.range :=
      IsIntegrallyClosed.isIntegral_iff.mp (((Algebra.IsIntegral.isIntegral (R := R) a).map f).tower_top)
    exact ⟨(AlgEquiv.ofInjective v (IsFractionRing.injective V Ω)).symm.toAlgHom.comp
      (f.codRestrict _ hv)⟩
  have hπ' : π ≠ 0 := fun hπ0 ↦ hn (by rw [hπ0, map_zero])
  refine ⟨f,?_,?_⟩
  · intro hzero
    have hker := hu (RingHom.ker f) (RingHom.ker_isPrime _) fun he ↦ ht (show t ∈ (⊥ : Ideal A) by
      rw [← he]; exact hzero)
    have hh : f (algebraMap R A π) = 0 := hker (hl hπ)
    rw [f.commutes] at hh
    exact hπ' (Module.isTorsionFree_iff_algebraMap_injective.mp inferInstance (hh.trans (map_zero _).symm))
  · apply hu _ (Ideal.IsPrime.comap _)
    intro he
    apply hn
    change _ ∈ (⊥ : Ideal A)
    rw [← he]
    change f _ ∈ maximalIdeal V
    rw [f.commutes]
    exact fun e ↦ hπ (IsLocalHom.map_nonunit π e)

lemma slice_local (hl : maximalIdeal R ≤ (maximalIdeal A).comap (algebraMap R A))
    (hinj : Injective (algebraMap R A)) (t : A) (ht : t ≠ 0) :
    ∃ f : A →ₐ[R] V, f t ≠ 0 ∧ maximalIdeal A ≤ (maximalIdeal V).comap f := by
  obtain ⟨π,hπ⟩ := IsDiscreteValuationRing.exists_irreducible R
  obtain ⟨I,hI,hne,h⟩ := slice_ideal (t * algebraMap R A π)
    (mul_ne_zero ht ((map_ne_zero_iff _ hinj).mpr hπ.ne_zero))
  have hloc := IsLocalHom.of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  have := IsLocalRing.of_surjective _ (Ideal.Quotient.mk_surjective (I := I))
  have : Finite (ResidueField (A ⧸ I)) := by
    refine .of_surjective (ResidueField.map (Ideal.Quotient.mk I)) fun x ↦ ?_
    obtain ⟨x,rfl⟩ := residue_surjective x
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective x
    exact ⟨_,ResidueField.map_residue _ x⟩
  have hm := ((local_hom_TFAE _).out 1 4).mp hloc
  let q := Ideal.Quotient.mkₐ R I
  rw [show ⇑(Ideal.Quotient.mk I) = q from rfl, map_mul, q.commutes] at hne h
  have hl' : maximalIdeal R ≤ (maximalIdeal (A ⧸ I)).comap (algebraMap R _) := by
    intro x hx
    rw [Ideal.mem_comap, ← q.commutes]
    exact hm (hl hx)
  obtain ⟨f,hf,hlf⟩ := slice_curve V Ω hl' _ _ hπ.not_isUnit hne h
  exact ⟨f.comp q, hf, fun _ hx ↦ hlf (hm hx)⟩

end Local

public lemma slice [Algebra.FiniteType R A] [Finite (ResidueField R)]
    (p : Ideal A) (hp : p ≠ ⊤) (hl : maximalIdeal R ≤ p.comap (algebraMap R A))
    (hinj : Injective (algebraMap R A)) (t : A) (ht : t ≠ 0) :
    ∃ f : A →ₐ[R] V, f t ≠ 0 ∧ p ≤ (maximalIdeal V).comap f := by
  obtain ⟨m,hm,hpm⟩ := p.exists_le_maximal hp
  have := Algebra.FiniteType.isNoetherianRing R A
  let B := Localization.AtPrime m
  let j := IsScalarTower.toAlgHom R A B
  have hj : Injective j := IsLocalization.injective _ m.primeCompl_le_nonZeroDivisors
  have hjp : p ≤ (maximalIdeal B).comap j :=
    fun x hx ↦ (IsLocalization.AtPrime.to_map_mem_maximal_iff B m x).mpr (hpm hx)
  have hl' : maximalIdeal R ≤ (maximalIdeal B).comap (algebraMap R B) := by
    intro x hx
    rw [Ideal.mem_comap, ← j.commutes]
    exact hjp (hl hx)
  have : IsLocalHom (algebraMap R B) := ((local_hom_TFAE _).out 1 4).mpr hl'
  have : Finite (ResidueField B) := by
    have : Algebra.FiniteType R (ResidueField B) :=
      .of_surjective (IsScalarTower.toAlgHom R A _) m.algebraMap_residueField_surjective
    have := Algebra.FiniteType.of_restrictScalars_finiteType R (ResidueField R) (ResidueField B)
    have := finite_of_finite_type_of_isJacobsonRing (ResidueField R) (ResidueField B)
    exact Module.finite_of_finite (ResidueField R)
  have hinj' : Injective (algebraMap R B) := by
    rw [IsScalarTower.algebraMap_eq R A B]
    exact hj.comp hinj
  obtain ⟨f,hf,hlf⟩ := slice_local V Ω hl' hinj' _ ((map_ne_zero_iff _ hj).mpr ht)
  exact ⟨f.comp j, hf, fun _ hx ↦ hlf (hjp hx)⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.NOS
