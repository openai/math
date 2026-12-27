module

public import Mathlib.RingTheory.LocalRing.ResidueField.Instances
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.OnePole.Disk
public import Mathlib.RingTheory.Unramified.LocalRing
public import Mathlib.RingTheory.RingHom.Etale

/-!
# Unwinding the single pole

With a map `f` as produced by `exists_finite`, adjoin a root of a unit to
reparameterize: f(t) = τⁿ, with the map sending t to τ now étale. Applicable
inside a valuation ring with algebraically closed fraction field.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha

namespace OnePole

open Polynomial IsLocalRing

section Switch

variable {A B S : Type} [CommRing A] [CommRing B] [CommRing S]
  [IsLocalRing A] [IsLocalRing B] [Algebra A S] [Algebra B S]
  [Module.Finite A S] [Module.Finite B S]

private lemma lies (q : Ideal S) [q.IsMaximal] : q.LiesOver (maximalIdeal A) := by
  constructor
  exact (eq_maximalIdeal (by infer_instance)).symm

private lemma switch [Algebra.FormallyUnramified A S]
    [CharZero (maximalIdeal B).ResidueField]
    (e : (maximalIdeal A).map (algebraMap A S) = (maximalIdeal B).map (algebraMap B S)) :
    Algebra.FormallyUnramified B S := by
  have all (q : Ideal S) [q.IsMaximal] : Algebra.IsUnramifiedAt B q := by
    have : q.LiesOver (maximalIdeal A) := lies _
    have : q.LiesOver (maximalIdeal B) := lies _
    let := Localization.AtPrime.algebraOfLiesOver (maximalIdeal A) q
    let := Localization.AtPrime.algebraOfLiesOver (maximalIdeal B) q
    have h := ((Algebra.isUnramifiedAt_iff_map_eq A (maximalIdeal A) q).mp
      (by infer_instance)).2
    refine (Algebra.isUnramifiedAt_iff_map_eq B (maximalIdeal B) q).mpr
      ⟨by infer_instance, ?_⟩
    rw [IsScalarTower.algebraMap_eq B S, ← Ideal.map_map, ← e, Ideal.map_map,
      ← IsScalarTower.algebraMap_eq]
    exact h

  rw [← Algebra.unramifiedLocus_eq_univ_iff, Set.eq_univ_iff_forall]
  intro p
  obtain ⟨q, hq, le⟩ := Ideal.exists_le_maximal p.asIdeal p.isPrime.ne_top
  exact ((PrimeSpectrum.le_iff_specializes p ⟨q, hq.isPrime⟩).mp le).mem_open
    Algebra.isOpen_unramifiedLocus (all q)

end Switch

section Root

variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]

open KaehlerDifferential

private lemma unram (s : S) (gen : Algebra.adjoin R {s} = ⊤) (hs : IsUnit s)
    {n : ℕ} (hn : IsUnit (n : S)) (a : R) (he : s ^ n = algebraMap R S a) :
    Algebra.FormallyUnramified R S := by
  have d := congrArg (D R S) he
  rw [Derivation.leibniz_pow, Derivation.map_algebraMap] at d
  rw [← Nat.cast_smul_eq_nsmul S, hn.smul_eq_zero, (hs.pow _).smul_eq_zero] at d
  have h : D R S = 0 := Derivation.ext_of_adjoin_eq_top _ gen (by simpa)
  constructor
  rw [← Submodule.subsingleton_iff S, ← subsingleton_iff_bot_eq_top,
    ← span_range_derivation, h]
  simp

end Root

lemma root_val {F : Type} [Field F] [IsAlgClosed F]
    (V : ValuationSubring F) (y : V) {n : ℕ} (hn : 0 < n) :
    ∃ s : V, s ^ n = y := by
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq y.val (n := n) hn
  have h : s ∈ V := by
    rw [← V.valuation_le_one_iff]
    by_contra! hg
    exact (one_lt_pow₀ hg hn.ne').not_ge (by rw [← map_pow, hs]; exact V.valuation_le_one y)
  exact ⟨⟨s, h⟩, Subtype.ext hs⟩

section

variable {K O : Type} [Field K] [CharZero K] [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
variable {S : Type} [CommRing S] [IsDomain S] [Algebra O S] [Module.Finite O S]
  [Algebra.FormallyUnramified O S]


private lemma reramify (f : Disk K →+* O) (hf : f.Finite)
    (hi : Function.Injective (algebraMap O S))
    (π : O) (hp : Irreducible π) (s : S) (hs : IsUnit s) {n : ℕ} (hn : 0 < n)
    (e : (algebraMap O S π * s) ^ n = algebraMap O S (f (t K))) :
    ∃ g : Disk K →+* S, g.comp (algebraMap K _) =
      ((algebraMap O S).comp f).comp (algebraMap K _) ∧
      g (t K) = algebraMap O S π * s ∧ g.Finite ∧ g.Etale := by
  obtain ⟨g, w, hg⟩ := exists_eval (((algebraMap O S).comp f).comp (algebraMap K _))
    (algebraMap O S π * s) (by
      intro m hm
      apply Ideal.mul_mem_right
      change π ∈ Ideal.under O m
      rw [eq_maximalIdeal (inferInstance : (Ideal.under O m).IsMaximal)]
      exact hp.not_isUnit)
  obtain ⟨p, wp, ep⟩ := exists_eval_local (algebraMap K (Disk K)) (t K ^ n)
    (Ideal.pow_mem_of_mem _ (irr_t K).not_isUnit _ hn)
  have fac : g.comp p = (algebraMap O S).comp f :=
    disk_ext (by rw [RingHom.comp_assoc, wp, w]) (by rw [RingHom.comp_apply, ep, map_pow, hg, e]; rfl)
  have fin : g.Finite := .of_comp_finite (f := p) (by
    rw [fac]
    exact .comp (RingHom.finite_algebraMap.mpr inferInstance) hf)
  let := g.toAlgebra
  have : Module.Finite (Disk K) S := fin
  have : Algebra.FinitePresentation (Disk K) S :=
    Algebra.FinitePresentation.of_finiteType.mp inferInstance
  have : Module.IsTorsionFree (Disk K) S := Module.isTorsionFree_iff_algebraMap_injective.mpr
    (injective (show g (t K) ≠ 0 by rw [hg]; exact mul_ne_zero ((map_ne_zero_iff _ hi).mpr hp.ne_zero) hs.ne_zero))
  have : Module.Free (Disk K) S := by infer_instance
  have : CharZero (maximalIdeal (Disk K)).ResidueField :=
    charZero_of_injective_algebraMap (R := K) (algebraMap K (maximalIdeal (Disk K)).ResidueField).injective
  have : Algebra.FormallyUnramified (Disk K) S := by
    apply switch (A := O)
    rw [hp.maximalIdeal_eq, maximal_eq, Ideal.map_span, Set.image_singleton,
      Ideal.map_span, Set.image_singleton, show algebraMap (Disk K) S (t K) = _ from hg,
      Ideal.span_singleton_mul_right_unit hs]
  exact ⟨g, w, hg, fin, show (algebraMap (Disk K) S).Etale from
    RingHom.etale_algebraMap.mpr .of_formallyUnramified_of_flat⟩

end

lemma untwist {K O F : Type} [Field K] [CharZero K] [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [Field F] [IsAlgClosed F]
    (f : Disk K →+* O) (fin : f.Finite)
    (hn : f (t K) ≠ 0) (hm : f (t K) ∈ maximalIdeal O)
    (V : ValuationSubring F) (i : O →+* V) (hi : Function.Injective i) :
    ∃ (S : Type) (_ : CommRing S) (g : Disk K →+* S) (j : O →+* S) (k : S →+* V),
      g.Finite ∧ g.Etale ∧ g.comp (algebraMap K _) = (j.comp f).comp (algebraMap K _) ∧
      k.comp j = i ∧ (maximalIdeal O).map j = Ideal.span {g (t K)} := by
  obtain ⟨π, hp⟩ := IsDiscreteValuationRing.exists_irreducible O
  obtain ⟨n, u, e⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hn hp
  have pos : 0 < n := Nat.pos_of_ne_zero (by
    intro nz
    rw [e, nz, pow_zero, mul_one] at hm
    exact hm u.isUnit)
  obtain ⟨r, hr⟩ := root_val V (i u) pos
  let := i.toAlgebra
  let S := Algebra.adjoin O {r}
  let s : S := ⟨r, Algebra.subset_adjoin rfl⟩
  have gen : Algebra.adjoin O {s} = ⊤ := by
    apply Subalgebra.map_injective (show Function.Injective S.val from Subtype.val_injective)
    rw [← Algebra.adjoin_image, Set.image_singleton, Algebra.map_top, Subalgebra.range_val]
    rfl
  have : Module.Finite O (↥S) := Algebra.finite_adjoin_simple_of_isIntegral
    (IsIntegral.of_pow pos (hr ▸ isIntegral_algebraMap (A := ↥V) (x := u.val)))
  have inj : Function.Injective (algebraMap O S) := fun _ _ h => hi (congrArg Subtype.val h)
  have hs : s ^ n = algebraMap O S u := Subtype.ext hr
  have unit : IsUnit s := by
    rw [← isUnit_pow_iff pos.ne', hs]; exact u.isUnit.map _
  have un : IsUnit (n : S) := by
    rw [← map_natCast (((algebraMap O S).comp f).comp (algebraMap K _))]
    exact (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr pos.ne')).map _
  have : Algebra.FormallyUnramified O (↥S) := unram s gen unit un u hs
  obtain ⟨g, w, hg, hf, he⟩ := reramify f fin inj π hp s unit pos (by
    rw [mul_pow, hs, e, mul_comm, map_mul, map_pow])
  refine ⟨S, _, g, algebraMap O S, S.val.toRingHom, hf, he, w, rfl, ?_⟩
  rw [hp.maximalIdeal_eq, Ideal.map_span, Set.image_singleton, hg,
    Ideal.span_singleton_mul_right_unit unit]

end OnePole
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha
