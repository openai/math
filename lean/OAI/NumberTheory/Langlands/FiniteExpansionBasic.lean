module

public import OAI.NumberTheory.Langlands.FiniteExpansionDefs
public import Mathlib.RingTheory.RingHom.FiniteType
import OAI.NumberTheory.Langlands.ValuativeIntegral

/-!
# Properties of finite expansion

We prove that finite expansion is a local property, stable under composition
and base change. We use the following valuative criterion: we have finite
expansion iff there is a finite set such that boundedness of that set (and
of the base ring) implies boundedness everywhere. Here we mean boundedness
under any fixed map to a valued field.
-/

@[expose] public section

universe u

namespace OAI.NumberTheory.Langlands.RingHom
open _root_.RingHom
open Langlands

variable {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]
  {f : R →+* S} {g : S →+* T}

private lemma finiteExpansion_iff :
    f.FiniteExpansion ↔ ∃ s : Set S, s.Finite ∧
      ∀ (K : Type u) [Field K] (φ : S →+* K) (V : ValuationSubring K),
        (∀ x, φ (f x) ∈ V) → (∀ x ∈ s, φ x ∈ V) → ∀ x, φ x ∈ V := by
  let := f.toAlgebra
  constructor
  · rintro ⟨s, hs, h⟩
    refine ⟨s, hs, fun K _ φ V hR hs' x =>
      (isIntegralElem_iff_valuative (algebraMap (Algebra.adjoin R s) S) x).mp
        (h x) K φ V ?_⟩
    let A : Subalgebra R S :=
      { V.toSubring.comap φ with algebraMap_mem' := hR }
    have le : Algebra.adjoin R s ≤ A := Algebra.adjoin_le hs'
    exact fun y => le y.2
  · rintro ⟨s, hs, h⟩

    refine ⟨s, hs, fun x => (isIntegralElem_iff_valuative _ _).mpr ?_⟩
    intro K _ φ V hV
    exact h K φ V (fun y => hV (algebraMap R _ y)) (fun y hy => hV ⟨y, Algebra.subset_adjoin hy⟩) x

lemma FiniteExpansion.comp (hg : g.FiniteExpansion) (hf : f.FiniteExpansion) :
    (g.comp f).FiniteExpansion := by
  rw [finiteExpansion_iff] at *
  obtain ⟨s, hs, hs'⟩ := hf
  obtain ⟨t, ht, ht'⟩ := hg
  refine ⟨_, (hs.image g).union ht, fun K _ φ V hR hst =>
    ht' K φ V (hs' K (φ.comp g) V hR ?_) ?_⟩
  · exact fun x hx => hst (g x) (.inl ⟨x, hx, rfl⟩)
  · exact fun x hx => hst x (.inr hx)

lemma FiniteExpansion.of_comp (h : (g.comp f).FiniteExpansion) : g.FiniteExpansion := by
  rw [finiteExpansion_iff] at *
  obtain ⟨s, hs, h⟩ := h
  exact ⟨s, hs, fun K _ φ V hS => h K φ V (fun x => hS (f x))⟩

lemma IsIntegral.finiteExpansion (hf : f.IsIntegral) : f.FiniteExpansion := by
  rw [finiteExpansion_iff]
  exact ⟨∅, Set.finite_empty, fun K _ φ V hR _ x =>
    (isIntegralElem_iff_valuative f x).mp (hf x) K φ V hR⟩


lemma FiniteType.finiteExpansion (hf : f.FiniteType) : f.FiniteExpansion := by
  let := f.toAlgebra
  have h : Algebra.FiniteType R S := hf
  obtain ⟨s, hs⟩ := h.out
  refine ⟨s, s.finite_toSet, ?_⟩
  rw [hs]
  exact fun x => isIntegral_algebraMap (x := (⟨x, trivial⟩ : (⊤ : Subalgebra R S)))

lemma finiteExpansion_stableUnderComposition :
    StableUnderComposition @FiniteExpansion := by
  intro _ _ _ _ _ _ _ _ hf hg
  exact hg.comp hf

lemma finiteExpansion_respectsIso : RespectsIso @FiniteExpansion :=
  finiteExpansion_stableUnderComposition.respectsIso (by
    intro _ _ _ _ e
    exact (FiniteType.of_surjective _ e.surjective).finiteExpansion)


open scoped TensorProduct in
lemma finiteExpansion_isStableUnderBaseChange :
    IsStableUnderBaseChange @FiniteExpansion := by
  refine .mk finiteExpansion_respectsIso ?_
  intro R S T _ _ _ _ _ h
  rw [finiteExpansion_iff] at h ⊢
  obtain ⟨s, hs, hs'⟩ := h
  let j : T →ₐ[R] S ⊗[R] T := Algebra.TensorProduct.includeRight
  refine ⟨_, hs.image j, ?_⟩
  intro K _ φ V hS hj z
  have hT : ∀ y, φ (j y) ∈ V :=
    hs' K (φ.comp j.toRingHom) V
      (fun r => show φ (j _) ∈ V by
        rw [j.commutes, IsScalarTower.algebraMap_apply R S]
        exact hS _)
      (fun x hx => hj _ ⟨x, hx, rfl⟩)
  induction z with
  | add _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | tmul x y =>
    have e : x ⊗ₜ[R] y = algebraMap S _ x * j y := by
      change _ = (x ⊗ₜ[R] 1) * (1 ⊗ₜ[R] y)
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    rw [e, map_mul]
    exact mul_mem (hS x) (hT y)


/-- Lift finitely many generators from one localization. -/
private lemma liftWitness (x : S)
    (h : ((algebraMap S (Localization.Away x)).comp f).FiniteExpansion) :
    ∃ s : Set S, s.Finite ∧
      ∀ (K : Type u) [Field K] (φ : S →+* K) (V : ValuationSubring K),
        (∀ y, φ (f y) ∈ V) → (∀ y ∈ s, φ y ∈ V) →
        (∀ v ∈ V, φ x * v = 1 → ∀ y, φ y ∈ V) := by
  obtain ⟨t, ht, h⟩ := finiteExpansion_iff.mp h
  choose n a ha using fun z : Localization.Away x => IsLocalization.Away.surj x z
  refine ⟨_, ht.image a, fun K _ φ V hR hs v hv e => ?_⟩
  have hu : IsUnit (φ x) := ⟨⟨_, v, e, (mul_comm _ _).trans e⟩, rfl⟩
  let ψ : Localization.Away x →+* K := IsLocalization.Away.lift x hu
  have he y : ψ (algebraMap S _ y) = φ y := IsLocalization.Away.lift_eq x hu y
  intro y
  rw [← he]
  refine h K ψ V (fun r => ?_) (fun z hz => ?_) _
  · rw [comp_apply, he]
    exact hR r
  · have h' : ψ z * φ x ^ n z = φ (a z) := by
      rw [← he x, ← map_pow, ← map_mul, ha, he]
    rw [← mul_one (ψ z), ← one_pow (n z), ← e, mul_pow, ← mul_assoc, h']
    exact mul_mem (hs _ ⟨z, hz, rfl⟩) (pow_mem hv _)


private lemma unit_of_partition {K : Type u} [Field K] (φ : S →+* K)
    (V : ValuationSubring K) {ι : Type u} [Fintype ι] {c x : ι → S}
    (h : ∑ i, c i * x i = 1) (hc : ∀ i, φ (c i) ∈ V) (hx : ∀ i, φ (x i) ∈ V) :
    ∃ i, ∃ v ∈ V, φ (x i) * v = 1 := by
  let c' (i : ι) : V := ⟨_, hc i⟩
  let x' (i : ι) : V := ⟨_, hx i⟩
  have e : ∑ i, c' i * x' i = 1 := by
    let j : V →+* K := V.toSubring.subtype
    apply (show Function.Injective j from Subtype.val_injective)
    rw [map_sum, map_one, ← map_one φ, ← h, map_sum]
    exact Finset.sum_congr rfl fun i _ => (j.map_mul _ _).trans (φ.map_mul _ _).symm
  have : ∃ i, IsUnit (x' i) := by
    by_contra! h
    have hm : 1 ∈ IsLocalRing.maximalIdeal V :=
      e ▸ sum_mem fun i _ => Ideal.mul_mem_left _ _ (h i)
    exact hm isUnit_one
  obtain ⟨i, hi⟩ := this
  obtain ⟨v, hv⟩ := hi.exists_right_inv
  exact ⟨i, v, v.2, congrArg Subtype.val hv⟩


lemma finiteExpansion_ofLocalizationSpanTarget : OfLocalizationSpanTarget @FiniteExpansion := by
  intro R S _ _ f t ht h
  obtain ⟨t', hsub, ht'⟩ := (Ideal.span_eq_top_iff_finite t).mp ht
  let x : t' → S := Subtype.val
  have hx : Ideal.span (Set.range x) = ⊤ := by simpa [x] using ht'
  obtain ⟨c, hc⟩ : ∃ c : t' → S, ∑ i, c i * x i = 1 :=
    (Submodule.mem_span_range_iff_exists_fun (v := x) S).mp
      (show 1 ∈ Ideal.span (Set.range x) by rw [hx]; trivial)
  choose s hs w using fun i : t' => liftWitness (x i) (f := f) (h ⟨_, hsub i.2⟩)
  rw [finiteExpansion_iff]
  refine ⟨_, ((Set.finite_range x).union (Set.finite_range c)).union (Set.finite_iUnion hs),
    fun K _ φ V hR hall => ?_⟩
  obtain ⟨i, v, hv, e⟩ := unit_of_partition φ V hc
    (fun i => hall _ (.inl (.inr ⟨i, rfl⟩)))
    (fun i => hall _ (.inl (.inl ⟨i, rfl⟩)))
  exact w i K φ V hR (fun _ hz => hall _ (.inr (Set.mem_iUnion.mpr ⟨_, hz⟩))) v hv e

lemma finiteExpansion_holdsForLocalizationAway :
    HoldsForLocalizationAway @FiniteExpansion := by
  intro R S _ _ _ x h
  exact (finiteType_holdsForLocalizationAway (S := S) x).finiteExpansion


lemma finiteExpansion_propertyIsLocal :
    PropertyIsLocal (@FiniteExpansion.{u,u}) := by
  have comp := finiteExpansion_stableUnderComposition.{u}
  have loc := comp.stableUnderCompositionWithLocalizationAway
    finiteExpansion_holdsForLocalizationAway
  exact ⟨finiteExpansion_isStableUnderBaseChange.localizationPreserves.away,
    finiteExpansion_ofLocalizationSpanTarget,
    finiteExpansion_ofLocalizationSpanTarget.ofLocalizationSpan loc.1,
    loc.2⟩

end OAI.NumberTheory.Langlands.RingHom

open OAI.NumberTheory.Langlands

lemma OAI.NumberTheory.Langlands.Algebra.FiniteType.finiteExpansion (R S : Type u) [CommRing R] [CommRing S]
    [Algebra R S] [Algebra.FiniteType R S] : Algebra.FiniteExpansion R S :=
  RingHom.finiteExpansion_algebraMap.mp
    (RingHom.finiteType_algebraMap.mpr inferInstance).finiteExpansion
