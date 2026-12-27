module

public import OAI.NumberTheory.BSD.FormalConjectures
public import OAI.NumberTheory.EllipticCurve.Rational.LocalFactorFormulas
import OAI.ArithmeticGeometry.WeierstrassCurve.IntegralEquation.SmoothReduction

/-!
# Tamagawa numbers in the Formal Conjectures statement

Identify the translates of the projective nonsingular locus with the cosets
of the affine reduction subgroup. Transport that subgroup from the p-adic
model to the completion used by the number-field statement.
-/

noncomputable section

namespace OAI.NumberTheory.EllipticCurve.BSD.FormalConjectures

open _root_.WeierstrassCurve OAI.AlgebraicGeometry.EllipticCurve
open OAI.ArithmeticGeometry.WeierstrassCurve.IntegralEquation
open IsDedekindDomain NumberField
open scoped Classical

private theorem card_translates {G : Type*} [AddCommGroup G] (H : AddSubgroup G) :
    Nat.card (Set.range fun x : G => (x + ·) '' (H : Set G)) = H.index := by
  let f : (G ⧸ H) → Set G := fun x => {y | (y : G ⧸ H) = x}
  have hf : Function.Injective f := by
    intro x y e
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective x
    have ha : a ∈ f (a : G ⧸ H) := rfl
    exact show a ∈ f y from e ▸ ha
  have h (x : G) : f x = (x + ·) '' (H : Set G) :=
    Set.ext fun y => by
      change (y : G ⧸ H) = x ↔ ∃ z ∈ H, x + z = y
      rw [QuotientAddGroup.eq_iff_sub_mem]
      exact ⟨fun h => ⟨_, h, add_sub_cancel ..⟩,
        by rintro ⟨z, hz, rfl⟩; simpa using hz⟩
  have hr : Set.range (fun x : G => (x + ·) '' (H : Set G)) = Set.range f := by
    ext A
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨x, h x⟩
    · rintro ⟨y, rfl⟩
      obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
      exact ⟨a, (h a).symm⟩
  rw [hr]
  exact Nat.card_congr (Equiv.ofInjective f hf).symm

open IsLocalRing WeierstrassCurve.Projective in
private theorem reduction_iff {R K : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    (M : WeierstrassCurve R) (P : (M.baseChange K).toAffine.Point) :
    Projective.Point.fromAffine P ∈ M.toProjective.nonsingularReduction K ↔
      HasNonsingularReduction M K P := by
  constructor
  · rintro ⟨q, hq, ns⟩
    have he : algebraMap R K ∘ q ≈ homogeneousCoordinates P :=
      Quotient.exact (hq.symm.trans (fromAffine_point P))
    have hu : ∃ i, IsUnit (q i) := by
      by_cases h : residue R (q 2) = 0
      · exact ⟨1, (residue_ne_zero_iff_isUnit _).mp (Projective.Y_ne_zero_of_Z_eq_zero ns h)⟩
      · exact ⟨2, (residue_ne_zero_iff_isUnit _).mp h⟩
    obtain ⟨i, hi⟩ := hu
    exact (residue_nonsingular_iff (IsFractionRing.injective R K)
      (Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_span_range_self : q i ∈ _) hi) he).mp ns
  · intro hp
    obtain ⟨q, he, i, hi⟩ := exists_coordinates P
    have h : Ideal.span (Set.range q) = ⊤ :=
      Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_span_range_self : q i ∈ _) (hi.symm ▸ isUnit_one)
    exact ⟨q, (fromAffine_point P).trans (Quotient.sound (Setoid.symm he)),
      (residue_nonsingular_iff (IsFractionRing.injective R K) h he).mpr hp⟩

private theorem projective_index {R K : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    (M : WeierstrassCurve R) {n : ℕ} (h : HasNonsingularReductionIndex M K n) :
    M.toProjective.tamagawaNumber K = n := by
  obtain ⟨H, hH, rfl⟩ := h
  let e := (Projective.Point.toAffineAddEquiv (M.baseChange K).toProjective).symm
  have he : M.toProjective.nonsingularReduction K =
      (H.map e.toAddMonoidHom : Set (M.baseChange K).toProjective.Point) := by
    ext P
    obtain ⟨Q, rfl⟩ := e.surjective P
    refine (reduction_iff M Q).trans ((hH Q).symm.trans ?_)
    exact ⟨fun h => ⟨Q, h, rfl⟩, by rintro ⟨a, ha, he⟩; exact e.injective he ▸ ha⟩
  unfold Projective.tamagawaNumber
  rw [he, card_translates]
  exact AddSubgroup.index_map_equiv H e

section Transport

open IsLocalRing

variable {R S K L : Type*} [CommRing R] [CommRing S] [Field K] [Field L]
  [Algebra R K] [Algebra S L] [IsLocalRing R] [IsLocalRing S]
  (i : R ≃+* S) (j : K ≃+* L)
  (e : (algebraMap S L).comp i.toRingHom = j.toRingHom.comp (algebraMap R K))

include e in
private theorem transport_index (M : WeierstrassCurve R) {n : ℕ}
    (h : HasNonsingularReductionIndex M K n) :
    HasNonsingularReductionIndex (M.map i.toRingHom) L n := by
  let := ((algebraMap S L).comp i.toRingHom).toAlgebra
  let f : K ≃ₐ[R] L := { j with commutes' := fun x => (RingHom.congr_fun e x).symm }
  let g₁ := Affine.Point.map (W' := M.toAffine) f.toAlgHom
  let g₂ := Affine.Point.map (W' := M.toAffine) f.symm.toAlgHom
  have h₁ (P) : g₂ (g₁ P) = P := by
    unfold g₁ g₂
    rw [Affine.Point.map_map,
      AlgEquiv.symm_comp]
    cases P <;> rfl
  have h₂ (P) : g₁ (g₂ P) = P := by
    unfold g₁ g₂
    rw [Affine.Point.map_map,
      AlgEquiv.comp_symm]
    cases P <;> rfl
  let g := AddEquiv.ofBijective g₁
    ⟨Function.LeftInverse.injective h₁, Function.RightInverse.surjective h₂⟩
  have hr (x y : R) :
      ((M.map i.toRingHom).map (residue S)).toAffine.Nonsingular
        (residue S (i x)) (residue S (i y)) ↔
      (M.map (residue R)).toAffine.Nonsingular (residue R x) (residue R y) := by
    have eq : (M.map i.toRingHom).map (residue S) =
        (M.map (residue R)).map (ResidueField.mapEquiv i).toRingHom := by
      rw [map_map, map_map]
      exact congrArg M.map (RingHom.ext fun z => (ResidueField.map_residue (i : R →+* S) z).symm)
    rw [eq]
    exact Affine.map_nonsingular (M.map (residue R)).toAffine
      (ResidueField.mapEquiv i).toRingHom.injective (residue R x) (residue R y)
  obtain ⟨H, hH, rfl⟩ := h
  refine ⟨H.map g.toAddMonoidHom, ?_, AddSubgroup.index_map_equiv H g⟩
  intro P
  obtain ⟨Q, rfl⟩ := g.surjective P
  refine Iff.trans (b := Q ∈ H)
    ⟨by rintro ⟨a, ha, he⟩; exact g.injective he ▸ ha, fun h => ⟨Q, h, rfl⟩⟩ ((hH Q).trans ?_)
  cases Q with
  | zero => exact Iff.rfl
  | some x y h =>
    have hxy (X : R) (z : K) : algebraMap S L (i X) = j z ↔ algebraMap R K X = z := by
      rw [show algebraMap S L (i X) = j (algebraMap R K X) from RingHom.congr_fun e X,
        j.injective.eq_iff]
    constructor
    · intro hp X Y hx hy
      obtain ⟨a, rfl⟩ := i.surjective X
      obtain ⟨b, rfl⟩ := i.surjective Y
      exact (hr a b).mpr (hp a b ((hxy a x).mp hx) ((hxy b y).mp hy))
    · intro hp a b ha hb
      exact (hr a b).mp (hp _ _ ((hxy a x).mpr ha) ((hxy b y).mpr hb))

end Transport

private theorem index_over_completion (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (p : Nat.Primes) [Fact p.val.Prime]
    {S L : Type} [CommRing S] [IsDomain S] [IsDiscreteValuationRing S]
    [Field L] [Algebra ℚ L] [Algebra S L] [IsFractionRing S L]
    (i : ℤ_[p] ≃+* S) (j : ℚ_[p] ≃+* L)
    (e : (algebraMap S L).comp i.toRingHom = j.toRingHom.comp (algebraMap ℤ_[p] ℚ_[p])) :
    (minimalModel S (E.baseChange L)).toProjective.tamagawaNumber L =
      Rational.tamagawaNumber E p := by
  let N := minimalModel S (E.baseChange L)
  let M := N.map i.symm.toRingHom
  have hN : IsMinimalModel (E.baseChange L) N := by
    unfold baseChange
    exact isMinimalModel_minimalModel _ _
  have hM : IsMinimalFor M (E.baseChange ℚ_[p]) := by
    have h := hN.map_equiv i.symm j.symm (by
      apply RingHom.ext
      intro x
      apply j.injective
      change j (algebraMap ℤ_[p] ℚ_[p] (i.symm x)) = j (j.symm (algebraMap S L x))
      rw [j.apply_symm_apply, ← show algebraMap S L (i (i.symm x)) =
        j (algebraMap ℤ_[p] ℚ_[p] (i.symm x)) from RingHom.congr_fun e _, i.apply_symm_apply])
    have he : (E.baseChange L).map j.symm.toRingHom = E.baseChange ℚ_[p] := by
      rw [baseChange, map_map, baseChange, Subsingleton.elim
        (j.symm.toRingHom.comp (algebraMap ℚ L)) (algebraMap ℚ ℚ_[p])]
    rw [he] at h
    exact h.isMinimalFor
  have hi := ((Rational.localFactorFormulas E).atPrime p).hasIndex M hM
  have h := transport_index i j e M hi
  rw [show M.map i.toRingHom = N by
    rw [show M = N.map i.symm.toRingHom from rfl, map_map,
      RingEquiv.toRingHom_comp_symm_toRingHom, WeierstrassCurve.map_id]] at h
  exact projective_index N h

set_option maxHeartbeats 800000 in
open Rat.HeightOneSpectrum in
public theorem tamagawaProduct_eq (E : WeierstrassCurve ℚ) [E.IsElliptic] :
    E.toProjective.tamagawaProduct = ∏ᶠ p, Rational.tamagawaNumber E p := by
  rw [Projective.tamagawaProduct, ← finprod_comp_equiv (primesEquiv (R := 𝓞 ℚ)).symm]
  apply finprod_congr
  intro p
  have : Fact p.val.Prime := ⟨p.property⟩
  let v := (primesEquiv (R := 𝓞 ℚ)).symm p
  exact index_over_completion E p (S := v.adicCompletionIntegers ℚ) (L := v.adicCompletion ℚ)
    (PadicInt.adicCompletionIntegersEquiv (𝓞 ℚ) p).toAlgEquiv.toRingEquiv
    (Padic.adicCompletionEquiv (𝓞 ℚ) p).toAlgEquiv.toRingEquiv
    (RingHom.ext (PadicInt.coe_adicCompletionIntegersEquiv_apply (𝓞 ℚ) p))

end OAI.NumberTheory.EllipticCurve.BSD.FormalConjectures
