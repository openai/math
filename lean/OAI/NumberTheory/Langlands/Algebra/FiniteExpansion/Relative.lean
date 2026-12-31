module

public import OAI.NumberTheory.Langlands.Dimension
import OAI.NumberTheory.Langlands.ValuativeIntegral

/-!
# Generic projection in finite expansion

For domains, factor through a polynomial algebra with the final map
integral after inverting a polynomial.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Algebra.FiniteExpansion
open _root_.Algebra

open Function

variable {A B : Type} [CommRing A] [CommRing B] [IsDomain A] [IsDomain B] [Algebra A B]
  [FaithfulSMul A B]

def IntegralAway {P D : Type} [CommRing P] [CommRing D]
    (f : P →+* D) (r : P) : Prop :=
  ∀ g : Localization.Away r →+* Localization.Away (f r),
    (∀ p, g (algebraMap P _ p) = algebraMap D _ (f p)) → g.IsIntegral

private lemma transfer {P D : Type} [CommRing P] [CommRing D]
    (f : P →+* D) (r : P)
    (h : ∀ (K : Type) [Field K] (φ : D →+* K) (V : ValuationSubring K),
      (∀ p, φ (f p) ∈ V) →
      ∀ v ∈ V, φ (f r) * v = 1 → ∀ d, φ d ∈ V) :
    IntegralAway f r := by
  intro g comm x
  apply (RingHom.isIntegralElem_iff_valuative ..).mpr
  intro K _ ψ V hg
  obtain ⟨a,ha⟩ := (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away r) r).exists_right_inv
  let v := ψ (g a)
  let φ := ψ.comp (algebraMap D _)
  have eq : φ (f r) * v = 1 := by
    rw [RingHom.comp_apply, ← comm, ← ψ.map_one, ← g.map_one, ← ha, map_mul g, ψ.map_mul]
  have all := h K φ V (fun p => by rw [RingHom.comp_apply, ← comm]; exact hg _) v (hg a) eq
  obtain ⟨n,b,hb⟩ := IsLocalization.Away.surj (f r) x
  have e : ψ x * φ (f r) ^ n = φ b := by
    rw [RingHom.comp_apply, RingHom.comp_apply, ← map_pow, ← map_mul, hb]
  rw [← mul_one (ψ x), ← one_pow n, ← eq, mul_pow, ← mul_assoc, e]
  exact mul_mem (all b) (pow_mem (hg a) n)

theorem relative (h : Algebra.FiniteExpansion A B) :
    ∃ (ι : Type) (_ : Fintype ι) (g : MvPolynomial ι A →ₐ[A] B) (r : MvPolynomial ι A),
      Injective g ∧ r ≠ 0 ∧ IntegralAway g.toRingHom r := by
  obtain ⟨s,fin,hs⟩ := h
  have : Algebra.IsIntegral (adjoin A s) B := ⟨hs⟩
  obtain ⟨t,sub,h⟩ := exists_isTranscendenceBasis_subset (R := A) s
  let C := adjoin A (Set.range (Subtype.val : t → B))
  have : Algebra.IsAlgebraic C B := h.isAlgebraic
  choose a ha hmul using fun b : s =>
    (Algebra.IsAlgebraic.isAlgebraic (R := C) b.val).exists_integral_multiple
  let := fin.fintype
  let c := ∏ b, a b
  have hc : c ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ _ => ha _
  let e : MvPolynomial t A ≃ₐ[A] C := h.1.aevalEquiv
  let g := C.val.comp e.toAlgHom
  refine ⟨_, (fin.subset sub).fintype, g, e.symm c, Subtype.val_injective.comp e.injective,
    (map_ne_zero_iff _ e.symm.injective).mpr hc, transfer _ _ ?_⟩
  intro K _ φ V hv v mem eq
  have he z : g.toRingHom (e.symm z) = C.val z := congrArg C.val (e.apply_symm_apply z)
  rw [he] at eq
  have ok z : φ (C.val z) ∈ V := by rw [← he]; exact hv _
  have onS (b : s) : φ b ∈ V := by
    have ai : φ (a b • b.val) ∈ V :=
      (RingHom.isIntegralElem_iff_valuative (algebraMap C B) _).mp (hmul b) K φ V ok
    rw [Algebra.smul_def, map_mul, mul_comm] at ai
    obtain ⟨w,hw⟩ : a b ∣ c := Finset.dvd_prod_of_mem _ (Finset.mem_univ b)
    rw [← mul_one (φ b), ← eq, hw, map_mul, map_mul, ← mul_assoc, ← mul_assoc]
    exact mul_mem (mul_mem ai (ok w)) mem
  let T : Subalgebra A B :=
    { V.toSubring.comap φ with algebraMap_mem' := fun x => ok (algebraMap A C x) }
  have le : adjoin A s ≤ T := adjoin_le (fun x hx => onS ⟨x,hx⟩)
  exact fun b => (RingHom.isIntegralElem_iff_valuative _ _).mp
    (show (algebraMap (adjoin A s) B).IsIntegralElem b from hs b) K φ V (fun x => le x.2)

end OAI.NumberTheory.Langlands.Algebra.FiniteExpansion
