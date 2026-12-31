module

public import OAI.AlgebraicGeometry.Langlands.CFF.RR
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.FieldTheory.Perfect

/-! # Constant field Frobenius twist -/

@[expose] public section

noncomputable section
open IntermediateField Set

namespace OAI.AlgebraicGeometry.Langlands.CFF

variable {k F : Type*} [Field k] [Field F] [Algebra k F] [Curve k F]

theorem ess : Algebra.EssFiniteType k F := by
  obtain ⟨t, _, _⟩ := Curve.exists_gen (k := k) (F := F)
  have : Algebra.EssFiniteType k k⟮t⟯ := essFiniteType_iff.mpr
    (fg_adjoin_of_finite (finite_singleton t))
  exact Algebra.EssFiniteType.comp k k⟮t⟯ F

variable (p : ℕ)

/-- Ground field locally finite. -/
def LocalFinite (k : Type*) [Field k] : Prop :=
  ∀ x : k, ∃ n : ℕ, 0 < n ∧ x ^ (p ^ n) = x

private theorem period_mul {x : k} {n : ℕ} (h : x ^ (p ^ n) = x) (m : ℕ) :
    x ^ (p ^ (n * m)) = x := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.mul_succ, pow_add, pow_mul, ih, h]

theorem LocalFinite.period (h : LocalFinite p k) {S : Set k} (hs : S.Finite) :
    ∃ n : ℕ, 0 < n ∧ ∀ x ∈ S, x ^ (p ^ n) = x := by
  induction S, hs using Finite.induction_on with
  | empty => exact ⟨1, by decide, by simp⟩
  | @insert a s _ _ ih =>
    obtain ⟨m, hm, ha⟩ := h a
    obtain ⟨n, hn, he⟩ := ih
    refine ⟨m * n, mul_pos hm hn, ?_⟩
    rintro x (rfl | hx)
    · exact period_mul p ha n
    · rw [mul_comm]; exact period_mul p (he x hx) m

variable [IsAlgClosed k] [Fact p.Prime] [CharP k p]

open MvPolynomial

private theorem quotient_twist (h : LocalFinite p k)
    {ι R : Type*} [Finite ι] [CommRing R] (f : MvPolynomial ι k →+* R)
    (hf : Function.Surjective f) :
    ∃ n : ℕ, 0 < n ∧ ∃ σ : R ≃+* R,
      ∀ P, σ (f P) = f (mapEquiv ι (iterateFrobeniusEquiv k p n) P) := by
  obtain ⟨s, hs⟩ := IsNoetherian.noetherian (RingHom.ker f)
  change Ideal.span (s : Set (MvPolynomial ι k)) = _ at hs
  let A := ⋃ P ∈ (s : Set (MvPolynomial ι k)), (fun m ↦ P.coeff m) '' (P.support : Set (ι →₀ ℕ))
  have hA : A.Finite := s.finite_toSet.biUnion (fun P _ ↦ P.support.finite_toSet.image _)
  obtain ⟨n, hn, he⟩ := h.period p hA
  let τ := mapEquiv ι (iterateFrobeniusEquiv k p n)
  have hp (P) (hP : P ∈ s) : τ P = P := by
    ext m
    simp only [τ, mapEquiv_apply, coeff_map, RingEquiv.coe_toRingHom, iterateFrobeniusEquiv_apply,
      iterateFrobenius_def]
    by_cases hm : P.coeff m = 0
    · simp [hm, (Fact.out (p := p.Prime)).ne_zero]
    exact he _ (mem_biUnion hP (mem_image_of_mem _ (mem_support_iff.mpr hm)))
  have mono (e : MvPolynomial ι k ≃+* MvPolynomial ι k) (he : ∀ P ∈ s, e P = P) :
      RingHom.ker f ≤ RingHom.ker (f.comp e.toRingHom) := by
    rw [← hs]
    apply Ideal.span_le.mpr
    intro P hP
    change e P ∈ RingHom.ker f
    rw [he _ hP, ← hs]
    exact Ideal.subset_span hP
  let g := f.liftOfSurjective hf ⟨_, mono τ hp⟩
  have hg (P) : g (f P) = f (τ P) := RingHom.liftOfSurjective_comp_apply f hf _ _
  have bi : Function.Bijective g := by
    constructor
    · rw [injective_iff_map_eq_zero]
      rintro x
      obtain ⟨P, rfl⟩ := hf x
      rw [hg]
      intro (h : τ P ∈ RingHom.ker f)
      have : f (τ.symm (τ P)) = 0 := mono τ.symm (fun _ hP ↦ τ.symm_apply_eq.mpr (hp _ hP).symm) h
      simpa using this
    · intro x
      obtain ⟨P, rfl⟩ := hf x
      exact ⟨f (τ.symm P), by rw [hg, τ.apply_symm_apply]⟩
  exact ⟨n, hn, RingEquiv.ofBijective g bi, hg⟩

theorem twist (h : LocalFinite p k) (s : Finset F) :
    ∃ n : ℕ, 0 < n ∧ ∃ σ : F ≃+* F,
      (∀ a : k, σ (algebraMap k F a) = algebraMap k F (a ^ (p ^ n))) ∧
      ∀ x ∈ s, σ x = x := by
  classical
  obtain ⟨u, hu⟩ := fg_top_iff.mpr (ess (k := k) (F := F))
  let v := s ∪ u
  let f := aeval (R := k) (fun x : v ↦ x.val)
  let R := f.range
  have : IsFractionRing R F := by
    refine IsFractionRing.of_field R F fun x ↦ ?_
    have hx : x ∈ adjoin k (range (fun i : v ↦ i.val)) := by
      refine adjoin.mono k (u : Set F) _ ?_ (by rw [hu]; exact mem_top)
      exact fun y hy ↦ ⟨⟨y, Finset.mem_union_right _ hy⟩, rfl⟩
    rw [mem_adjoin_iff_div, ← aeval_range] at hx
    obtain ⟨a, ha, b, hb, rfl⟩ := hx
    exact ⟨⟨a, ha⟩, ⟨b, hb⟩, rfl⟩
  obtain ⟨n, hn, τ, hτ⟩ := quotient_twist p h f.rangeRestrict.toRingHom f.rangeRestrict_surjective
  let σ : F ≃+* F := IsFractionRing.ringEquivOfRingEquiv τ
  have hσ (P) : σ (f P) = f (mapEquiv _ (iterateFrobeniusEquiv k p n) P) := by
    exact (IsFractionRing.ringEquivOfRingEquiv_algebraMap (K := F) (L := F) τ
      (f.rangeRestrict P)).trans (congrArg (algebraMap R F) (hτ P))
  refine ⟨n, hn, σ, fun a ↦ ?_, fun x hx ↦ ?_⟩
  · simpa only [f, mapEquiv_apply, map_C, aeval_C, RingEquiv.coe_toRingHom,
      iterateFrobeniusEquiv_apply, iterateFrobenius_def] using hσ (C a)
  · simpa only [f, mapEquiv_apply, map_X, aeval_X] using hσ (X ⟨x, Finset.mem_union_left _ hx⟩)

end OAI.AlgebraicGeometry.Langlands.CFF
