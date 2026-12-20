module
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.PrincipalIdealDomainOfPrime
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.LinearAlgebra.TensorProduct.RightExactness

/-! # Extending a trait by algebraic constants: DVR property -/

@[expose] public section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.LocalPoly

open IsLocalRing

variable {O k : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field k]

section
variable (O) {R : Type} [CommRing R] [Algebra O R]

/-- Infinite-free variant of Nakayama: apply linear forms. -/
private lemma zero_of_divisible [Module.Free O R] (P : Submodule O R)
    (t : O) (ht : t ∈ maximalIdeal O)
    (h : ∀ x ∈ P, ∃ y ∈ P, x = t • y) : P = ⊥ := by
  have image (f : R →ₗ[O] O) : P.map f = ⊥ := by
    refine Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (maximalIdeal O) _
      (IsNoetherian.noetherian _) ?_ (jacobson_eq_maximalIdeal _ bot_ne_top).ge
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, rfl⟩ := h _ hx
    rw [map_smul]
    exact Submodule.smul_mem_smul ht ⟨y, hy, rfl⟩
  refine eq_bot_iff.mpr fun x hx => ?_
  change x = 0
  let b := Module.Free.chooseBasis O R
  apply b.repr.injective
  rw [map_zero]
  ext i
  have hi : b.coord i x ∈ P.map (b.coord i) := ⟨_, hx, rfl⟩
  rw [image] at hi
  exact hi

private lemma local_from [Algebra.IsIntegral O R]
    (h : ((maximalIdeal O).map (algebraMap O R)).IsMaximal) : IsLocalRing R := by
  apply of_unique_max_ideal
  refine ⟨_, h, fun I hI => (h.eq_of_le hI.ne_top ?_).symm⟩
  apply Ideal.map_le_iff_le_comap.mpr
  have : (I.comap (algebraMap O R)).IsMaximal :=
    Ideal.isMaximal_under_of_isIntegral_of_isMaximal I
  exact (eq_maximalIdeal this).ge

private lemma dvr [Module.Free O R] [IsLocalRing R]
    (hm : (maximalIdeal O).map (algebraMap O R) = maximalIdeal R)
    {Ω : Type} [Field Ω] (i : R →+* Ω) (hi : Function.Injective (i.comp (algebraMap O R))) :
    Function.Injective i ∧ ∃ _ : IsDomain R, IsDiscreteValuationRing R := by
  obtain ⟨t, ht⟩ := IsDiscreteValuationRing.exists_irreducible O
  have ht' : t ∈ maximalIdeal O := ht.not_isUnit
  let π := algebraMap O R t
  have m : maximalIdeal R = Ideal.span {π} := by
    rw [← hm, ht.maximalIdeal_eq, Ideal.map_span, Set.image_singleton]
  have dichotomy (P : Ideal R) (hp : P.IsPrime) (hn : π ∉ P) : P = ⊥ := by
    suffices P.restrictScalars O = ⊥ from eq_bot_iff.mpr this.le
    apply zero_of_divisible _ _ t ht'
    intro x hx
    have h : x ∈ maximalIdeal R := le_maximalIdeal hp.ne_top hx
    rw [m, Ideal.mem_span_singleton] at h
    obtain ⟨y, rfl⟩ := h
    exact ⟨y, (hp.mem_or_mem hx).resolve_left hn, (Algebra.smul_def ..).symm⟩
  have hπ : π ∉ RingHom.ker i := (map_ne_zero_iff _ hi).mpr ht.ne_zero
  have inj := (RingHom.injective_iff_ker_eq_bot i).mpr (dichotomy _ (RingHom.ker_isPrime i) hπ)
  have dom := Function.Injective.isDomain i inj
  have : IsPrincipalIdealRing R := by
    apply IsPrincipalIdealRing.of_prime_ne_bot
    intro P hp hn
    have h : π ∈ P := by_contra fun h => hn (dichotomy _ hp h)
    exact ⟨⟨π, le_antisymm ((le_maximalIdeal hp.ne_top).trans m.le)
      (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr h))⟩⟩
  refine ⟨inj, dom, { not_a_field' := fun h => hπ ?_ }⟩
  refine (h.le.trans (bot_le (a := RingHom.ker i))) ?_
  rw [m]
  exact Ideal.mem_span_singleton_self _

end

noncomputable section

variable [Algebra k O] (r : O →ₐ[k] k)

open scoped TensorProduct

abbrev constEv :
    O ⊗[k] AlgebraicClosure k →ₐ[k] AlgebraicClosure k :=
  (Algebra.TensorProduct.lid ..).toAlgHom.comp
    (Algebra.TensorProduct.map r (AlgHom.id k _))

omit [IsDomain O] [IsDiscreteValuationRing O] in
lemma constEv_tmul (x : O) (y : AlgebraicClosure k) :
    constEv r (x ⊗ₜ y) = algebraMap k _ (r x) * y := by
  simp [constEv, Algebra.smul_def]

omit [IsDomain O] [IsDiscreteValuationRing O] in
lemma constEv_surj : Function.Surjective (constEv r) := fun y =>
  ⟨1 ⊗ₜ y, by simp [constEv_tmul]⟩

lemma constEv_ker : RingHom.ker (constEv r) = (maximalIdeal O).map (algebraMap O _) := by
  have surj : Function.Surjective r := fun x => ⟨_, r.commutes x⟩
  let f := Algebra.TensorProduct.map r (AlgHom.id k (AlgebraicClosure k))
  calc
    _ = RingHom.ker f :=
      RingHom.ker_comp_of_injective f.toRingHom
        (f := (Algebra.TensorProduct.lid k _).toAlgHom.toRingHom)
        (Algebra.TensorProduct.lid k _).injective
    _ = _ := by
      have hr : RingHom.ker r = maximalIdeal O := ker_eq_maximalIdeal r.toRingHom surj
      have h : RingHom.ker (AlgHom.id k (AlgebraicClosure k)) = ⊥ :=
        (RingHom.injective_iff_ker_eq_bot _).mp fun _ _ e => e
      rw [Algebra.TensorProduct.map_ker _ _ surj Function.surjective_id, h, hr,
        Ideal.map_bot, sup_bot_eq]
      rfl

include r in
lemma constDVR {Ω : Type} [Field Ω] (i : O ⊗[k] AlgebraicClosure k →+* Ω)
    (hi : Function.Injective (i.comp (algebraMap O _))) :
    Function.Injective i ∧
    ∃ _ : IsDomain (O ⊗[k] AlgebraicClosure k),
      IsDiscreteValuationRing (O ⊗[k] AlgebraicClosure k) := by
  have h := RingHom.ker_isMaximal_of_surjective _ (constEv_surj r)
  rw [constEv_ker] at h
  have := local_from O h
  exact dvr O (eq_maximalIdeal h) i hi

end

end OAI.AlgebraicGeometry.FunctionFieldBSD.LocalPoly
