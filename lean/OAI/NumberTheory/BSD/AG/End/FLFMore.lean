module
public import OAI.NumberTheory.BSD.AG.End.FLF
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic

import Mathlib.RingTheory.LocalProperties.FinitePresentation
import Mathlib.RingTheory.Flat.Rank
import Mathlib.RingTheory.Artinian.Module

/-!
# More on finite locally free modules of constant rank

Local criterion, transitivity of restriction of scalars, and fiberwise criteria.
-/

public section

set_option autoImplicit false

namespace OAI.NumberTheory.BSD.AG.FLF

open scoped TensorProduct

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] {M N : Type*}
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] {m n : ℕ}

theorem finitePresentation (h : FLF R M m) : Module.FinitePresentation R M := by
  have := h.finite
  have := h.projective
  exact Module.finitePresentation_of_projective ..

theorem nontrivial [Nontrivial R] (h : FLF R M m) (pos : 0 < m) : Nontrivial M := by
  rcases subsingleton_or_nontrivial M with h' | h'
  · exact absurd (h.uniq zero) pos.ne'
  exact h'

theorem faithfullyFlat (h : FLF R M m) (pos : 0 < m) : Module.FaithfullyFlat R M := by
  rw [Module.faithfullyFlat_iff]
  refine ⟨h.flat, fun p hp => Submodule.Quotient.nontrivial_iff.mp ?_⟩
  have := (h.baseChange (R ⧸ p)).nontrivial pos
  exact (TensorProduct.quotTensorEquivQuotSMul M p).injective.nontrivial

theorem algebraMap_injective (h : FLF R S m) (pos : 0 < m) :
    Function.Injective (algebraMap R S) := by
  have := h.flat
  have := h.finite
  rw [← Module.rankAtStalk_pos_iff_algebraMap_injective]
  intro p
  rw [h.rank]
  exact pos

theorem algebraMap_bijective (h : FLF R S 1) : Function.Bijective (algebraMap R S) := by
  have := h.flat
  have := h.finite
  exact Module.algebraMap_bijective_of_rankAtStalk (funext h.rank)

theorem basis_semilocal [Finite (MaximalSpectrum R)] (h : FLF R M m) :
    Nonempty (Module.Basis (Fin m) R M) := by
  have := h.flat
  have := h.finite
  refine Module.nonempty_basis_of_flat_of_finrank_eq _ _ _ fun p => ?_
  let := Ideal.Quotient.field p.asIdeal
  exact (h.baseChange _).finrank

private theorem span_eq {s : Set R}
    (h : ∀ p : PrimeSpectrum R, ∃ x ∈ s, x ∉ p.asIdeal) : Ideal.span s = ⊤ := by
  by_contra ne
  obtain ⟨p, hp, hle⟩ := Ideal.exists_le_maximal _ ne
  obtain ⟨x, hx, he⟩ := h ⟨p, hp.isPrime⟩
  exact he (hle (Ideal.subset_span hx))

theorem of_localized (h : ∀ p : PrimeSpectrum R, ∃ x ∉ p.asIdeal,
    FLF (Localization.Away x) (LocalizedModule.Away x M) m) : FLF R M m := by
  let s : Set R := {x | FLF (Localization.Away x) (LocalizedModule.Away x M) m}
  have : Module.FinitePresentation R M := by
    refine Module.FinitePresentation.of_localizationSpan s (span_eq fun p => ?_)
      (fun x => finitePresentation x.property)
    obtain ⟨x, hx, hx'⟩ := h p
    exact ⟨x, hx', hx⟩
  have proj : Module.Projective R M := by
    rw [← Module.freeLocus_eq_univ_iff, Set.eq_univ_iff_forall]
    intro p
    obtain ⟨x, hx, hx'⟩ := h p
    exact Module.basicOpen_subset_freeLocus_iff.mpr hx'.projective hx
  refine ⟨inferInstance, proj, fun p => ?_⟩
  obtain ⟨x, hx, hx'⟩ := h p
  obtain ⟨q, rfl⟩ : p ∈ Set.range (PrimeSpectrum.comap (algebraMap R (Localization.Away x))) := by
    rw [PrimeSpectrum.localization_away_comap_range _ x]
    exact hx
  exact (Module.rankAtStalk_isBaseChange (LocalizedModule.isBaseChange _ M) q).symm.trans
    (hx'.rank _)

theorem of_local (h : ∀ p : PrimeSpectrum R, ∃ x ∉ p.asIdeal,
    FLF (Localization.Away x) (Localization.Away x ⊗[R] M) m) : FLF R M m := by
  apply of_localized
  intro p
  obtain ⟨x, hx, hx'⟩ := h p
  exact ⟨x, hx, hx'.equiv (LocalizedModule.equivTensorProduct _ _).symm⟩

theorem of_flat [Module.Flat R M] [Module.Finite R M]
    (rk : ∀ p : PrimeSpectrum R, Module.rankAtStalk M p = m) : FLF R M m := by
  apply of_localized
  intro p
  obtain ⟨x, hx, hx'⟩ :=
    Module.Free.away_of_finite_of_flat_of_rankAtStalk_constant M p.asIdeal
      (fun _ _ => (rk _).trans (rk _).symm)
  exact ⟨x, hx, inferInstance, inferInstance, fun q =>
    (Module.rankAtStalk_isBaseChange (LocalizedModule.isBaseChange _ M) q).trans (rk _)⟩

theorem basis_free [Module.Free R M] (h : FLF R M m) :
    Nonempty (Module.Basis (Fin m) R M) := by
  rcases subsingleton_or_nontrivial R with hR|hR
  · exact h.basis_semilocal
  have := h.finite
  exact ⟨Module.finBasisOfFinrankEq R M h.finrank_of_free⟩

theorem basis_local (h : FLF R M m) (p : PrimeSpectrum R) :
    ∃ x ∉ p.asIdeal, Nonempty (Module.Basis (Fin m) (Localization.Away x)
      (Localization.Away x ⊗[R] M)) := by
  have := h.flat
  have := h.finite
  obtain ⟨x, hx, hx'⟩ :=
    Module.Free.away_of_finite_of_flat_of_rankAtStalk_constant M p.asIdeal
      (fun _ _ => (h.rank _).trans (h.rank _).symm)
  have := Module.Free.of_equiv (LocalizedModule.equivTensorProduct (Submonoid.powers x) M)
  exact ⟨x, hx, (h.baseChange _).basis_free⟩

section
variable [Module S M] [IsScalarTower R S M]

attribute [local instance] Algebra.TensorProduct.rightAlgebra in
private theorem trans_fiber (h : FLF R S m) (h' : FLF S M n)
    (K : Type*) [Field K] [Algebra R K] : Module.finrank K (K ⊗[R] M) = m * n := by
  let B := K ⊗[R] S
  have hB : FLF K B m := h.baseChange _
  have := hB.finite
  have := IsArtinianRing.of_finite K B
  obtain ⟨b⟩ := (h'.baseChange B).basis_semilocal
  let b' := (hB.basis.smulTower b).map (Algebra.IsPushout.cancelBaseChange R K S B M)
  rw [Module.finrank_eq_nat_card_basis b']
  simp

theorem trans (h : FLF R S m) (h' : FLF S M n) : FLF R M (m * n) := by
  have := h.finite
  have := h'.finite
  have := h.flat
  have := h'.flat
  have : Module.Finite R M := Module.Finite.trans S M
  have : Module.Flat R M := Module.Flat.trans R S M
  apply of_flat
  intro p
  rw [Module.rankAtStalk_eq]
  exact trans_fiber h h' p.asIdeal.ResidueField

end

theorem of_stalk [Module.Finite R M]
    (h : ∀ p : PrimeSpectrum R, FLF (Localization.AtPrime p.asIdeal)
      (Localization.AtPrime p.asIdeal ⊗[R] M) m) : FLF R M m := by
  have : Module.Flat R M := by
    refine Module.flat_of_isLocalized_maximal R M _
      (fun p _ => TensorProduct.mk R (Localization.AtPrime p) M 1) ?_
    intro p _
    have := (h ⟨p, inferInstance⟩).flat
    exact Module.Flat.trans R (Localization.AtPrime p) _
  apply of_flat
  intro p
  rw [Module.rankAtStalk_eq_finrank_tensorProduct]
  exact (h p).finrank

theorem of_prod (h : FLF R M m) (h' : FLF R (M × N) n) : FLF R N (n - m) := by
  have := h.finite
  have := h.flat
  have := h'.finite
  have := h'.flat
  have : Module.Finite R N := Module.Finite.of_surjective (LinearMap.snd R M N)
    (fun x => ⟨(0, x), rfl⟩)
  have : Module.Flat R N := Module.Flat.of_retract (LinearMap.inr R M N) (LinearMap.snd R M N) rfl
  apply of_flat
  intro p
  rw [← h'.rank p, Module.rankAtStalk_prod, Pi.add_apply, h.rank, Nat.add_sub_cancel_left]

open Function

variable {P : Type*} [AddCommGroup P] [Module R P]
  {f : M →ₗ[R] N} {g : N →ₗ[R] P}

theorem extension (h : FLF R M m) (h' : FLF R P n) (hf : Injective f)
    (hex : Exact f g) (hg : Surjective g) : FLF R N (m+n) := by
  have := h'.projective
  obtain ⟨e, -, -⟩ := (hex.split_tfae'.out 1 3 rfl rfl).mp ⟨hf, Module.projective_lifting_property _ _ hg⟩
  exact (h.prod h').equiv e.symm

theorem kernel (h : FLF R N n) (h' : FLF R P m) (hf : Injective f)
    (hex : Exact f g) (hg : Surjective g) : FLF R M (n-m) := by
  have := h'.projective
  obtain ⟨e, -, -⟩ := (hex.split_tfae'.out 1 3 rfl rfl).mp ⟨hf, Module.projective_lifting_property _ _ hg⟩
  exact h'.of_prod (h.equiv (e.trans (LinearEquiv.prodComm ..)))

theorem cokernel_of_split (h : FLF R M m) (h' : FLF R N n)
    (hf : ∃ k, k ∘ₗ f = LinearMap.id)
    (hex : Exact f g) (hg : Surjective g) : FLF R P (n-m) := by
  obtain ⟨e, -, -⟩ := (hex.split_tfae'.out 2 3 rfl rfl).mp ⟨hg, hf⟩
  exact h.of_prod (h'.equiv e)

private theorem split_stalk (h : FLF R M m) (h' : FLF R N n)
    (p : Ideal R) [p.IsPrime] (hf : Injective (f.baseChange p.ResidueField)) :
    ∃ k, k ∘ₗ f.baseChange (Localization.AtPrime p) = LinearMap.id := by
  have := h.finite
  have := h'.finite
  have := (h'.baseChange (Localization.AtPrime p)).free
  rw [IsLocalRing.split_injective_iff_lTensor_residueField_injective]
  change Injective ((f.baseChange _).baseChange p.ResidueField)
  rw [LinearMap.baseChange_baseChange, LinearMap.coe_comp, LinearMap.coe_comp]
  exact LinearEquiv.injective _ |>.comp (hf.comp (LinearEquiv.injective _))

/-- Fiberwise injectivity implies injectivity. -/
theorem injective (h : FLF R M m) (h' : FLF R N n)
    (hf : ∀ p : PrimeSpectrum R, Injective (f.baseChange p.asIdeal.ResidueField)) :
    Injective f := by
  intro x y hxy
  refine Module.eq_of_localization_maximal _
    (fun p _ => TensorProduct.mk R (Localization.AtPrime p) M 1) _ _ ?_
  intro p _
  obtain ⟨k, hk⟩ := split_stalk h h' p (hf ⟨p, inferInstance⟩)
  have hinj : Injective (f.baseChange (Localization.AtPrime p)) :=
    HasLeftInverse.injective ⟨k, LinearMap.congr_fun hk⟩
  apply hinj
  simp [hxy]

/-- A fiberwise injection has finite locally free cokernel. -/
theorem cokernel (h : FLF R M m) (h' : FLF R N n)
    (hf : ∀ p : PrimeSpectrum R, Injective (f.baseChange p.asIdeal.ResidueField))
    (hex : Exact f g) (hg : Surjective g) : FLF R P (n-m) := by
  have := h'.finite
  have := Module.Finite.of_surjective g hg
  apply of_stalk
  intro p
  exact cokernel_of_split (g := g.baseChange (Localization.AtPrime p.asIdeal)) (h.baseChange _) (h'.baseChange _)
    (split_stalk h h' _ (hf p))
    (Module.Flat.lTensor_exact (Localization.AtPrime p.asIdeal) hex) (LinearMap.baseChange_surjective _ hg)

theorem split (h : FLF R M m) (h' : FLF R N n)
    (hf : ∀ p : PrimeSpectrum R, Injective (f.baseChange p.asIdeal.ResidueField)) :
    ∃ k, k ∘ₗ f = LinearMap.id := by
  have := (h.cokernel h' hf f.exact_map_mkQ_range f.range.mkQ_surjective).projective
  exact ((f.exact_map_mkQ_range.split_tfae'.out 1 2 rfl rfl).mp ⟨h.injective h' hf,
    Module.projective_lifting_property _ _ f.range.mkQ_surjective⟩).2

theorem bijective_of_fiber (h : FLF R M m) (h' : FLF R N m)
    (hf : ∀ p : PrimeSpectrum R, Injective (f.baseChange p.asIdeal.ResidueField)) :
    Bijective f := by
  obtain ⟨k, hk⟩ := h.split h' hf
  have linv : LeftInverse k f := LinearMap.congr_fun hk
  have kinj := (h'.bijective h linv.surjective).injective
  exact ⟨linv.injective, fun y => ⟨k y, kinj (linv _)⟩⟩

end OAI.NumberTheory.BSD.AG.FLF
