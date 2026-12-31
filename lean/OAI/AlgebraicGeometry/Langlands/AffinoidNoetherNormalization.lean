module

public import OAI.AlgebraicGeometry.Langlands.Affinoid.Defs
public import Mathlib.RingTheory.Noetherian.Defs
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.Polynomial.Basic
import OAI.AlgebraicGeometry.Langlands.TateAlg.Weierstrass
import OAI.AlgebraicGeometry.Langlands.TateAlg.Shear
import OAI.AlgebraicGeometry.Langlands.TateAlg.TateSplit

/-!
# Noether normalization for strict affinoid algebras
-/

public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands

namespace TateAlg

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K]

private lemma finite_of_distinguished
    {R : Type*} [NormedCommRing R] [IsUltrametricDist R]
    [NormOneClass R] [CompleteSpace R]
    {A : Type*} [CommRing A] (f : TateAlg Unit R →+* A)
    (hs : Function.Surjective f) {x : TateAlg Unit R} {n : ℕ}
    (hx : Distinguished n x) (hf : f x = 0) :
    (f.comp (algebraMap R _)).Finite := by
  let := (f.comp (algebraMap R _)).toAlgebra
  change Module.Finite R A
  let g : TateAlg Unit R →ₐ[R] A := { f with commutes' := fun _ => rfl }
  have : Module.Finite R (Polynomial.degreeLT R n) :=
    Module.Finite.equiv (Polynomial.degreeLTEquiv R n).symm
  apply Module.Finite.of_surjective
    ((g.comp ofPolynomial).toLinearMap.comp (Polynomial.degreeLT R n).subtype)
  intro y
  obtain ⟨z, rfl⟩ := hs y
  obtain ⟨q, r, rfl, hr⟩ := hx.exists_division z
  refine ⟨⟨r, Polynomial.mem_degreeLT.mpr hr⟩, ?_⟩
  rw [map_add, map_mul, hf, mul_zero, zero_add]
  rfl

variable {A : Type*} [CommRing A] [Algebra K A]

private lemma step {n : ℕ} (f : TateAlg (Fin (n+1)) K →ₐ[K] A)
    (hf : f.Finite) (hn : ¬Function.Injective f) :
    ∃ g : TateAlg (Fin n) K →ₐ[K] TateAlg (Fin (n+1)) K,
      (∀ y, ‖g y‖ = ‖y‖) ∧ (f.comp g).Finite := by
  obtain ⟨x, hx, hfx⟩ : ∃ x, x ≠ 0 ∧ f x = 0 := by
    unfold Function.Injective at hn
    push Not at hn
    obtain ⟨a,b,h,e⟩ := hn
    exact ⟨a - b, sub_ne_zero.mpr e, by rw [map_sub, h, sub_self]⟩
  obtain ⟨e,c,m,he,-,hd⟩ := exists_distinguished hx
  let g := e.symm.toAlgHom.comp (IsScalarTower.toAlgHom K (TateAlg (Fin n) K) _)
  have hg (y) : ‖g y‖ = ‖y‖ := by
    rw [← he (g y)]
    change ‖e (e.symm (algebraMap _ _ y))‖ = _
    rw [AlgEquiv.apply_symm_apply, norm_algebraMap]
  refine ⟨g, hg, ?_⟩
  have hfin : f.range.val.Finite :=
    AlgHom.Finite.of_comp_finite (f := f.rangeRestrict) hf
  suffices (f.rangeRestrict.comp g).Finite from hfin.comp this
  exact finite_of_distinguished
    (f.rangeRestrict.comp e.symm.toAlgHom).toRingHom
    (f.rangeRestrict_surjective.comp e.symm.surjective) hd
    (Subtype.ext (by
      change f (e.symm (e _)) = 0
      rw [AlgEquiv.symm_apply_apply, map_smul, hfx, smul_zero]))

/-- Noether normalization subordinate to a chosen finite presentation. -/
lemma normalization [Nontrivial A] {n : ℕ} (f : TateAlg (Fin n) K →ₐ[K] A) (hf : f.Finite) :
    ∃ (d : ℕ) (g : TateAlg (Fin d) K →ₐ[K] TateAlg (Fin n) K), d ≤ n ∧
      (d = n → Function.Injective f) ∧ (∀ y, ‖g y‖ = ‖y‖) ∧
      (f.comp g).Finite ∧ Function.Injective (f.comp g) := by
  induction n with
  | zero =>
    have hi : Function.Injective f := by
      intro a b h
      obtain ⟨a,rfl⟩ := surjective_algebraMap a
      obtain ⟨b,rfl⟩ := surjective_algebraMap b
      rw [AlgHom.commutes, AlgHom.commutes] at h
      rw [(algebraMap K A).injective h]
    exact ⟨_, .id _ _, le_rfl, fun _ => hi, fun _ => rfl, hf, hi⟩
  | succ n ih =>
    by_cases hi : Function.Injective f
    · exact ⟨_, .id _ _, le_rfl, fun _ => hi, fun _ => rfl, hf, hi⟩
    obtain ⟨g, hg, hf'⟩ := step f hf hi
    obtain ⟨d,l,hd,-,hl,hfin,hinj⟩ := ih _ hf'
    have hd' := Nat.lt_succ_of_le hd
    exact ⟨d, g.comp l, hd'.le, fun he => (hd'.ne he).elim,
      fun y => (hg _).trans (hl y), hfin, hinj⟩

private lemma noetherian_of_principal_quotients {R : Type*} [CommRing R]
    (h : ∀ x : R, x ≠ 0 → IsNoetherian R (R ⧸ Ideal.span {x})) :
    IsNoetherianRing R := by
  rw [isNoetherianRing_iff_ideal_fg]
  intro I
  obtain rfl | hI := eq_or_ne I ⊥
  · exact Submodule.fg_bot
  obtain ⟨x, hxI, hx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  have := h x hx
  refine Submodule.fg_of_fg_map_of_fg_inf_ker (Ideal.span {x}).mkQ
    (IsNoetherian.noetherian _) ?_
  have hle : Ideal.span {x} ≤ I := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hxI)
  rw [Submodule.ker_mkQ, inf_eq_right.mpr hle]
  exact Submodule.fg_span_singleton x

lemma isNoetherianRing_fin (n : ℕ) : IsNoetherianRing (TateAlg (Fin n) K) := by
  induction n with
  | zero => exact isNoetherianRing_of_surjective K _ _ surjective_algebraMap
  | succ n ih =>
    apply noetherian_of_principal_quotients
    intro x hx
    let I := Ideal.span {x}
    let f := Ideal.Quotient.mkₐ K I
    have hn : ¬Function.Injective f := by
      have h : f x = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
        (Ideal.subset_span (Set.mem_singleton x))
      exact fun hi => hx (hi (h.trans (map_zero f).symm))
    obtain ⟨g, -, hg⟩ := step f (.of_surjective _ Ideal.Quotient.mk_surjective) hn
    let := g.toRingHom.toAlgebra
    have hfin : Module.Finite (TateAlg (Fin n) K) (TateAlg (Fin (n+1)) K ⧸ I) := hg
    exact isNoetherian_of_tower (TateAlg (Fin n) K) inferInstance

instance {σ : Type*} [Finite σ] : IsNoetherianRing (TateAlg σ K) := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin σ
  have := isNoetherianRing_fin (K := K) n
  exact isNoetherianRing_of_surjective _ _
    (renameEquiv K e.symm).toAlgHom.toRingHom (renameEquiv K e.symm).surjective

end TateAlg

namespace Affinoid

variable (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    (A : Type*) [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A]
    [CompleteSpace A] [Affinoid K A]

include K in
lemma isNoetherianRing : IsNoetherianRing A := by
  obtain ⟨n,f,-,hs⟩ := Affinoid.presentation (K := K) (A := A)
  exact isNoetherianRing_of_surjective _ _ f.toRingHom hs

lemma normalization [Nontrivial A] :
    ∃ (n : ℕ) (f : TateAlg (Fin n) K →ₐ[K] A), f.Finite ∧ Function.Injective f := by
  obtain ⟨m,g,-,hs⟩ := Affinoid.presentation (K := K) (A := A)
  obtain ⟨n,p,-,-,-,hf,hi⟩ := TateAlg.normalization g (.of_surjective g hs)
  exact ⟨n, g.comp p, hf, hi⟩

end Affinoid
end OAI.AlgebraicGeometry.Langlands
