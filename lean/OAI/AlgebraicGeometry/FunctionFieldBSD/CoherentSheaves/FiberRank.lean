module

public import Mathlib.RingTheory.LocalRing.Module
public import Mathlib.RingTheory.LocalProperties.Projective
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
import Mathlib.RingTheory.LocalProperties.Reduced

/-!
# Constant fiber dimensions and projectivity
-/

public section
open TensorProduct Function

namespace Module

variable {R : Type} [CommRing R] {M N F : Type}
  [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]
  [AddCommGroup F] [Module R F]
  {d : ℕ}

section Reduced

variable [IsReduced R]
open _root_.IsLocalRing

lemma free_of_fiber_dim [IsLocalRing R] [Module.Finite R M]
    (h : ∀ (k : Type) [Field k] [Algebra R k], finrank k (k ⊗[R] M) = d) :
    Free R M := by
  let b := finBasisOfFinrankEq _ _ (h (ResidueField R))
  choose v hv using fun i => mk_surjective R M _ residue_surjective (b i)
  have sp := span_eq_top_of_tmul_eq_basis v b hv
  refine Free.of_basis (Basis.mk ?_ sp.ge)
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  suffices g i ∈ nilradical R from (mem_nilradical.mp this).eq_zero
  rw [nilradical_eq_sInf, Ideal.mem_sInf]
  intro P hP
  have : P.IsPrime := hP
  rw [← Ideal.algebraMap_residueField_eq_zero]
  let k := P.ResidueField
  let f := TensorProduct.mk R k M 1
  have lin : LinearIndependent k (f ∘ v) := by
    refine linearIndependent_of_top_le_span_of_card_eq_finrank ?_ (by rw [h, Fintype.card_fin])
    rw [Set.range_comp, ← Submodule.baseChange_span, sp, Submodule.baseChange_top]
  refine Fintype.linearIndependent_iff.mp lin (algebraMap R k ∘ g) ?_ i
  simp only [comp_apply, algebraMap_smul, ← map_smul, ← map_sum, hg, map_zero]

end Reduced

private lemma proj [FinitePresentation R M]
    (h : ∀ (p : Ideal R) [p.IsMaximal],
      Projective (Localization.AtPrime p) (Localization.AtPrime p ⊗[R] M)) :
    Projective R M :=
  projective_of_localization_maximal' (fun p _ => Localization.AtPrime p)
    (fun p _ => Localization.AtPrime p ⊗[R] M) (fun _ _ => TensorProduct.mk _ _ _ 1)
    (fun p _ => h p)

lemma projective_of_fiber_dim [IsReduced R] [FinitePresentation R M]
    (h : ∀ (k : Type) [Field k] [Algebra R k], finrank k (k ⊗[R] M) = d) :
    Projective R M := by
  refine proj (fun p _ => ?_)
  let A := Localization.AtPrime p
  have : Free A (A ⊗[R] M) := by
    apply free_of_fiber_dim (d := d)
    intro k _ _
    let := Algebra.compHom k (algebraMap R A)
    have : IsScalarTower R A k := .of_algebraMap_eq fun _ => rfl
    rw [(TensorProduct.AlgebraTensorModule.cancelBaseChange R A k k M).finrank_eq, h]
  exact inferInstanceAs (Projective A (A ⊗[R] M))

section

variable [FinitePresentation R M] [FinitePresentation R N] [Module.Finite R F] [Free R F]
  {f : M →ₗ[R] F} {g : F →ₗ[R] N}
open _root_.IsLocalRing

lemma projective_of_fiber_inj (ex : Exact f g) (sur : Surjective g)
    (inj : ∀ (k : Type) [Field k] [Algebra R k],
      (RingHom.ker (algebraMap R k)).IsMaximal → Function.Injective (f.baseChange k)) :
    Projective R M ∧ Projective R N := by
  have aux (p : Ideal R) [p.IsMaximal] :
      let A := Localization.AtPrime p
      Projective A (A ⊗[R] M) ∧ Projective A (A ⊗[R] N) := by
    intro A
    let k := ResidueField A
    have i : Function.Injective ((f.baseChange A).lTensor k) := by
      change Function.Injective ((f.baseChange A).baseChange k)
      rw [LinearMap.baseChange_baseChange]
      simp only [LinearMap.coe_comp, LinearEquiv.coe_coe]
      exact (LinearEquiv.injective _).comp ((inj k (by
        rw [Ideal.ker_algebraMap_residueField]; infer_instance)).comp (LinearEquiv.injective _))
    have := free_of_lTensor_residueField_injective (f.baseChange A) (g.baseChange A)
      (LinearMap.baseChange_surjective A sur) (lTensor_exact A ex sur) i
    obtain ⟨_,e⟩ := (split_injective_iff_lTensor_residueField_injective _).mpr i
    exact ⟨Projective.of_split _ _ e, inferInstance⟩
  exact ⟨proj (fun p _ => (aux p).1), proj (fun p _ => (aux p).2)⟩

/-- Projectivity criterion for both sides of a map into a free module.
The numerical condition says its fiber kernel has dimension d (constant).
-/
lemma projective_of_fiber_ker_dim (ex : Exact f g) (sur : Surjective g)
    (red : IsReduced R ∨ d = 0)
    (h : ∀ (k : Type) [Field k] [Algebra R k],
      (d = 0 → (RingHom.ker (algebraMap R k)).IsMaximal) →
      finrank k (k ⊗[R] M) + finrank k (k ⊗[R] N) =
        d + finrank k (k ⊗[R] F)) :
    Projective R M ∧ Projective R N := by
  by_cases nz : d ≠ 0
  · have := red.resolve_right nz
    have : Projective R (M × N) := by
      apply projective_of_fiber_dim (d := d + finrank R F)
      intro k _ _
      have := (algebraMap R k).domain_nontrivial
      rw [(prodRight R k k M N).finrank_eq, finrank_prod, h k (fun e => (nz e).elim),
        finrank_baseChange]
    exact ⟨Projective.of_split (LinearMap.inl R M N) (LinearMap.fst ..) rfl,
      Projective.of_split (LinearMap.inr R M N) (LinearMap.snd ..) rfl⟩
  · obtain rfl := not_not.mp nz
    refine projective_of_fiber_inj ex sur ?_
    intro k _ _ hk
    have ek : Exact (f.baseChange k) (g.baseChange k) := lTensor_exact k ex sur
    have hf := (f.baseChange k).finrank_range_add_finrank_ker
    have hg := (g.baseChange k).finrank_range_add_finrank_ker
    rw [ek.linearMap_ker_eq,
      LinearMap.range_eq_top.mpr (LinearMap.baseChange_surjective _ sur),
      finrank_top] at hg
    specialize h k (fun _ => hk)
    rw [← LinearMap.ker_eq_bot, ← Submodule.finrank_eq_zero]
    omega

end

lemma projective_of_exact_left [Projective R F] [Projective R N]
    {f : M →ₗ[R] F} {g : F →ₗ[R] N}
    (ex : Exact f g) (inj : Function.Injective f) (sur : Surjective g) :
    Projective R M := by
  obtain ⟨_,e⟩ := ((ex.split_tfae inj sur).out 1 2).mp (projective_lifting_property g _ sur)
  exact Projective.of_split _ _ e

end Module
