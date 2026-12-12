import Mathlib.Algebra.MvPolynomial.PDeriv
import OAI.RepresentationTheory.Graded.CobarDifferential

/-!
Free coordinate functions give a basis for the cotangent space with explicit dual functionals.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

open scoped Classical

namespace JetCharts.CotangentBasis
open OAI.Algebra.BigradedComplex OAI.RepresentationTheory.Graded OAI.RepresentationTheory.Algebraic
  Module MvPolynomial

variable {N I : Type} [Group N] {R : DilationGroup N}
  (e : MvPolynomial I ℂ ≃ₐ[ℂ] R.O)

lemma exists_dual_functional (i : I) :
    ∃ l : R.Generators True →ₗ[ℂ] ℂ,
      ∀ j : I, l (R.generator True (e (X j))) = if j = i then 1 else 0 := by
  let ε := (ev 1).comp e.toAlgHom
  let d : R.O →ₗ[ℂ] ℂ := ε.toLinearMap ∘ₗ (pderiv i).toLinearMap ∘ₗ e.symm.toLinearMap
  have de (p) : d (e p) = ε ((pderiv i) p) := by
    change ε ((pderiv i) (e.symm (e p))) = _
    rw [e.symm_apply_apply]
  have h : R.Normalized True d := {
    one := by rw [←map_one e,de]; simp
    mul _ f g := by
      obtain ⟨p, rfl⟩ := e.surjective f
      obtain ⟨q, rfl⟩ := e.surjective g
      rw [←map_mul, de, de, de, Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul,
          map_mul]
      rfl }
  obtain ⟨l, eq⟩ := h.factor
  refine ⟨l, fun j => ?_⟩
  rw [eq, de]
  by_cases h : j = i
  · rw [ite_eq_left h, h, pderiv_X_self, map_one]
  · rw [ite_eq_right h, pderiv_X_of_ne h, map_zero]

lemma independent :
    LinearIndependent ℂ (fun j => R.generator True (e (X j))) := by
  rw [linearIndependent_iff']
  intro s c h i hi
  obtain ⟨l, hl⟩ := exists_dual_functional e i
  simpa [hl, hi] using congrArg l h

lemma span :
    ⊤ ≤ Submodule.span ℂ (Set.range fun j => R.generator True (e (X j))) := by
  rintro x -
  obtain ⟨f, rfl⟩ := R.generator_surj True x
  obtain ⟨p, rfl⟩ := e.surjective f
  induction p using MvPolynomial.induction_on with
  | C z =>
    change R.generator True (e (algebraMap ℂ _ z)) ∈ _
    rw [AlgEquiv.commutes, Algebra.algebraMap_eq_smul_one, map_smul,
        (R.normalized_generator True).one]
    simp
  | add _ _ i j =>
    rw [map_add, map_add]
    exact Submodule.add_mem _ i j
  | mul_X _ j i =>
    rw [map_mul, (R.normalized_generator True).mul trivial]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩))
      (Submodule.smul_mem _ _ i)

def basis : Basis I ℂ (R.Generators True) :=
  Basis.mk (independent e) (span e)

lemma basis_at (i) : basis e i = R.generator True (e (X i)) := by
  rw [basis, Basis.mk_apply]

end JetCharts.CotangentBasis

end

end OAI.Geometry.ExoticSphere
