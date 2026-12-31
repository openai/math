module

public import OAI.LinearAlgebra.Langlands.Complexif.ComplexificationBasic
public import Mathlib.LinearAlgebra.Determinant

/-!
# Linear algebra of complexification
-/

@[expose] public section
noncomputable section

open Module

namespace OAI.LinearAlgebra.Langlands.Complexif

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
  {ι : Type*}

/-- Real linear equivalence to pairs. -/
def pairLinear : Complexif E ≃ₗ[ℝ] E × E where
  toEquiv := pair
  map_add' _ _ := rfl
  map_smul' _ _ := Prod.ext (real_smul_re ..) (real_smul_im ..)

lemma map_incl (f : E →ₗ[ℝ] F) (x : E) :
    map f (incl x) = incl (f x) := by ext <;> simp

lemma linearIndependent {v : ι → E} (h : LinearIndependent ℝ v) :
    LinearIndependent ℂ (fun i ↦ incl (v i)) := by
  rw [linearIndependent_iff'] at *
  intro s g hg i hi
  have h₁ := congrArg reLM hg
  have h₂ := congrArg imLM hg
  simp only [map_sum, map_zero] at h₁ h₂
  change ∑ j ∈ s, (g j • incl (v j)).re = 0 at h₁
  change ∑ j ∈ s, (g j • incl (v j)).im = 0 at h₂
  simp only [smul_re, incl_re, incl_im, smul_zero, sub_zero, smul_im, zero_add] at h₁ h₂
  exact Complex.ext (h s _ h₁ i hi) (h s _ h₂ i hi)

/-- Complexification of a basis. -/
def basis (b : Basis ι ℝ E) : Basis ι ℂ (Complexif E) :=
  Basis.mk (linearIndependent b.linearIndependent) (by
    let S := Submodule.span ℂ (Set.range fun i ↦ incl (b i))
    have h : ⊤ ≤ (S.restrictScalars ℝ).comap incl := by
      rw [← b.span_eq, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact Submodule.subset_span (Set.mem_range_self i)
    intro z _
    rw [← z.re_add_im]
    exact S.add_mem (h trivial) (S.smul_mem _ (h trivial)))

lemma basis_apply (b : Basis ι ℝ E) (i) : basis b i = incl (b i) :=
  Basis.mk_apply ..

lemma repr_incl (b : Basis ι ℝ E) (x : E) (i) :
    (basis b).repr (incl x) i = b.repr x i := by
  classical
  have : (((basis b).coord i).restrictScalars ℝ).comp incl =
      (Algebra.linearMap ℝ ℂ).comp (b.coord i) := by
    refine b.ext fun j ↦ ?_
    change (basis b).repr (incl (b j)) i = b.repr (b j) i
    rw [← basis_apply, Basis.repr_self, Basis.repr_self]
    simp only [Finsupp.single_apply, apply_ite Complex.ofReal, Complex.ofReal_one,
      Complex.ofReal_zero]
  exact DFunLike.congr_fun this x

lemma toMatrix_map {κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (b : Basis ι ℝ E) (c : Basis κ ℝ F) (f : E →ₗ[ℝ] F) :
    LinearMap.toMatrix (basis b) (basis c) (map f) =
      (LinearMap.toMatrix b c f).map Complex.ofRealHom := by
  ext i j : 1
  rw [LinearMap.toMatrix_apply, basis_apply, map_incl, repr_incl, Matrix.map_apply,
    LinearMap.toMatrix_apply]
  rfl

variable [Module.Finite ℝ E]

instance : Module.Finite ℝ (Complexif E) := Module.Finite.equiv pairLinear.symm

instance : Module.Finite ℂ (Complexif E) := Module.Finite.of_restrictScalars_finite ℝ ℂ _

variable (E) in
lemma finrank_complexif : finrank ℂ (Complexif E) = finrank ℝ E :=
  let b := finBasis ℝ E
  (finrank_eq_card_basis (basis b)).trans (finrank_eq_card_basis b).symm

lemma det_map (f : E →ₗ[ℝ] E) : (map f).det = f.det := by
  let b := finBasis ℝ E
  rw [← LinearMap.det_toMatrix (basis b), ← LinearMap.det_toMatrix b, toMatrix_map]
  exact (Complex.ofRealHom.map_det _).symm

end OAI.LinearAlgebra.Langlands.Complexif
