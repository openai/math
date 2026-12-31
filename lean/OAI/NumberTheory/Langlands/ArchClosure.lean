module

public import OAI.NumberTheory.Langlands.LocalFieldArch
public import OAI.NumberTheory.Langlands.NormOnAlgebraicClosure

import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Algebraic closures of archimedean local fields

Here we choose `archAlgEquiv` extending `archEmb`. Also make
`AlgClosure.HasVal` available uniformly over `LocalFld`.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open Analysis.Langlands

variable (K : Type) [NontriviallyNormedField K] [LocalFld K]

section Arch

variable [IsArch K]

private theorem exists_archAlgEquiv :
    ∃ e : AlgClosure K ≃+* ℂ, ∀ x, e (algebraMap K _ x) = archEmb K x := by
  let := normedAlgebraOfIsometry _ (isometry_archEmb K)
  have := LocalFld.finiteDimensional K ℂ
  have : IsAlgClosure K ℂ := ⟨inferInstance, inferInstance⟩
  let e := IsAlgClosure.equiv K (AlgClosure K) ℂ
  exact ⟨e.toRingEquiv, e.commutes⟩

/-- Fixed identification of the algebraic closure with the complex numbers. -/
def archAlgEquiv : AlgClosure K ≃+* ℂ := (exists_archAlgEquiv K).choose

@[simp] theorem archAlgEquiv_algebraMap (x : K) :
    archAlgEquiv K (algebraMap K _ x) = archEmb K x :=
  (exists_archAlgEquiv K).choose_spec x

end Arch

instance (priority := low) : AlgClosure.HasVal K := by
  rcases LocalFld.dichotomy K with h | h
  · let f := (archAlgEquiv K).toRingHom
    constructor
    refine ⟨(NormedField.toAbsoluteValue ℂ).comp f.injective, fun x ↦ ?_⟩
    change ‖archAlgEquiv K (algebraMap K _ x)‖ = ‖x‖
    simp
  · infer_instance

theorem isometry_archAlgEquiv [IsArch K] : Isometry (archAlgEquiv K) := by
  let := normedAlgebraOfIsometry _ (isometry_archEmb K)
  let f : AlgClosure K →ₐ[K] ℂ :=
    { (archAlgEquiv K).toRingHom with commutes' := archAlgEquiv_algebraMap K }
  exact isometry_of_isAlgebraic f

@[simp] theorem norm_archAlgEquiv [IsArch K] (x : AlgClosure K) :
    ‖archAlgEquiv K x‖ = ‖x‖ :=
  (isometry_archAlgEquiv K).norm_map_of_map_zero (map_zero _) x

end OAI.NumberTheory.Langlands
