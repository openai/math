module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.AffineVB
public import OAI.NumberTheory.Transcendence.Geo.QC.Push
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation

/-!
# Finite locally free pushforward
-/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{0}} (f : X ⟶ Y) {V : Y.Opens}

/-- Shorthand for `f.map𝒪.app` with codomain using the scheme preimage notation. -/
abbrev app𝒪 (V : Y.Opens) : Y.𝒪.Sec V →+* X.𝒪.Sec (f ⁻¹ᵁ V) :=
  f.map𝒪.app V

-- Compare `finite_map𝒪_app`.
lemma map𝒪_app_eq (V : Y.Opens) :
    f.map𝒪.app V = (X.secEquiv _).toRingHom.comp
      ((f.app V).hom.comp (Y.secEquiv V).symm.toRingHom) :=
  RingHom.ext fun s => (congrArg (f.map𝒪.app V)
    ((Y.secEquiv V).apply_symm_apply s).symm).trans (f.secEquiv_app V _).symm

lemma flat_map𝒪_app [IsAffineHom f] [Flat f] (hV : IsAffineOpen V) :
    (f.map𝒪.app V).Flat := by
  have h := f.flat_appLE hV (IsAffineHom.isAffine_preimage _ hV) le_rfl
  rw [appLE_eq_app] at h
  rw [map𝒪_app_eq]
  exact .comp (.comp (.of_bijective (Y.secEquiv V).symm.bijective) h)
    (.of_bijective (X.secEquiv _).bijective)

lemma fp_map𝒪_app [IsAffineHom f] [LocallyOfFinitePresentation f] (hV : IsAffineOpen V) :
    (f.map𝒪.app V).FinitePresentation := by
  have h := f.finitePresentation_appLE hV (IsAffineHom.isAffine_preimage _ hV) le_rfl
  rw [appLE_eq_app] at h
  rw [map𝒪_app_eq]
  exact .comp (.of_bijective (X.secEquiv _).bijective)
    (h.comp (.of_bijective (Y.secEquiv V).symm.bijective))

end AlgebraicGeometry.Scheme.Hom

namespace OAI.NumberTheory.Transcendence.ModSh

variable {X Y : Scheme.{0}} {f : X ⟶ Y} {M : X.Mod} {N : Y.Mod}
    {u : Map f.map𝒪 N M}

namespace Map.IsPush

def appEquiv (hu : u.IsPush) (V : Y.Opens) :
    letI := Module.compHom (M.Sec (f ⁻¹ᵁ V)) (f.app𝒪 V)
    N.Sec V ≃ₗ[Y.𝒪.Sec V] M.Sec (f ⁻¹ᵁ V) := by
  letI := Module.compHom (M.Sec (f ⁻¹ᵁ V)) (f.app𝒪 V)
  let a : N.Sec V →ₗ[Y.𝒪.Sec V] M.Sec (f ⁻¹ᵁ V) :=
    { u.app V with map_smul' := (u.app V).map_smul' }
  exact LinearEquiv.ofBijective a (hu.bijective_app V)

variable [IsFinite f] [LocallyOfFinitePresentation f]

lemma fp_of_fp (hu : u.IsPush) (hM : M.FP) : N.FP := by
  apply fp_of_sec (hu.qc hM.qc)
  intro V hV
  let R := Y.𝒪.Sec V
  let S := X.𝒪.Sec (f ⁻¹ᵁ V)
  let P := M.Sec (f ⁻¹ᵁ V)
  let := (f.app𝒪 V).toAlgebra
  let := Module.compHom P (f.app𝒪 V)
  have : IsScalarTower R S P := .of_algebraMap_smul fun _ _ => rfl
  have : Algebra.FinitePresentation R S := f.fp_map𝒪_app hV
  have : Module.Finite R S := f.finite_map𝒪_app hV
  have := Module.FinitePresentation.of_finite_of_finitePresentation R S
  have := hM.finitePresentation_sec (IsAffineHom.isAffine_preimage (f := f) _ hV)
  have := Module.FinitePresentation.trans R P S
  exact .of_equiv (hu.appEquiv V).symm

lemma vb [Flat f] (hu : u.IsPush) (hM : M.VB) : N.VB := by
  apply (hu.fp_of_fp hM.fp).vb_of_flat_sec
  intro V hV
  let R := Y.𝒪.Sec V
  let S := X.𝒪.Sec (f ⁻¹ᵁ V)
  let P := M.Sec (f ⁻¹ᵁ V)
  let := (f.app𝒪 V).toAlgebra
  let := Module.compHom P (f.app𝒪 V)
  have : IsScalarTower R S P := .of_algebraMap_smul fun _ _ => rfl
  have : Module.Flat R S := f.flat_map𝒪_app hV
  have := hM.flat_sec (IsAffineHom.isAffine_preimage (f := f) _ hV)
  have := Module.Flat.trans R S P
  exact .of_linearEquiv (hu.appEquiv V)

end Map.IsPush

lemma VB.fwd (hM : M.VB) (f : X ⟶ Y) [IsFinite f] [LocallyOfFinitePresentation f] [Flat f] :
    (M.fwd f).VB :=
  (M.isPush_counit f).vb hM

end OAI.NumberTheory.Transcendence.ModSh
