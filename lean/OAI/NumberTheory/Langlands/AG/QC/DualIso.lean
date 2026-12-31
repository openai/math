module

public import OAI.NumberTheory.Langlands.AG.QC.TensorIso
public import OAI.NumberTheory.Langlands.AG.QC.TensorHom
public import OAI.NumberTheory.Langlands.AG.BundTensor

import OAI.NumberTheory.Langlands.FiniteProjective.DualBasis
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Reflexivity and the dual-tensor formula
-/

@[expose] public noncomputable section

open CategoryTheory
open scoped TensorProduct

namespace OAI.NumberTheory.Langlands.AG.QC

private lemma bijective_aux {R M N : Type} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (h : FiniteProjective R M)
    (u : (M →ₗ[R] R) ⊗[R] N →ₗ[R] (M →ₗ[R] N))
    (hu : ∀ φ n m, u (φ ⊗ₜ n) m = φ m • n) :
    Function.Bijective u := by
  obtain ⟨k, v, d, hv⟩ := h.exists_dual_basis
  let g (f : M →ₗ[R] N) := ∑ i, d i ⊗ₜ[R] f (v i)
  have hφ (φ : M →ₗ[R] R) : ∑ i, φ (v i) • d i = φ := by
    ext m
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    simp_rw [mul_comm (φ _)]
    simpa using congrArg φ (hv m)
  have hleft : Function.LeftInverse g u := by
    intro t
    dsimp [g]
    induction t using TensorProduct.inductionOn with
    | add _ _ ha hb => simp [TensorProduct.tmul_add, Finset.sum_add_distrib, ha, hb]
    | tmul φ n =>
      simp_rw [hu, ← TensorProduct.smul_tmul]
      rw [← TensorProduct.sum_tmul, hφ]
  refine ⟨hleft.injective, fun f => ⟨g f, ?_⟩⟩
  ext m
  simp only [g, map_sum, LinearMap.sum_apply, hu]
  simpa using congrArg f (hv m)

variable {k : Type} [CommRing k] {X : Space k}

/-- The canonical map from dual tensor product to internal Hom. -/
def dualTensorMap (E : Bund X) (M : QC X) : (dual E).tensor M ⟶ homObj E M :=
  curry E
    (tensorHom (tensorComm _ _).hom (𝟙 _) ≫
     (tensorAssoc _ _ _).hom ≫
     tensorHom (𝟙 M) (homObjEval E _) ≫
     (tensorRid M).hom)

instance (E : Bund X) (M : QC X) : IsIso (dualTensorMap E M) :=
  isIso_of_app_bijective _ fun _ x =>
    bijective_aux (N := M.obj x) (E.property x) ((dualTensorMap E M).appL x)
      (fun _ _ _ => rfl)

/-- Tensoring by a dual is internal Hom. -/
def dualTensorIso (E : Bund X) (M : QC X) : (dual E).tensor M ≅ homObj E M :=
  asIso (dualTensorMap E M)

@[simp] lemma happ_dualTensorIso {E : Bund X} {M : QC X}
    {A} {x : X A} (φ : (dual E).obj x) (m : M.obj x) (e : E.obj.obj x) :
    happ ((dualTensorIso E M).hom.app x (φ ⊗ₜ m)) e = (happ φ e : A) • m := rfl

@[reassoc] lemma dualTensorIso_natural (E F : Bund X) {M N : QC X}
    (u : E.obj ⟶ F.obj) (v : M ⟶ N) :
    tensorHom (dualMap E F u) v ≫ (dualTensorIso E N).hom =
      (dualTensorIso F M).hom ≫ homObjMap F E u v :=
  tensor_hom_ext fun _ _ _ _ => happ_ext fun _ => (v.app_smul ..).symm

/-- Evaluation into the bidual. -/
def bidualMap (E : Bund X) : E.obj ⟶ dual E.dual :=
  curry E.dual ((tensorComm _ _).hom ≫ homObjEval E _)

instance (E : Bund X) : IsIso (bidualMap E) := by
  apply isIso_of_app_bijective
  intro A x
  have := (E.property x).finite
  have := (E.property x).projective
  exact Module.bijective_dual_eval A (E.obj.obj x)

/-- Bundles are reflexive. -/
def bidualIso (E : Bund X) : E.obj ≅ dual E.dual :=
  asIso (bidualMap E)

@[simp] lemma happ_bidualIso {E : Bund X}
    {A} {x : X A} (e : E.obj.obj x) (φ : (dual E).obj x) :
    happ ((bidualIso E).hom.app x e) φ = happ φ e := rfl

@[reassoc] lemma bidualIso_natural (E F : Bund X) (u : E.obj ⟶ F.obj) :
    u ≫ (bidualIso F).hom =
      (bidualIso E).hom ≫ dualMap F.dual E.dual (dualMap E F u) :=
  hom_ext fun _ _ _ => happ_ext fun _ => rfl

end OAI.NumberTheory.Langlands.AG.QC
