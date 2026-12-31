module

public import OAI.AlgebraicGeometry.Langlands.Affinoid.Pushout
public import Mathlib.RingTheory.IsTensorProduct
public import Mathlib.RingTheory.Finiteness.Defs

import OAI.AlgebraicGeometry.Langlands.FiniteModel
import Mathlib.RingTheory.TensorProduct.Finite

/-!
# Finite pushouts are algebraic tensor products
-/

public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.Affinoid

open Algebra.TensorProduct
open scoped TensorProduct

section TensorLift

variable {K A B C : Type*} [CommRing K] [CommRing A] [CommRing B] [CommRing C]
  [Algebra K A] [Algebra K B] [Algebra K C]
  [Algebra A B] [IsScalarTower K A B] [Algebra A C]
  {T : Type*} [CommRing T] [Algebra K T]

lemma tensor_lift (f : B →ₐ[K] T) (g : C →ₐ[K] T)
    (he : ∀ a, f (algebraMap A B a) = g (algebraMap A C a)) :
    ∃ w : B ⊗[A] C →ₐ[K] T, (∀ b, w (b ⊗ₜ 1) = f b) ∧ ∀ c, w (1 ⊗ₜ c) = g c := by
  let i := f.comp (IsScalarTower.toAlgHom K A B)
  let := i.toAlgebra
  have : IsScalarTower K A T := .of_algebraMap_eq (fun k => (i.commutes k).symm)
  let f' : B →ₐ[A] T := { f with commutes' := fun _ => rfl }
  let g' : C →ₐ[A] T := { g with commutes' := fun a => (he a).symm }
  exact ⟨(lift f' g' (fun _ _ => .all _ _)).restrictScalars K,
    fun _ => by simp; rfl, fun _ => by simp; rfl⟩

omit [Algebra K C] in
lemma tensor_ext (w w' : B ⊗[A] C →ₐ[K] T)
    (h : ∀ b, w (b ⊗ₜ 1) = w' (b ⊗ₜ 1)) (k : ∀ c, w (1 ⊗ₜ c) = w' (1 ⊗ₜ c)) : w = w' := by
  have : w.toRingHom = w'.toRingHom :=
    ringHom_ext (RingHom.ext h) (RingHom.ext k)
  have he := DFunLike.congr_fun this
  exact DFunLike.ext _ _ he

end TensorLift

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {A : Type} [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A]
    [CompleteSpace A] [Affinoid K A]
  {B : Type} [NormedCommRing B] [NormedAlgebra K B] [IsUltrametricDist B]
    [CompleteSpace B] [Affinoid K B]
  {C : Type} [NormedCommRing C] [NormedAlgebra K C] [IsUltrametricDist C]
    [CompleteSpace C] [Affinoid K C]
  {D : Type} [NormedCommRing D] [NormedAlgebra K D] [IsUltrametricDist D]
    [CompleteSpace D] [Affinoid K D]

section Tensor

variable
  [Algebra A B] [IsScalarTower K A B] [Algebra A C] [IsScalarTower K A C]


variable {i : B →ₐ[K] D} {j : C →ₐ[K] D}

lemma IsPushout.equiv_tensor
    (h : IsPushout (IsScalarTower.toAlgHom K A B) (IsScalarTower.toAlgHom K A C) i j)
    [Module.Finite A B] :
    ∃ e : C ⊗[A] B ≃ₐ[K] D, (∀ c, e (c ⊗ₜ 1) = j c) ∧ ∀ b, e (1 ⊗ₜ b) = i b := by
  obtain ⟨u,uc,ub⟩ := tensor_lift j i (A := A) (fun a => (h.eqn_apply a).symm)
  let l : C →ₐ[K] C ⊗[A] B := includeLeft
  let r : B →ₐ[K] C ⊗[A] B := includeRight.restrictScalars K
  let M := AffinoidModel.ofFinite l (RingHom.finite_algebraMap.mpr inferInstance)
  let := M.normed
  let := M.alg
  have := M.ultra
  have := M.complete
  have := M.aff
  obtain ⟨v,vb,vc⟩ := h.exists_lift r l (AlgHom.ext (fun a => includeRight.commutes a))
  refine ⟨.ofAlgHom u v (h.ext ?_ ?_) (tensor_ext _ _ ?_ ?_),uc,ub⟩
  · rw [AlgHom.comp_assoc,vb]; exact DFunLike.ext _ _ ub
  · rw [AlgHom.comp_assoc,vc]; exact DFunLike.ext _ _ uc
  · intro c; rw [AlgHom.comp_apply,uc]; exact DFunLike.congr_fun vc c
  · intro b; rw [AlgHom.comp_apply,ub]; exact DFunLike.congr_fun vb b

end Tensor

variable {f : A →ₐ[K] B} {g : A →ₐ[K] C}
  {i : B →ₐ[K] D} {j : C →ₐ[K] D}
  {R : Type*} [CommRing R] [Algebra K R]

lemma IsPushout.algebraic (h : IsPushout f g i j) (hf : f.Finite)
    (u : B →ₐ[K] R) (v : C →ₐ[K] R) (he : u.comp f = v.comp g) :
    ∃! w : D →ₐ[K] R, w.comp i = u ∧ w.comp j = v := by
  let := f.toAlgebra
  let := g.toAlgebra
  have : IsScalarTower K A B := .of_algebraMap_eq (fun k => (f.commutes k).symm)
  have : IsScalarTower K A C := .of_algebraMap_eq (fun k => (g.commutes k).symm)
  have : Module.Finite A B := hf
  obtain ⟨e,ec,eb⟩ := IsPushout.equiv_tensor (A := A) h
  obtain ⟨w,wc,wb⟩ := tensor_lift v u (A := A) (fun a => DFunLike.congr_fun he.symm a)
  refine ⟨w.comp e.symm.toAlgHom, ⟨?_,?_⟩, ?_⟩
  · ext; simp [← eb,wb]
  · ext; simp [← ec,wc]
  · rintro t ⟨tb,tc⟩
    have : w = t.comp e.toAlgHom :=
      tensor_ext _ _ (by simp [wc,ec,← tc]) (by simp [wb,eb,← tb])
    rw [this]; ext; simp

lemma IsPushout.finite (h : IsPushout f g i j) (hf : f.Finite) : j.Finite := by
  let := f.toAlgebra
  let := g.toAlgebra
  have : IsScalarTower K A B := .of_algebraMap_eq (fun k => (f.commutes k).symm)
  have : IsScalarTower K A C := .of_algebraMap_eq (fun k => (g.commutes k).symm)
  have : Module.Finite A B := hf
  obtain ⟨e,ec,-⟩ := IsPushout.equiv_tensor (A := A) h
  have he : e.toAlgHom.comp includeLeft = j := DFunLike.ext _ _ ec
  rw [← he]
  exact (AlgHom.Finite.of_surjective _ e.surjective).comp (RingHom.finite_algebraMap.mpr inferInstance)


section

variable
  [Algebra A B] [IsScalarTower K A B] [Algebra A C] [IsScalarTower K A C]
  [Module.Finite A B]

lemma isPushout_of_equiv_tensor (e : C ⊗[A] B ≃ₐ[K] D)
    (ec : ∀ c, e (c ⊗ₜ 1) = j c) (eb : ∀ b, e (1 ⊗ₜ b) = i b) :
    IsPushout (IsScalarTower.toAlgHom K A B) (IsScalarTower.toAlgHom K A C) i j := by
  obtain ⟨E,m,n,h⟩ := exists_pushout (IsScalarTower.toAlgHom K A B) (IsScalarTower.toAlgHom K A C)
  obtain ⟨d,dc,db⟩ := h.equiv_tensor
  have ei : (d.symm.trans e).toAlgHom.comp m = i := by ext; simp [← db,eb]
  have ej : (d.symm.trans e).toAlgHom.comp n = j := by ext; simp [← dc,ec]
  simpa only [ei,ej] using h.of_equiv (d.symm.trans e)

variable
  [Algebra B D] [Algebra C D] [IsScalarTower K B D] [IsScalarTower K C D]
  [Algebra A D] [IsScalarTower A B D] [IsScalarTower A C D]

open IsScalarTower

lemma isPushout_iff :
    IsPushout (toAlgHom K A B) (toAlgHom K A C) (toAlgHom K B D) (toAlgHom K C D) ↔
      Algebra.IsPushout A B C D := by
  constructor
  · intro h
    obtain ⟨e,ec,eb⟩ := h.equiv_tensor
    let : Algebra B (C ⊗[A] B) := rightAlgebra
    let d : C ⊗[A] B ≃ₐ[C] D := { e with commutes' := ec }
    exact (Algebra.IsPushout.of_equiv (S := B) d (RingHom.ext eb)).symm
  · intro h
    have := h.symm
    apply isPushout_of_equiv_tensor ((Algebra.IsPushout.equiv A C B D).restrictScalars K) <;>
      simp [Algebra.IsPushout.equiv_tmul]

end

lemma IsDom.base_change_finite {U : Set (Berk A)} (h : IsDom U g) (hf : f.Finite)
    (hi : IsDom (Berk.map f ⁻¹' U) i) : ∃ j : C →ₐ[K] D, j.comp g = i.comp f ∧ j.Finite := by
  obtain ⟨j,hp⟩ := h.exists_pushout hi
  exact ⟨j,hp.eqn,hp.symm.finite hf⟩

end OAI.AlgebraicGeometry.Langlands.Affinoid
