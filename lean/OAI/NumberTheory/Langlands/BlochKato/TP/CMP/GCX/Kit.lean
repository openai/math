module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.GCX.Seed
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Album

/-! # Keeping an amplification with nominal data -/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.GCX

open Function

variable {R : Type} [Ring R]

structure Kit (W : Nominal R) where
  F : Amp R
  exact : W.Exact
  see (M : Coef) : F.obj M ≃ₗ[R] W.val M
  nat {M N : Coef} (f : M →+ N) (x) :
    see N (F.map f x) = W.map f (see M x)

lemma Kit.exists_of {W : Nominal R} (e : W.Exact) : Nonempty (Kit W) := by
  let w : Seed R := {
    obj A _ _ := W.val (.of A)
    map {A B} _ _ _ _ := @Nominal.map _ _ W (.of A) (.of B)
    id _ := e.id _ _
    comp {A B C} _ _ _ _ _ _ := e.comp (M := .of A) (N := .of B) (K := .of C)
    add _ _ _ := e.add ..
    exact_fin {A B C} _ _ _ _ _ _ := e.exact (M := .of A) (N := .of B) (K := .of C) }
  obtain ⟨F,i,h⟩ := w.exists_extension
  exact ⟨⟨F,e,fun M ↦ (i M).symm, by
    intro M N f x
    obtain ⟨y,rfl⟩ := (i M).surjective x
    rw [h, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]⟩⟩

lemma Kit.nat_symm {W : Nominal R} (K : Kit W)
    {M N : Coef} (f : M →+ N) (x) :
    (K.see N).symm (W.map f x) = K.F.map f ((K.see M).symm x) := by
  apply (K.see N).injective
  rw [K.nat, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.GCX
