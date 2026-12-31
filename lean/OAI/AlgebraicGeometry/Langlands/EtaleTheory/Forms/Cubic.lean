module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Forms.EtaleCoords

/-! # Polynomial coordinates with some inverses -/

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Forms

open MvPolynomial

variable {K A B ι : Type} [Field K] [CommRing A] [CommRing B]

public structure Cubic (f : K →+* A) (x : ι → A) (U : Set ι) : Prop where
  unit (i : ι) (hi : i ∈ U) : IsUnit (x i)
  lift {C : Type} [CommRing C] (g : K →+* C) (y : ι → C)
    (hy : ∀ i ∈ U, IsUnit (y i)) :
    ∃ φ : A →+* C, (∀ r, φ (f r) = g r) ∧ ∀ i, φ (x i) = y i
  ext {C : Type} [CommRing C] (φ ψ : A →+* C)
    (hf : ∀ r, φ (f r) = ψ (f r)) (hx : ∀ i, φ (x i) = ψ (x i)) : φ = ψ

namespace Cubic

variable {f : K →+* A} {g : K →+* B} {x : ι → A} {y : ι → B} {U V : Set ι}

lemma loc_of_lift {R A : Type} [CommRing R] [CommRing A] [Algebra R A]
    (S : Submonoid R)
    (h : ∀ s : S, IsUnit (algebraMap R A s))
    (g : A →ₐ[R] Localization S)
    (u : ∀ φ ψ : A →ₐ[R] A, φ = ψ) : IsLocalization S A := by
  let f : Localization S →ₐ[R] A :=
    IsLocalization.liftAlgHom (f := Algebra.ofId R A) h
  exact IsLocalization.isLocalization_of_algEquiv S (AlgEquiv.ofAlgHom f g (u _ _)
    (IsLocalization.algHom_ext S (Subsingleton.elim _ _)))

local notation "P" => MvPolynomial ι K
local notation "S" => Submonoid.closure ((X : ι → P) '' U)

lemma loc (h : Cubic f x U) :
    letI := (eval₂Hom f x).toAlgebra
    IsLocalization S A := by
  let := (eval₂Hom f x).toAlgebra
  let l := algebraMap P (Localization S)
  obtain ⟨g,fg,xg⟩ := h.lift (l.comp MvPolynomial.C) (fun i => l (X i))
    (fun i hi => IsLocalization.map_units _
      (⟨X i, Submonoid.subset_closure ⟨i,hi,rfl⟩⟩ : S))
  have gc : g.comp (eval₂Hom f x) = l := ringHom_ext
    (by intro r; rw [RingHom.comp_apply, eval₂Hom_C, fg]; rfl)
    (by intro i; rw [RingHom.comp_apply, eval₂Hom_X', xg])
  refine loc_of_lift S ?_ ⟨g, DFunLike.congr_fun gc⟩ ?_
  · have le : S ≤ (IsUnit.submonoid A).comap (eval₂Hom f x) :=
      Submonoid.closure_le.mpr <| by
        rintro _ ⟨i,hi,rfl⟩
        change IsUnit _
        rw [eval₂Hom_X']
        exact h.unit i hi
    exact fun s => le s.2
  · intro φ ψ
    apply AlgHom.coe_ringHom_injective
    apply h.ext
    · intro r
      rw [← eval₂Hom_C f x r]
      exact (φ.commutes _).trans (ψ.commutes _).symm
    · intro i
      rw [← eval₂Hom_X' f x i]
      exact (φ.commutes _).trans (ψ.commutes _).symm

lemma nz : S ≤ nonZeroDivisors P := by
  apply Submonoid.closure_le.mpr
  rintro _ ⟨i,_,rfl⟩
  exact mem_nonZeroDivisors_of_ne_zero (X_ne_zero _)

public lemma coords (h : Cubic f x U) : Coords f x := by
  let := (eval₂Hom f x).toAlgebra
  have : IsLocalization S A := h.loc
  exact .of_formallyEtale _ _ (Algebra.FormallyEtale.of_isLocalization S)

lemma inj (h : Cubic f x U) : Function.Injective (eval₂Hom f x) := by
  let := (eval₂Hom f x).toAlgebra
  have : IsLocalization S A := h.loc
  exact IsLocalization.injective A (nz (U:=U))

public lemma injective (h : Cubic f x U) (h' : Cubic g y V) (φ : A →+* B)
    (hf : ∀ r, φ (f r) = g r) (hx : ∀ i, φ (x i) = y i) :
    Function.Injective φ := by
  let := (eval₂Hom f x).toAlgebra
  have : IsLocalization S A := h.loc
  have e : φ.comp (eval₂Hom f x) = eval₂Hom g y := ringHom_ext
    (by intro r; rw [RingHom.comp_apply, eval₂Hom_C, eval₂Hom_C, hf])
    (by intro i; rw [RingHom.comp_apply, eval₂Hom_X', eval₂Hom_X', hx])
  apply (injective_iff_map_eq_zero φ).mpr
  intro a ha
  obtain ⟨⟨p,s⟩,eq⟩ := IsLocalization.surj S a
  have hp : p = 0 := h'.inj (by
    rw [map_zero, ← e]
    change φ (algebraMap P A p) = 0
    rw [← eq, map_mul, ha, zero_mul])
  exact (IsLocalization.map_units A s).mul_right_cancel (by simpa [hp] using eq)

end Cubic
end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Forms
