module

public import OAI.NumberTheory.Langlands.AG.BranchAPI
import OAI.NumberTheory.Langlands.AG.UnramDiag
import OAI.NumberTheory.Langlands.AG.Finite

/-!
# Embedding affine branches in étale maps
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.AG.Branch

open _root_.CategoryTheory Space

open Algebra MvPolynomial

section
variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B] {ι : Type}


lemma relation [DecidableEq ι] [Algebra.FormallyUnramified A B]
    (P : Generators A B ι) (i : ι) :
    ∃ f : MvPolynomial ι A, (aeval P.val) f = 0 ∧ ∀ j, (aeval P.val) (pderiv j f) = if i = j then 1 else 0 := by
  obtain ⟨v, hv⟩ := (Extension.exact_cotangentComplex_toKaehler
    (P.cotangentSpaceBasis i)).mp (Subsingleton.elim ..)
  obtain ⟨x, rfl⟩ := Extension.Cotangent.mk_surjective v
  rw [Extension.cotangentComplex_mk] at hv
  refine ⟨x.val, (P.algebraMap_apply _).symm.trans (RingHom.mem_ker.mp x.property), fun j => ?_⟩
  have h := P.cotangentSpaceBasis_repr_tmul 1 x.val j
  erw [hv, Module.Basis.repr_self, one_mul] at h
  exact h.symm.trans (Finsupp.single_apply ..)

variable [Fintype ι]

lemma etJacobi (Q : PreSubmersivePresentation A B ι ι) :
    Algebra.Etale A (Localization.Away Q.jacobian) := by
  -- As in Mathlib's UniversalCoprimeFactorizationRing,
  -- combine the square presentation with a 1×1 presentation.
  let L := Localization.Away Q.jacobian
  have h : IsUnit (algebraMap B L Q.jacobian) :=
    IsLocalization.Away.algebraMap_isUnit _
  let S := PreSubmersivePresentation.localizationAway L Q.jacobian
  have u : IsUnit (S.comp Q).jacobian := by
    simp [S, Algebra.smul_def, -isUnit_map_iff, h]
  have : IsStandardSmoothOfRelativeDimension 0 A L :=
    ⟨_, _, _, inferInstance, ⟨_, u⟩, by simp [Presentation.dimension]⟩
  change Algebra.Etale A L
  infer_instance

open scoped Ideal.Quotient

lemma weave [Algebra.FormallyUnramified A B] (P : Generators A B ι) :
    ∃ (L : Type) (_ : CommRing L) (_ : Algebra A L) (φ : L →ₐ[A] B),
      Algebra.Etale A L ∧ Function.Surjective φ := by
  classical
  choose f hf hd using relation P
  let I := Ideal.span (Set.range f)
  have hI : I ≤ RingHom.ker (aeval P.val) :=
    Ideal.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact RingHom.mem_ker.mpr (hf i))
  let g := Ideal.Quotient.liftₐ I (aeval P.val) (fun _ h => RingHom.mem_ker.mp (hI h))
  let Q := PreSubmersivePresentation.naive (v := f) id Function.injective_id
  let e : Q.Ring →+* B := (aeval P.val).toRingHom
  have m : e.mapMatrix Q.jacobiMatrix = 1 := by
    ext i j
    change e (Q.jacobiMatrix i j) = _
    rw [Matrix.one_apply, Q.jacobiMatrix_apply, eq_comm (a := i)]
    exact hd _ _
  have h : IsUnit (g Q.jacobian) := by
    rw [Q.jacobian_eq_jacobiMatrix_det]
    change IsUnit (e Q.jacobiMatrix.det)
    rw [e.map_det, m, Matrix.det_one]; exact isUnit_one
  let L := Localization.Away Q.jacobian
  refine ⟨L, _, _, IsLocalization.Away.liftAlgHom _ h, etJacobi Q, ?_⟩
  rintro b
  obtain ⟨x, rfl⟩ := P.aeval_val_surjective b
  refine ⟨algebraMap _ L (Ideal.Quotient.mk I x), ?_⟩
  rw [IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]
  rfl

end

public theorem liftAffine {k : Type} [CommRing k] {X : Space k} {A : CommAlgCat.{0} k}
    {f : X ⟶ Spec A} (h : Branch f) :
    ∃ (C : CommAlgCat.{0} k) (i : X ⟶ Spec C) (p : Spec C ⟶ Spec A),
      i ≫ p = f ∧ ClosedImm i ∧ AG.Etale p := by
  obtain ⟨B, ⟨e⟩⟩ := h.finiteMap.affine.isAffine (.spec _)
  obtain ⟨φ, eq⟩ : ∃ φ, Spec.map φ = e.hom ≫ f := ⟨_, ofPoint_app_id _⟩
  let := φ.hom.toAlgebra
  have ae := OpenImm.of_isIso e.hom
  have un := h.diagonal.formallyUnramified_diag h.finiteMap.representable
  have : Algebra.FormallyUnramified A B :=
    (eq.symm ▸ (ae.locally _).comp un : AG.FormallyUnramified _).spec
  have ft : LocallyFiniteType (Spec.map φ) :=
    eq.symm ▸ (ae.locally _).comp h.finiteMap.finiteType.locallyFiniteType
  obtain ⟨n, ⟨P⟩⟩ := Algebra.FiniteType.iff_exists_generators.mp
    (show Algebra.FiniteType A B from ft.spec)
  obtain ⟨L, _, _, g, et, hs⟩ := weave P
  let := Algebra.compHom L (algebraMap k A)
  have : IsScalarTower k A B := .of_algebraMap_eq fun _ => (φ.hom.commutes _).symm
  have : IsScalarTower k A L := .of_algebraMap_eq fun _ => rfl
  let C := CommAlgCat.of k L
  let a : A ⟶ C := CommAlgCat.ofHom (IsScalarTower.toAlgHom k A L)
  let b : C ⟶ B := CommAlgCat.ofHom (g.restrictScalars k)
  refine ⟨C, e.inv ≫ Spec.map b, Spec.map a, ?_,
    (ClosedImm.of_isIso _).comp ((closedImm_spec _).mpr hs),
    locally_spec.mpr (RingHom.etale_algebraMap.mpr et)⟩
  rw [Category.assoc, ← Spec.map_comp,
    show a ≫ b = φ from ConcreteCategory.hom_ext _ _ g.commutes, eq, Iso.inv_hom_id_assoc]

end OAI.NumberTheory.Langlands.AG.Branch
