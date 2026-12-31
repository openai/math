module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Forms.Coords
public import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Kaehler.Polynomial

/-!
# Bases from étale coordinates
-/

public section
noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Forms

variable {R A ι : Type} [CommRing R] [CommRing A]

open Module

lemma lift_deriv [Algebra R A] {M : Type} [AddCommGroup M] [Module A M]
    (δ : A →+ M)
    (prod : ∀ x y, δ (x*y) = x • δ y + y • δ x)
    (const : ∀ r : R, δ (algebraMap R A r) = 0) :
    ∃ L : Ω[A⁄R] →ₗ[A] M, ∀ a, L (KaehlerDifferential.D R A a) = δ a := by
  let := Module.compHom M (algebraMap R A)
  have : IsScalarTower R A M := by
    refine ⟨fun r a m => ?_⟩
    rw [Algebra.smul_def, mul_smul]; rfl
  let D' : Derivation R A M := {
    toFun := δ
    map_add' := map_add _
    map_smul' r a := by
      rw [Algebra.smul_def, prod, const, smul_zero, add_zero]; rfl
    leibniz' := prod
    map_one_eq_zero' := by simpa using const 1 }
  exact ⟨D'.liftKaehlerDifferential, D'.liftKaehlerDifferential_comp_D⟩

lemma Coords.of_basis [Algebra R A] (x : ι → A) (b : Basis ι A Ω[A⁄R])
    (hb : ∀ i, b i = KaehlerDifferential.D R A (x i)) :
    Coords (algebraMap R A) x := by
  constructor
  · intro a
    obtain ⟨L,hL⟩ := lift_deriv (R := R) _ (D_mul (algebraMap R A)) (D_const _)
    rw [← hL]
    have le : ⊤ ≤ Submodule.comap L
        (Submodule.span A (Set.range (D (algebraMap R A) ∘ x))) := by
      rw [← b.span_eq, Submodule.span_le]
      rintro _ ⟨i,rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_comap, hb, hL]
      exact Submodule.subset_span ⟨i,rfl⟩
    exact le Submodule.mem_top
  · intro i
    let v := (b.coord i).toAddMonoidHom.comp
      (KaehlerDifferential.D R A).toLinearMap.toAddMonoidHom
    refine ⟨⟨v, ?_, ?_⟩, ?_, ?_⟩
    · intro a b; simp [v, Derivation.leibniz]
    · intro r; simp [v]
    · change b.coord i (KaehlerDifferential.D R A (x i)) = 1
      simp [← hb]
    · intro j hj
      change b.coord i (KaehlerDifferential.D R A (x j)) = 0
      simp [← hb, hj]

lemma Coords.of_formallyEtale (f : R →+* A) (x : ι → A)
    (h : (MvPolynomial.eval₂Hom f x).FormallyEtale) :
    Coords f x := by
  let := f.toAlgebra
  let := (MvPolynomial.eval₂Hom f x).toAlgebra
  have : IsScalarTower R (MvPolynomial ι R) A :=
    .of_algebraMap_eq' (by ext; exact (MvPolynomial.eval₂Hom_C ..).symm)
  have : Algebra.FormallyEtale (MvPolynomial ι R) A := h
  let e := KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale R (MvPolynomial ι R) A
  refine of_basis x (((KaehlerDifferential.mvPolynomialBasis R ι).baseChange A).map e) ?_
  intro i
  rw [Basis.map_apply, Basis.baseChange_apply, KaehlerDifferential.mvPolynomialBasis_apply,
    ← LinearEquiv.eq_symm_apply]
  rw [← show algebraMap (MvPolynomial ι R) A (MvPolynomial.X i) = x i from
    MvPolynomial.eval₂Hom_X' ..]
  exact (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap ..).symm

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Forms
