module
public import OAI.NumberTheory.BSD.AG.Coh.Clean
public import OAI.NumberTheory.BSD.AG.Nary.Product
import OAI.NumberTheory.BSD.AG.Space.AffineMap

/-!
# Terminal and affine factors

Tools for Künneth.
-/

public section
namespace OAI.NumberTheory.BSD.AG

open Function
variable {A : Type} [CommRing A] {X Y T : Space}
  [Over A X] [Over A Y] [Over A T] {p : Hom T X} {q : Hom T Y}

theorem terminal_scalar (h : (base A X).IsIso) : Bijective (algebraMap A (O X)) :=
  h.bijective_reg.comp (Spec.equiv A).bijective

theorem Line.clean_zero (h : (base A X).IsIso) : (0 : Line X).Clean A := by
  have : Affine X := h.affine_iff.mpr inferInstance
  let e := LinearEquiv.ofBijective (Algebra.linearMap A (O X)) (terminal_scalar h) ≪≫ₗ
    (Line.zeroΓ X).symm.restrictScalars A
  apply Clean.mk
  · exact StableSections.mk (.equiv e) (.of_equiv e) (fun c ↦ bc_Γ_affine _ c)
  · intro B _ σ Y _ f c
    have : Affine Y := c.affine_of_affine
    exact acyclic_affine _

/-- Taking the product with an affine space is a base change. -/
theorem IsProd.cartOver_of_affine [Affine Y] (h : IsProd A p q) :
    ∃ (B : Type) (_ : CommRing B) (_ : Algebra A B) (_ : Over B Y) (_ : Over B T),
      p.CartOver (algebraMap A B) ∧ q.IsOver B ∧ (base B Y).IsIso ∧
      IsScalarTower A B (O Y) := by
  obtain ⟨B,_,g,hg⟩ := Affine.witness (X := Y)
  let := ((base A Y).comp g).ring.toAlgebra
  let := overVia B hg.inv
  let := overVia B q
  have e : (Spec.map (algebraMap A B)).comp hg.inv = base A Y := by
    rw [show Spec.map (algebraMap A B) = (base A Y).comp g from Spec.map_ring _,
      Hom.comp_assoc, hg.comp_inv]
    rfl
  refine ⟨B,_,_,_,_,(h.cart.flip.transport hg.isIso_inv e).flip,
    fun _ ↦ rfl,hg.isIso_inv,?_⟩
  exact IsScalarTower.of_algebraMap_eq' (congrArg fromSpec e.symm)

variable (A) in
theorem exists_unit_equiv {B : Type} [CommRing B] [Algebra A B]
    [Over B Y] [IsScalarTower A B (O Y)] (h : (base B Y).IsIso) :
    ∃ e : B ≃ₗ[A] (0 : Line Y).vb.Γ, ∀ b,
      (e b).val () = (algebraMap B (O Y) b).val :=
  ⟨LinearEquiv.ofBijective (IsScalarTower.toAlgHom A B (O Y)).toLinearMap (terminal_scalar h)
    ≪≫ₗ ((Line.zeroΓ Y).symm.trans (Line.ΓEquiv 0).symm).restrictScalars A, fun _ ↦ rfl⟩

end OAI.NumberTheory.BSD.AG
