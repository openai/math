module

public import OAI.NumberTheory.Langlands.AG.QC.Line.Frame
public import OAI.NumberTheory.Langlands.AG.QC.Line.Mul

/-!
# Frames on tensor products and duals
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section
namespace OAI.NumberTheory.Langlands.AG

namespace QC.Line.Frame

open scoped TensorProduct

variable {k : Type} [CommRing k] {X Y : Space k}
  {L M : Line X} {A B : CommAlgCat.{0} k}
  {x : X A} {y : X B}

/-- Unit frame. -/
def one (x : X A) : (Line.one X).Frame x where
  coeffL := LinearEquiv.refl A A

@[simp] lemma coeff_one (x : X A) (a : A) : (one x).coeff a = a := rfl

@[simp] lemma vec_one (x : X A) : (one x).vec = (1 : A) := rfl

lemma one_map (φ : A ⟶ B) (h : X.map φ x = y) :
    (one x).map φ h = one y := by
  apply ext
  rw [vec_map, vec_one, vec_one]
  exact φ.hom.map_one

/-- Product frame. -/
def mul (e : L.Frame x) (d : M.Frame x) : (L.mul M).Frame x where
  coeffL := TensorProduct.congr e.coeffL d.coeffL ≪≫ₗ TensorProduct.lid A A

@[simp] lemma coeff_mul (e : L.Frame x) (d : M.Frame x)
    (m : L.sheaf.obj x) (n : M.sheaf.obj x) :
    (e.mul d).coeff (m ⊗ₜ n) = e.coeff m * d.coeff n := rfl

@[simp] lemma vec_mul (e : L.Frame x) (d : M.Frame x) :
    (e.mul d).vec = e.vec ⊗ₜ d.vec := rfl

lemma mul_map (e : L.Frame x) (d : M.Frame x) (φ : A ⟶ B) (h : X.map φ x = y) :
    (e.mul d).map φ h = (e.map φ h).mul (d.map φ h) := by
  apply ext
  simp

lemma mul_scale (e : L.Frame x) (d : M.Frame x) (a b : Aˣ) :
    (e.scale a).mul (d.scale b) = (e.mul d).scale (a * b) := by
  apply ext
  simp only [vec_mul, vec_scale, Units.val_mul, mul_smul]
  rw [← TensorProduct.smul_tmul', TensorProduct.tmul_smul]

/-- Dual frame. -/
def dual (e : L.Frame x) : L.dual.Frame x where
  coeffL :=
    { (LinearMap.applyₗ e.vec : (L.sheaf.obj x →ₗ[A] A) →ₗ[A] A) with
      invFun := fun a => a • e.coeffL.toLinearMap
      left_inv := fun t => by
        change (L.sheaf.obj x →ₗ[A] A) at t
        refine LinearMap.ext fun m => ?_
        change (t e.vec) * (e.coeff m) = t m
        rw [mul_comm, ← smul_eq_mul, ← t.map_smul, coeff_smul_vec]
      right_inv := fun a => by
        change a * (e.coeff e.vec) = a
        simp }

@[simp] lemma coeff_dual (e : L.Frame x) (t : L.dual.sheaf.obj x) :
    e.dual.coeff t = happ (E := L.bund) t e.vec := rfl

lemma vec_dual (e : L.Frame x) :
    e.dual.vec = e.coeffL.toLinearMap :=
  one_smul A e.coeffL.toLinearMap

@[simp] lemma happ_vec_dual (e : L.Frame x) (m : L.sheaf.obj x) :
    happ (E := L.bund) e.dual.vec m = e.coeff m := by
  rw [vec_dual]; rfl

lemma dual_map (e : L.Frame x) (φ : A ⟶ B) (h : X.map φ x = y) :
    e.dual.map φ h = (e.map φ h).dual := by
  apply ext
  apply (e.map φ h).dual.coeff_injective
  rw [coeff_vec, vec_map, coeff_dual, vec_map]
  exact (happ_map (E := L.bund) φ h e.dual.vec e.vec).trans (by simp)

lemma dual_scale (e : L.Frame x) (a : Aˣ) :
    (e.scale a).dual = e.dual.scale a⁻¹ := by
  apply ext
  apply e.dual.coeff_injective
  rw [vec_scale, coeff_smul, coeff_vec, coeff_dual, happ_vec_dual]
  simp

variable {P Q : Line Y}

lemma one_pull (f : X ⟶ Y) (x : X A) :
    pull f (one (f.app x)) = one x := rfl

lemma mul_pull (f : X ⟶ Y) (e : P.Frame (f.app x)) (d : Q.Frame (f.app x)) :
    pull f (e.mul d) = (pull f e).mul (pull f d) := rfl

lemma dual_pull (f : X ⟶ Y) (e : P.Frame (f.app x)) :
    pull f e.dual = (pull f e).dual := rfl

end QC.Line.Frame

end OAI.NumberTheory.Langlands.AG
