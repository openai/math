module
public import OAI.NumberTheory.BirchSwinnertonDyer.Ops
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.MIso

/-! # Isomorphisms on coefficients -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory
open scoped _root_.Matrix Kronecker

namespace BSD.P4.Coeff

variable {A B A' B' : Coeff}

/-- Underlying invertible matrix. -/
@[simps] def toMIso (e : A ≅ B) : MIso B.ι A.ι ℤ where
  val := e.hom.matrix
  inv := e.inv.matrix
  val_inv := iso_hom_mul_inv e
  inv_val := iso_inv_mul_hom e

/-- Isomorphism from invertible matrix. -/
@[simps! hom_matrix inv_matrix] def ofMIso (M : MIso B.ι A.ι ℤ) (h : A.IsEquivariant B M.val) :
    A ≅ B :=
  Hom.iso ⟨M.val,h⟩ M.inv M.inv_val M.val_inv

/-- Sum of isomorphisms. -/
def sumCongr (e : A ≅ A') (f : B ≅ B') : A.sum B ≅ A'.sum B' :=
  ofMIso ((toMIso e).sum (toMIso f)) (e.hom.isEquivariant.sum f.hom.isEquivariant)

@[simp] theorem sumCongr_hom (e : A ≅ A') (f : B ≅ B') :
    (sumCongr e f).hom = e.hom.sum f.hom := rfl
@[simp] theorem sumCongr_inv (e : A ≅ A') (f : B ≅ B') :
    (sumCongr e f).inv = e.inv.sum f.inv := rfl

/-- Tensor of isomorphisms. -/
def tensorCongr (e : A ≅ A') (f : B ≅ B') : A.tensor B ≅ A'.tensor B' :=
  ofMIso ((toMIso e).tensor (toMIso f)) (e.hom.isEquivariant.tensor f.hom.isEquivariant)

@[simp] theorem tensorCongr_hom (e : A ≅ A') (f : B ≅ B') :
    (tensorCongr e f).hom = e.hom.tensor f.hom := rfl
@[simp] theorem tensorCongr_inv (e : A ≅ A') (f : B ≅ B') :
    (tensorCongr e f).inv = e.inv.tensor f.inv := rfl

/-- Dual of an isomorphism, covariant convention. -/
def dualCongr (e : A ≅ B) : A.dual ≅ B.dual :=
  ofMIso (toMIso e).dual e.inv.isEquivariant.dual

@[simp] theorem dualCongr_hom (e : A ≅ B) : (dualCongr e).hom = e.inv.dual := rfl
@[simp] theorem dualCongr_inv (e : A ≅ B) : (dualCongr e).inv = e.hom.dual := rfl

/-- Cartier dual of an isomorphism, covariant convention. -/
def cartierCongr (e : A ≅ B) : A.cartier ≅ B.cartier :=
  ofMIso (toMIso e).dual e.inv.isEquivariant.cartier

@[simp] theorem cartierCongr_hom (e : A ≅ B) : (cartierCongr e).hom = e.inv.cartier := rfl
@[simp] theorem cartierCongr_inv (e : A ≅ B) : (cartierCongr e).inv = e.hom.cartier := rfl

/-- Isomorphism induced by reindexing (pullback permutation convention). -/
@[simps! hom_matrix inv_matrix]
def permIso (e : B.ι ≃ A.ι)
    (h : ∀ ℓ g i j, B.act ℓ g i j = A.act ℓ g (e i) (e j)) :
    A ≅ B :=
  ofMIso (MIso.perm ℤ e) (by
    intro ℓ g
    change B.act ℓ g * ((MIso.perm ℤ e).map (Int.castRingHom ℤ_[ℓ])).val =
      ((MIso.perm ℤ e).map (Int.castRingHom ℤ_[ℓ])).val * A.act ℓ g
    rw [MIso.map_perm, MIso.val_perm_mul, MIso.mul_val_eq_iff_eq_mul_inv, MIso.mul_inv_perm]
    exact Matrix.ext (h ℓ g))

variable (A B)

-- These are explicit isomorphisms, not a monoidal API.

/-- Tensor right unitor. -/
@[simps! hom_matrix inv_matrix] def tensorUnitIso : A.tensor unit ≅ A :=
  permIso (Equiv.prodPUnit _).symm (fun ℓ g i j => (mul_one (A.act ℓ g i j)).symm)

/-- Tensor left unitor. -/
@[simps! hom_matrix inv_matrix] def unitTensorIso : unit.tensor A ≅ A :=
  permIso (Equiv.punitProd _).symm (fun ℓ g i j => (one_mul (A.act ℓ g i j)).symm)

/-- Flip factors. -/
@[simps! hom_matrix inv_matrix] def tensorComm : A.tensor B ≅ B.tensor A :=
  permIso (Equiv.prodComm _ _) (fun ℓ g i j => mul_comm (B.act ℓ g i.1 j.1) (A.act ℓ g i.2 j.2))

/-- Associate factors. -/
@[simps! hom_matrix inv_matrix]
def tensorAssoc (C : Coeff) : (A.tensor B).tensor C ≅ A.tensor (B.tensor C) :=
  permIso (Equiv.prodAssoc _ _ _).symm (fun ℓ g i j =>
    (mul_assoc (A.act ℓ g i.1 j.1) (B.act ℓ g i.2.1 j.2.1) (C.act ℓ g i.2.2 j.2.2)).symm)

/-- Scalar twists as tensor products. -/
@[simps! hom_matrix inv_matrix]
def tensorTwistIso (χ : OddChar) : A.tensor (unit.twistBy χ) ≅ A.twistBy χ :=
  permIso (Equiv.prodPUnit _).symm (by
    intro ℓ g i j
    change χ.val ℓ g * A.act ℓ g i j = A.act ℓ g i j * (χ.val ℓ g * 1)
    rw [mul_one, mul_comm])

/-- Tate twist as tensor product. -/
abbrev tensorTateIso : A.tensor tate ≅ A.twist :=
  tensorTwistIso A cycChar

/-- Recover dual from Cartier dual. -/
@[simps! hom_matrix inv_matrix]
def tensorDualTateIso : A.cartier.tensor tate.dual ≅ A.dual :=
  permIso (Equiv.prodPUnit _).symm (by
    intro ℓ g i j
    rw [tensor_act, Matrix.kroneckerMap_apply, dual_act tate, Matrix.transpose_apply,
      tate_act_apply]
    change _ = (Common.cyc ℚ ℓ g).val * (A.dual.act ℓ g i j) * _
    rw [mul_comm _ (A.dual.act ℓ g i j), mul_assoc, map_inv, Units.mul_inv, mul_one])

theorem dual_triv (ι : Shape) : (triv ι).dual = triv ι := by
  refine ext rfl ?_
  exact heq_of_eq (funext fun ℓ => MonoidHom.ext fun _ => by
    erw [dual_act, triv_act, Matrix.transpose_one])

theorem cartier_triv (ι : Shape) : (triv ι).cartier = (triv ι).twist :=
  congrArg twist (dual_triv ι)

theorem cartier_unit : unit.cartier = tate := cartier_triv _

theorem cartier_tate : tate.cartier = unit := by
  rw [← cartier_unit, cartier_cartier]

theorem dual_tensor : (A.tensor B).dual = A.dual.tensor B.dual := by
  refine ext rfl ?_
  exact heq_of_eq (funext fun ℓ => MonoidHom.ext fun _ => by
    erw [dual_act, tensor_act, tensor_act, dual_act, dual_act]; rfl)

theorem dual_sum : (A.sum B).dual = A.dual.sum B.dual := by
  refine ext rfl ?_
  exact heq_of_eq (funext fun ℓ => MonoidHom.ext fun _ => by
    erw [dual_act, sum_act, sum_act, dual_act, dual_act, Matrix.fromBlocks_transpose];
    rfl)

theorem cartier_sum : (A.sum B).cartier = A.cartier.sum B.cartier := by
  refine ext rfl ?_
  exact heq_of_eq (funext fun ℓ => MonoidHom.ext fun _ => by
    erw [cartier_act, sum_act, sum_act, cartier_act, cartier_act,
      Matrix.fromBlocks_transpose, Matrix.transpose_zero, Matrix.transpose_zero,
      Matrix.fromBlocks_smul, smul_zero, smul_zero])

end BSD.P4.Coeff

end OAI.NumberTheory.BirchSwinnertonDyer
