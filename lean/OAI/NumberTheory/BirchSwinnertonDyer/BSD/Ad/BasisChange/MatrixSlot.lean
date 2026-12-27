module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.MatrixCenter
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Slots

/-! Slot-fiber matrix units. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.BasisChange

open H.Row
open scoped Classical

variable {A B : Slot}

/-- A matrix unit for each slot fiber gives a basis change. -/
def ofMatU (u : ∀ i, MatU (A i)) : BasisChange A A where
  mat i := (u i).mat
  inv i := (u i)⁻¹.mat
  mi := by funext i; exact MatU.mat_mul_inv (u i)
  im := by funext i; exact MatU.mat_inv_mul (u i)

/-- A basis change gives a matrix unit for each slot fiber. -/
def toMatU (x : BasisChange A A) (i) : MatU (A i) :=
  MatU.ofDet (x.mat i)
    (isUnit_iff_ne_zero.mp (Matrix.isUnit_det_of_right_inverse (B := x.inv i) (congrFun x.mi i)))

variable (u v : ∀ i, MatU (A i)) (w : ∀ i, MatU (B i)) (x : BasisChange A A)

@[simp] theorem ofMatU_mat (i) : (ofMatU u).mat i = (u i).mat := rfl
@[simp] theorem ofMatU_inv (i) : (ofMatU u).inv i = (u i)⁻¹.mat := rfl
@[simp] theorem toMatU_mat (i) : (x.toMatU i).mat = x.mat i := rfl

@[simp] theorem ofMatU_toMatU : ofMatU x.toMatU = x := BasisChange.ext rfl
@[simp] theorem toMatU_ofMatU : (ofMatU u).toMatU = u := rfl

theorem ofMatU_mul :
    ofMatU (fun i => u i * v i) = (ofMatU u).mul (ofMatU v) := by
  apply BasisChange.ext; funext i; exact MatU.mat_mul ..

@[simp] theorem ofMatU_one : ofMatU (fun _ => 1) = refl A := by
  apply BasisChange.ext; funext i; exact MatU.mat_one

theorem ofMatU_inv_symm : ofMatU (fun i => (u i)⁻¹) = (ofMatU u).symm :=
  BasisChange.ext rfl

theorem ofMatU_kron :
    ofMatU (A := A*B) (fun i => (u i).kron (w i)) = (ofMatU u).kron (ofMatU w) := by
  apply BasisChange.ext
  funext i
  exact MatU.mat_kron ..

theorem ofMatU_perm (e : Reindex A A) : ofMatU (fun i => MatU.perm (e i)) = perm e := by
  ext; simp [MatU.perm_apply, Reindex.mat_apply, eq_comm]

theorem ofMatU_reindex (e : Reindex A B) :
    ofMatU (fun i => (u i).reindex (e i)) = (perm e).mul ((ofMatU u).mul (perm e.symm)) := by
  ext; simp

theorem perm_mul_ofMatU (e : Reindex A B) :
    (perm e).mul (ofMatU u) = (ofMatU (fun i => (u i).reindex (e i))).mul (perm e) := by
  ext; simp

@[simp] theorem unitary_ofMatU : (ofMatU u).Unitary ↔ ∀ i, (u i).Unitary :=
  ⟨fun h i => (congrFun h i).symm, fun h => funext fun i => (h i).symm⟩

theorem Unitary.ofMatU {u : ∀ i, MatU (A i)} (h : ∀ i, (u i).Unitary) :
    (ofMatU u).Unitary := (unitary_ofMatU _).mpr h

theorem Unitary.toMatU {x : BasisChange A A} (h : x.Unitary) (i) :
    (x.toMatU i).Unitary :=
  (unitary_ofMatU x.toMatU).mp (by simpa using h) i

theorem toMatU_injective : Function.Injective (toMatU (A := A)) :=
  Function.LeftInverse.injective ofMatU_toMatU

@[simp] theorem toMatU_refl (i) : (refl A).toMatU i = 1 :=
  MatU.ext MatU.mat_one.symm

@[simp] theorem toMatU_mul (y : BasisChange A A) (i) :
    (x.mul y).toMatU i = x.toMatU i * y.toMatU i :=
  MatU.ext (MatU.mat_mul (x.toMatU i) (y.toMatU i)).symm

@[simp] theorem toMatU_symm (i) :
    x.symm.toMatU i = (x.toMatU i)⁻¹ := by
  conv_lhs => rw [← ofMatU_toMatU x, ← ofMatU_inv_symm, toMatU_ofMatU]

@[simp] theorem toMatU_kron (y : BasisChange B B) (i) :
    (x.kron y).toMatU i = (x.toMatU i).kron (y.toMatU i) :=
  MatU.ext (MatU.mat_kron (x.toMatU i) (y.toMatU i)).symm

@[simp] theorem toMatU_perm (e : Reindex A A) (i) :
    (perm e).toMatU i = MatU.perm (e i) := by rw [← ofMatU_perm, toMatU_ofMatU]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.BasisChange
