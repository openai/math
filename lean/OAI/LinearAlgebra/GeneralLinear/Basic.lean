module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
public import Mathlib.LinearAlgebra.Matrix.Permutation

/-! # Diagonal, permutation and inverse-transpose matrices -/

@[expose] public section
noncomputable section
open Matrix

namespace OAI.LinearAlgebra.GeneralLinear

abbrev Mat (m n : ℕ) (R : Type) := Matrix (Fin m) (Fin n) R
abbrev Gn (n : ℕ) (R : Type) [CommRing R] := GL (Fin n) R

namespace Gn

variable {m n : ℕ} {R S : Type} [CommRing R] [CommRing S]

-- Wrappers. `Gn.map` sometimes needs explicit (n:=n).
abbrev map (f : R →+* S) : Gn n R →* Gn n S := GeneralLinearGroup.map f
abbrev det : Gn n R →* Rˣ := GeneralLinearGroup.det
abbrev scalar (n : ℕ) : Rˣ →* Gn n R := GeneralLinearGroup.scalar _

def perm (R : Type) [CommRing R] : Equiv.Perm (Fin n) →* Gn n R :=
  Matrix.permMatrixHom.toHomUnits

lemma val_perm (w : Equiv.Perm (Fin n)) :
    (perm R w).val = (w⁻¹).permMatrix R := rfl

lemma perm_apply (w : Equiv.Perm (Fin n)) (i j : Fin n) :
    perm R w i j = if i = w j then 1 else 0 := by
  simp [val_perm, Equiv.symm_apply_eq]

def w0 (n : ℕ) (R : Type) [CommRing R] : Gn n R :=
  perm R Fin.revPerm

@[simp] lemma inv_w0 : (w0 n R)⁻¹ = w0 n R := by
  rw [w0, ← map_inv]
  rfl

def diag : (Fin n → Rˣ) →* Gn n R := MonoidHom.toHomUnits {
  toFun a := diagonal fun i => (a i).val
  map_one' := diagonal_one
  map_mul' _ _ := (diagonal_mul_diagonal _ _).symm
}
@[simp] lemma val_diag (a : Fin n → Rˣ) :
    (diag a).val = diagonal (fun i => (a i).val) := rfl

@[simp] lemma det_diag (a : Fin n → Rˣ) : det (diag a) = ∏ i, a i := by
  apply Units.ext
  simp [det]

def tinv : Gn n R ≃* Gn n R :=
  let t (g : Gn n R) : Gn n R := {
    val := g.invᵀ
    inv := g.valᵀ
    val_inv := by rw [← transpose_mul, g.val_inv, transpose_one]
    inv_val := by rw [← transpose_mul, g.inv_val, transpose_one]
  }
  { toFun := t, invFun := t
    left_inv := fun _ => rfl, right_inv := fun _ => rfl
    map_mul' := fun g h => Units.ext <| transpose_mul h.inv g.inv }

@[simp] lemma val_tinv (g : Gn n R) : (tinv g).val = (g⁻¹).valᵀ := rfl
@[simp] lemma tinv_symm : tinv.symm = (tinv : Gn n R ≃* Gn n R) := rfl
@[simp] lemma tinv_tinv (g : Gn n R) : tinv (tinv g) = g := rfl

@[simp] theorem det_tinv (g : Gn n R) : det (tinv g) = (det g)⁻¹ := by
  rw [← map_inv]
  apply Units.ext
  exact Matrix.det_transpose _

@[simp] theorem det_scalar (x : Rˣ) : det (scalar n x) = x ^ n := by
  simp [scalar, det, GeneralLinearGroup.det_scalar]

@[simp] theorem tinv_scalar (x : Rˣ) : tinv (scalar n x) = scalar n x⁻¹ := by
  rw [map_inv]
  apply Units.ext
  rw [val_tinv, ← map_inv]
  exact diagonal_transpose _

variable (f : R →+* S)

theorem val_map (g : Gn n R) : (map f g).val = g.val.map f := rfl

theorem det_map (g : Gn n R) :
    det (map f g) = Units.map f.toMonoidHom (det g) := GeneralLinearGroup.map_det f g

theorem map_tinv (g : Gn n R) : map f (tinv g) = tinv (map f g) := rfl

theorem map_scalar (x : Rˣ) :
    map f (scalar n x) = scalar n (Units.map f.toMonoidHom x) := by
  ext i j
  simp [scalar, diagonal_apply, apply_ite f]

theorem map_diag (a : Fin n → Rˣ) :
    map f (diag a) = diag (fun i => Units.map f.toMonoidHom (a i)) := by
  ext i j
  simp [diagonal_apply, apply_ite f]

theorem map_perm (w : Equiv.Perm (Fin n)) :
    map f (perm R w) = perm S w := by
  ext i j
  simp [perm_apply, apply_ite f]

theorem map_w0 : map f (w0 n R) = w0 n S := map_perm _ _

end Gn
end OAI.LinearAlgebra.GeneralLinear
