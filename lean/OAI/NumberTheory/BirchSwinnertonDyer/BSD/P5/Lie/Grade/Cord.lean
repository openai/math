module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Grade.Key
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.CoeffAPI
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Grade.Form
import Mathlib.LinearAlgebra.Matrix.Vec


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Grade

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open CategoryTheory Module Common P4
open _root_.Matrix Matrix

variable (A : AV ℚ)

/-- Adjoint similitude for inverse tensors; also used on period matrices. -/
lemma turnPair {m n k l R : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    [Fintype k] [DecidableEq k] [Fintype l] [DecidableEq l] [CommRing R]
    (M : MIso m n R) (N : MIso k l R)
    (X : Matrix k m R) (Y : Matrix n l R) (s : R)
    (Z : Matrix m k R) (hz : Z * X = 1)
    (h : X * M.val * Y = s • N.val) :
    Y * N.inv * X = s • M.inv := by
  have e : (X * M.val) * (Y * N.inv * X) = (X * M.val) * (s • M.inv) := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h, Matrix.smul_mul, N.val_inv, Matrix.smul_mul,
      Matrix.one_mul, Matrix.mul_smul, M.mul_val_inv]
  apply M.val_mul_cancel
  rw [Matrix.mul_assoc X, Matrix.mul_assoc X] at e
  simpa only [← Matrix.mul_assoc Z, hz, Matrix.one_mul] using congrArg (Z * ·) e

lemma co_simil (p : Nat.Primes) (g) :
    A.cof.act p g * ((chain A).inv.castInt ℤ_[p])ᵀ * (A.dual.cof.act p g)ᵀ =
      (cyc ℚ p g).val • ((chain A).inv.castInt ℤ_[p])ᵀ := by
  apply transpose_injective
  rw [transpose_mul, transpose_mul, transpose_smul, transpose_transpose, transpose_transpose,
    ← Matrix.mul_assoc]
  let M := (chain A).map (Int.castRingHom ℤ_[p])
  apply turnPair M M _ _ _ (A.cof.act p g⁻¹)ᵀ _ (chain_simil A p g)
  rw [← transpose_mul, ← _root_.map_mul, mul_inv_cancel, _root_.map_one, transpose_one]

/-- Pairing, in order dual × A. -/
@[no_expose] noncomputable def cord : A.dual.cof.tensor A.cof ⟶ Coeff.tate where
  matrix := .of fun _ i => (chain A).val i.2 i.1
  isEquivariant p g := by
    rw [Coeff.tate_act, Matrix.smul_mul, Matrix.one_mul, Coeff.tensor_act]
    ext i j
    exact congrFun ((vec_vecMul_kronecker _ ((chain A).val.castInt ℤ_[p]) _).trans
      (congrArg vec (chain_simil A p g))) j |>.symm

/-- Copairing. -/
@[no_expose] noncomputable def coil : Coeff.tate ⟶ A.dual.cof.tensor A.cof where
  matrix := .of fun i _ => (chain A).inv i.1 i.2
  isEquivariant p g := by
    rw [Coeff.tate_act, Matrix.mul_smul, Matrix.mul_one, Coeff.tensor_act]
    ext i j
    exact congrFun ((kronecker_mulVec_vec _ ((chain A).inv.castInt ℤ_[p])ᵀ _).trans
      (congrArg vec (co_simil A p g))) i

lemma cord_entry (i) : (cord A).matrix () i = (chain A).val i.2 i.1 := by rfl
lemma coil_entry (i) : (coil A).matrix i () = (chain A).inv i.1 i.2 := by rfl

/-- Raw bilinear form of the integer matrix. -/
def pluck (R : Type*) [CommRing R] :
    (A.dual.cof.ι → R) →ₗ[R] (A.cof.ι → R) →ₗ[R] R :=
  (dotProductBilin R R).flip.comp ((chain A).val.castInt R).toLin'

lemma pluck_apply (R : Type*) [CommRing R] (y x) :
    pluck A R y x = x ⬝ᵥ ((chain A).val.castInt R) *ᵥ y := rfl

lemma cord_pluck (R : Type*) [CommRing R] (y x) :
    ((cord A).matrix.castInt R *ᵥ (fun i => y i.1 * x i.2)) () = pluck A R y x := by
  rw [pluck_apply]
  change ∑ i : A.dual.cof.ι × A.cof.ι, ((chain A).val i.2 i.1 : R) * (y i.1 * x i.2) =
    ∑ i, x i * ∑ j, ((chain A).val i j : R) * y j
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← mul_assoc, mul_comm]

/-- Archimedean period pairing. -/
@[no_expose] noncomputable def chime :
    (A.dual.cof.ι → ℂ) →ₗ[ℂ] (A.cof.ι → ℂ) →ₗ[ℂ] ℂ :=
  (2 * Real.pi * Complex.I) • pluck A ℂ

lemma chime_apply (y x) :
    chime A y x = 2 * Real.pi * Complex.I * pluck A ℂ y x := by rfl

lemma chime_eq (y x) :
    chime A y x = 2 * Real.pi * Complex.I *
      ((cord A).matrix.castInt ℂ *ᵥ (fun i => y i.1 * x i.2)) () := by
  rw [chime_apply, cord_pluck]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Grade
