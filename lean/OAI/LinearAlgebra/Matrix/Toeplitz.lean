module

public import OAI.Analysis.PermutationMatrix
public import OAI.NumberTheory.Transcendence.MumfordTate.L.Tape
import OAI.NumberTheory.Transcendence.MumfordTate.L.TapeAlgebra
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Truncated multiplication and Taylor translation

Block Toeplitz matrices implement multiplication by a matrix of formal power series. These
identities give their composition and determinant and the interaction with translation.
-/

@[expose] public noncomputable section

namespace OAI.LinearAlgebra.Matrix
open OAI.NumberTheory.Transcendence.MumfordTate.L _root_.Matrix PowerSeries
open Equiv (Perm)
open scoped Kronecker

section
variable {m : Type}

/-- Truncated multiplication by a matrix of formal power series. -/
abbrev truncatedMul (D : ℕ) (F : Matrix m m (PowerSeries ℂ)) :
    Matrix (Fin D × m) (Fin D × m) ℂ :=
  conv D D F

/-- Translation by `x` on Taylor coefficient slots. -/
def translateJet (m : Type) [DecidableEq m] (D : ℕ) (x : ℂ) : Matrix (Fin D × m) (Fin D × m) ℂ :=
  shiftMatrix D D x ⊗ₖ 1

variable [DecidableEq m] [Fintype m]

/-- Constant permutation on each jet slot. -/
def permuteJets (D : ℕ) : Perm m →* GL (Fin D × m) ℂ :=
  MonoidHom.toHomUnits {
    toFun := fun e => (1 : Matrix (Fin D) (Fin D) ℂ) ⊗ₖ e.pmat ℂ
    map_one' := by simp only [Equiv.pmat_one, one_kronecker_one]
    map_mul' := by
      intro e f
      simp only [Equiv.pmat_mul_perm, ← mul_kronecker_mul, mul_one]
  }

lemma permuteJets_val (D : ℕ) (e : Perm m) : (permuteJets D e).val = 1 ⊗ₖ e.pmat ℂ := rfl

end

variable {m : Type} (D : ℕ)

lemma truncatedMul_apply (F : Matrix m m ℂ⟦X⟧) (i j : Fin D × m) :
    truncatedMul D F i j =
      if j.1.val ≤ i.1.val then coeff (i.1.val - j.1.val) (F i.2 j.2) else 0 :=
  rfl

lemma truncatedMul_mul [Fintype m] (F G : Matrix m m ℂ⟦X⟧) :
    truncatedMul D (F * G) = truncatedMul D F * truncatedMul D G :=
  (conv_mul_conv le_rfl F G).symm

lemma truncatedMul_C (A : Matrix m m ℂ) : truncatedMul D (A.map C) = 1 ⊗ₖ A :=
  conv_map_C A

variable [DecidableEq m]

lemma truncatedMul_one : truncatedMul D (1 : Matrix m m ℂ⟦X⟧) = 1 :=
  conv_one

@[simp] lemma translateJet_zero : translateJet m D 0 = 1 := by
  rw [translateJet, shiftMatrix_zero, one_kronecker_one]

variable [Fintype m]

lemma truncatedMul_pmat (e : Perm m) : truncatedMul D (e.pmat ℂ⟦X⟧) = (permuteJets D e).val := by
  simpa only [Equiv.pmat_map, permuteJets_val] using truncatedMul_C D (e.pmat ℂ)

lemma translateJet_add (x y : ℂ) : translateJet m D (x + y) = translateJet m D x * translateJet m D y := by
  unfold translateJet
  rw [← mul_kronecker_mul, shiftMatrix_mul_shiftMatrix _ le_rfl, mul_one]

lemma commute_permuteJets_translateJet (e : Perm m) (x : ℂ) :
    Commute (permuteJets D e).val (translateJet m D x) := by
  simp only [Commute, SemiconjBy, permuteJets_val, translateJet, ← mul_kronecker_mul, one_mul, mul_one]

lemma det_translateJet (x : ℂ) : (translateJet m D x).det = 1 := by
  rw [translateJet, det_kronecker, det_of_isUpperTriangular]
  · simp [shiftMatrix]
  · exact fun i j h => by
      have hj : j.val < i.val := h
      simp [shiftMatrix, Nat.choose_eq_zero_of_lt hj]

lemma det_truncatedMul (F : Matrix m m ℂ⟦X⟧) :
    (truncatedMul D F).det = (F.map constantCoeff).det ^ D := by
  let φ (i : Fin D × m) := OrderDual.toDual i.1
  have ht (G : Matrix m m ℂ⟦X⟧) : (truncatedMul D G).BlockTriangular φ :=
    fun _ _ h => ite_eq_right (not_le_of_gt (show _ < _ from h))
  let A := F.map constantCoeff
  have he (a) : (truncatedMul D F).toSquareBlock φ a = (truncatedMul D (A.map C)).toSquareBlock φ a := by
    ext ⟨⟨b, i⟩, hb⟩ ⟨⟨c, j⟩, hc⟩
    have eq : b = c := hb.trans hc.symm
    change truncatedMul D F (b,i) (c,j) = truncatedMul D (A.map C) (b,i) (c,j)
    simp [eq, truncatedMul_apply, coeff_zero_eq_constantCoeff_apply, A]
  have E : (truncatedMul D F).det = (truncatedMul D (A.map C)).det := by
    rw [(ht F).det, (ht _).det]
    simp only [he]
  rw [E, truncatedMul_C, det_kronecker, det_one, one_pow, one_mul, Fintype.card_fin]

end OAI.LinearAlgebra.Matrix
