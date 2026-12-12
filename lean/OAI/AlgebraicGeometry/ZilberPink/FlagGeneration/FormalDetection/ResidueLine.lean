module

import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.FormalDetection.Coordinates
public import Mathlib.LinearAlgebra.Matrix.Vec
public import OAI.AlgebraicGeometry.ZilberPink.Availability.ComparisonGrading
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.FormalDetection.Residue

/-!
# Lines associated to compatible residues
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration

open Matrix
open scoped PowerSeries LaurentSeries Kronecker
open OAI.NumberTheory.Transcendence Groups PeriodBounds.MarkedSystems.FormalFlags

open Availability Function

namespace ResidueLines

variable {I K : Type}

def line (M : Matrix I I K) : Matrix (I × I) Unit K :=
  replicateCol Unit (vec Mᵀ)

lemma map_line {k} (M : Matrix I I K) (f : K → k) :
    (line M).map f = line (M.map f) := rfl

variable [Fintype I] [Field K]

lemma mul_line (A B M : Matrix I I K) :
    (A ⊗ₖ B) * line M = line (A * M * Bᵀ) := by
  rw [line, line, ← replicateCol_mulVec]
  nth_rw 1 [← transpose_transpose A]
  rw [kronecker_mulVec_vec, transpose_mul, transpose_mul, Matrix.mul_assoc]
  simp only [transpose_transpose]

variable [DecidableEq I]

lemma square (n : ℕ) {g : GL I K} {A B : Matrix I I K} {t : K}
    (h : g.val * A = t • (B * g.val)) :
    line (B ^ n) * (t^n • (1 : Matrix Unit Unit K)) =
      (glTens (g, glDual g)).val * line (A ^ n) := by
  have h' : SemiconjBy g.val A (t • B) := by
    rw [SemiconjBy, Matrix.smul_mul, h]
  change _ = (g.val ⊗ₖ g⁻¹.valᵀ) * line _
  rw [Matrix.mul_smul, Matrix.mul_one, mul_line, transpose_transpose, (h'.pow_right n).eq,
      Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one, smul_pow]
  rfl

def level (u : Kˣ) : GL Unit K :=
  Units.map (algebraMap K (Matrix Unit Unit K)) u

lemma level_val (u : Kˣ) : (level u).val = u.val • 1 :=
  ((Algebra.smul_def _ _).trans (mul_one _)).symm

variable {R : Diagram}

lemma painted (p : R.Pick) (n : ℤ) (Y : ComparisonFamily R Unit)
    (e : Y.H p = level (twoU ^ n)) :
    Y.GradingCompatibility p (ModuleFlag.jump n) := by
  refine ComparisonFamily.GradingCompatibility.iff_hue.mpr ⟨Y.P p, fun _ => n, ?_, ?_⟩
  · rw [e, DiagonalGrading, weightedBasisHom_apply]
    apply Units.ext
    rw [Units.val_mul, Units.val_mul, level_val]
    rw [weightDiag_val, ← smul_one_eq_diagonal, Matrix.mul_smul, Matrix.mul_one,
        Matrix.smul_mul, Units.mul_inv]
  · open PeriodBounds.FlagInterpolation in
    rw [inv_mul_cancel, scale_jump, Units.val_one]
    change _ = PeriodBounds.FlagInterpolation.push 1 _
    rw [PeriodBounds.FlagInterpolation.push_one]
    exact (FilteredComparison.std_jump n).symm

lemma line_map (n : ℕ)
    {X : ComparisonFamily R I} {C N} (m : ResidueCompatibility X C N) :
    ∃ Y : ComparisonFamily R Unit, Y.Still ∧ (∀ p, Y.GradingCompatibility p (ModuleFlag.jump (-n))) ∧
      Y.GoodMap (X.tensor X.dual) (line (C ^ n)) := by
  choose t h₁ h using m.compare
  choose u g₁ g using m.move
  let Y : ComparisonFamily R Unit :=
    ⟨fun p => level (Units.mk0 _ (pow_ne_zero n (h₁ p))),
     fun _ => level (twoU ^ (-(n : ℤ))), 1,
     fun p _ => level (Units.mk0 _ (pow_ne_zero n (g₁ p)))⟩
  refine ⟨Y,⟨fun _ _ => rfl, fun _ _ _ => rfl⟩,fun p => painted p _ _ rfl,
    fun _ => line (N ^ n), line ((N.map (Rat.castHom R.D)) ^ n), ?_⟩
  constructor <;> intros <;> simp only [Y, level_val, map_line, Matrix.map_pow]
  · exact square n (h _)
  · rw [Units.val_zpow_eq_zpow_val, twoU_val, zpow_neg, zpow_natCast, ← inv_pow]
    exact square n (m.act _)
  · rename_i p τ
    have s := square n (t:=1) ((m.spin p τ).eq.trans (one_smul ..).symm)
    rw [one_pow, one_smul] at s
    exact s
  · exact square n (g _ _)

def pair (C : Matrix I I K) (n : ℕ) : Matrix (I × I) (Unit ⊕ Unit) K :=
  line (C^n) * matFst _ _ _ + line (C^(n+1)) * matSnd _ _ _

lemma pair_map {k} [Field k] (C : Matrix I I K) (n : ℕ) (f : K →+* k) :
    (pair C n).map f = pair (C.map f) n := by
  simp only [pair, Matrix.map_add _ (_root_.map_add f), Matrix.map_mul, map_line,
    Matrix.map_pow, map_matFst, map_matSnd]

lemma pair_apply (C : Matrix I I K) (n : ℕ) (v) :
    pair C n *ᵥ v =
      vec ((v (.inl ()) • C^n + v (.inr ()) • C^(n+1))ᵀ) := by
  simp only [pair, add_mulVec, ← mulVec_mulVec, matFst_mulVec, matSnd_mulVec]
  funext i
  simp [mulVec,dotProduct,line,mul_comm,-transpose_pow]

lemma pair_injective {C : Matrix I I K} {n : ℕ}
    (ne : C^(n+1) ≠ 0) (z : C^(n+1+1) = 0) :
    Injective (pair C n).mulVec := by
  suffices ∀ v, pair C n *ᵥ v = 0 → v = 0 from
    fun v w e => sub_eq_zero.mp (this _ ((mulVec_sub ..).trans (sub_eq_zero.mpr e)))
  intro v e
  rw [pair_apply, ← vec_zero (R:=K), vec_inj, transpose_eq_zero] at e
  have h := congrArg (C * ·) e
  simp only [Matrix.mul_add, Matrix.mul_smul, ← pow_succ', Matrix.mul_zero, z, smul_zero, add_zero] at h
  have x := (smul_eq_zero.mp h).resolve_right ne
  rw [x, zero_smul, zero_add] at e
  funext i
  cases i
  · exact x
  · exact (smul_eq_zero.mp e).resolve_right ne

end ResidueLines
end OAI.AlgebraicGeometry.ZilberPink.FlagGeneration
