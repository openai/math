module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Grade.Lyric
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Primary.Mirror

/-!
# Archimedean pairing reading for conjugation-real left column
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Grade.Lyric
open _root_.CategoryTheory CategoryTheory Module Common P4 Log Collar
open scoped _root_.Matrix ComplexConjugate

variable {C : Context} (P Q : Pool C) (A : AV ℚ)
local notation "B" => A.dual
local notation "Y" => A.dual.primary
local notation "X" => A.primary
local notation "T" => Primary.tate
local notation "U" => Raw.unit C.R.A

local notation "ζ" => (2 * Real.pi * Complex.I : ℂ)
open Proj.Hom

private lemma tune (z : (T).obj.ι → ℂ) :
    Q.cCol T z ≫ (tone Q).inv.toReal = Q.cMass (ζ * z ()) := by
  have h : Q.cCol T z = Q.cMass (ζ * z ()) ≫ (tone Q).hom.toReal := by
    rw [(tone_ok Q).arch]
    refine Q.psi_ext T ?_
    rintro ⟨⟩
    rw [Q.cCol_psi, Category.assoc, Q.cCol_psi, Q.cMass_mul, mul_right_comm,
      mul_inv_cancel₀, one_mul]
    exact mul_ne_zero (mul_ne_zero (by norm_num)
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  have k : (tone Q).hom.toReal ≫ (tone Q).inv.toReal = 𝟙 _ :=
    ((Raw.baseChange C.R.W.archAQ).mapIso (tone Q)).hom_inv_id
  rw [h, Category.assoc, k, Category.comp_id]

variable {P Q A} (l : Lyric P Q A)

def vibrato (y : (B).cof.ι → ℂ) := tap (l.e.map C.R.W.archAQ) (P.cCol Y y).matrix

private lemma count {y} (hy : (Y).EvenCol y) (x) :
    l.vibrato y * (Q.cCol X x).matrix = (Q.cMass (chime A y x)).matrix := by
  rw [vibrato, tap_mul, e, Matrix.map_mul, Matrix.mul_assoc, chime_eq,
    l.pairing.arch _ _ _ hy rfl, ← tune]
  rfl

variable (A Q) in
lemma cCol_chime (y x) :
    Q.cCol X x ≫ Q.cRow X (fun i => chime A y (Pi.single i 1)) =
      Q.cMass (chime A y x) := by
  rw [Q.cCol_cRow]
  congr 1
  calc
    _ = chime A y (∑ i, x i • Pi.single i 1) := by
      simp only [map_sum, map_smul, smul_eq_mul, dotProduct]
      exact Finset.sum_congr rfl fun _ _ => mul_comm ..
    _ = chime A y x := by
      congr 1
      funext i
      simp [Finset.sum_apply, Pi.single_apply]

lemma vibrato_eq {y} (hy : (Y).EvenCol y) :
    l.vibrato y * matrix (𝟙 (Q.D X).real) =
      (Q.cRow X (fun i => chime A y (Pi.single i 1))).matrix := by
  conv => rhs; rw [← Category.id_comp (Q.cRow _ _), matrix_comp]
  rw [← Q.sum_cRow_cCol X (ι := (X).obj.ι) 1 1 (by simp), Raw.matrix_sum, Matrix.mul_sum, Matrix.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [matrix_comp, ← Matrix.mul_assoc, ← Matrix.mul_assoc, l.count hy]
  congr 1
  rw [← matrix_comp, cCol_chime]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Grade.Lyric
