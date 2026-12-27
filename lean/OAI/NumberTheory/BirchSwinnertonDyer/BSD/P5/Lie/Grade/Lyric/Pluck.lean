module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Grade.Lyric
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.AtFinite
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.TestF

/-!
# The finite column formula

The co-pairing expression already lands in Fil (after contracting left).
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

open Proj.Hom

lemma finite_output (p) (w : Desk A) (y : (Y).dR p) :
    (P.jetD Y p).col y ≫ (output P A w).toFinite p =
      ((B).lieDualOver ℚ_[p] w (pitch _ p y)) • 𝟙 _ := by
  rw [output, toFinite_comp, P.jetD_projJ_assoc]
  have h : ((P.lie (B).emptyMotive).row w).toFinite p =
      (P.jetJ Y p).row (((B).lieDualOver ℚ_[p] w).comp ((B).cofLieChart p).toLinearMap) := by
    rw [show ((P.lie (B).emptyMotive).row w).toFinite p =
      (P.finLie (B).emptyMotive p).row w from by rw [← P.lie_toFinite]; rfl]
    apply (P.finLie (B).emptyMotive p).col_ext
    intro v
    erw [Columns.col_row, P.finLie_col, OneMotive.cofLieChart_empty, Columns.col_row,
      LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
      GS.lieDualOver_lieExtend]
    rw [algebraMap_smul]
  rw [h, Columns.col_row]
  rfl

variable {P Q A} (l : Lyric P Q A)

lemma lands (w : Desk A) (p) :
    liftCol (l.d.map (C.R.af p)) ((output P A w).toFinite p).matrix =
      ((Q.jetD X p).col ((harmony A p).symm ((B).lieDualOver ℚ_[p] w))).matrix := by
  obtain ⟨ι,_,y,x,h,mix⟩ := harmony_dispersion A p
  refine (liftCol_read _ _ _ (l.d_fin p h) _ (fun i =>
    (B).lieDualOver ℚ_[p] w (pitch _ p (y i))) ?_).trans ?_
  · intro i
    rw [← matrix_comp, finite_output, matrix_smul, matrix_id]
    have k : ((U).finite p).proj = 1 :=
      Matrix.ext (fun _ _ => Pool.cp_unit_diag p)
    rw [k]
  · rw [mix, Columns.col_sum, Raw.matrix_sum]
    simp only [Columns.col_smul, matrix_smul]

lemma col_fin (w : Desk A) (p) :
    (l.col w).toFinite p = (Q.jetF X p).col ((harmony A p).symm ((B).lieDualOver ℚ_[p] w)) := by
  let x := (harmony A p).symm ((B).lieDualOver ℚ_[p] w)
  apply ext_matrix
  change (l.col w).matrix.map _ = _
  rw [col, matrix_hom, Matrix.map_mul, liftCol_map]
  change ((Q.projF X).finite p).matrix *
    liftCol _ ((output P A w).toFinite p).matrix = _
  rw [l.lands, ← matrix_comp, ← Q.jetF_incF X p x, Category.assoc, ← finite_comp,
    Q.incF_projF, finite_id, Category.comp_id]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Grade.Lyric
