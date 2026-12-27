module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Lambda.Change
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.LieFrame
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.LieShift

/-!
# The key and class of the Lie quotient
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool
open Common _root_.CategoryTheory CategoryTheory Log Lambda
open Module Proj.Hom

variable {C : Context} (P Q : Pool C)
variable (Y : GS ℚ) [Y.IsSplitSemiAV]

def stamp : Key C.R.sat :=
  (P.lieFrame Y (finBasis ℚ Y.Lie)).key

def charge : Lambda.Class :=
  (P.lieFrame Y (finBasis ℚ Y.Lie)).val

theorem charge_eq_reduce : P.charge Y = reduce (P.stamp Y) :=
  Frame.val_eq_reduce _

theorem stamp_eq : P.stamp Y = Q.stamp Y :=
  Frame.key_col _ _ (P.shiftJ Q _) (.refl _)
    (fun _ => P.archLie_shiftJ Q Y.emptyMotive _)
    (fun p _ => P.finLie_shiftJ Q Y.emptyMotive p _)

theorem charge_eq : P.charge Y = Q.charge Y := by
  rw [charge_eq_reduce,charge_eq_reduce,P.stamp_eq Q]

variable {ι κ : Type} [Fintype ι] [Fintype κ] (b : Basis ι ℚ Y.Lie) (d : Basis κ ℚ Y.Lie)

variable {R : P2.Realization} {X Z : Raw R.W.AQ}

lemma toReal_rat (r : ℚ) (f : X ⟶ Z) : (r • f).toReal = r • f.toReal :=
  Functor.map_smul (Raw.baseChange R.W.archAQ) r f

lemma toFinite_rat (p : Nat.Primes) (r : ℚ) (f : X ⟶ Z) :
    (r • f).toFinite p = r • f.toFinite p :=
  Functor.map_smul (Raw.baseChange (R.af p)) r f

private lemma basis_preimage : (P.lieFrame Y b).Preimage (P.lieFrame Y d) (𝟙 _) := by
  intro i j
  refine ⟨d.coord j (b i) • 𝟙 _, ?_, fun p => ?_⟩
  · rw [toReal_rat,toReal_id,toReal_id,Category.id_comp,
      lieFrame_arch_col,lieFrame_arch_row,Columns.col_row]
  · rw [toFinite_rat,toFinite_id,toFinite_id,Category.id_comp,
      lieFrame_fin_col,lieFrame_fin_row,Columns.col_row]

theorem lieFrame_key : (P.lieFrame Y b).key = P.stamp Y :=
  Frame.key_eq _ _ (.refl _) (P.basis_preimage Y _ _) (P.basis_preimage Y _ _)

theorem lieFrame_val : (P.lieFrame Y b).val = P.charge Y := by
  rw [Frame.val_eq_reduce,lieFrame_key,charge_eq_reduce]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool
