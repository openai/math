module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.Jet
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.MarkChart
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CoeffGeo
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Columns.ColumnTransport
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.LieBC

/-!
Finite Lie coordinates by the jet and Kummer comparisons.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool
open Log _root_.CategoryTheory CategoryTheory Module Common

variable {C : Context} (P : Pool C)

section
variable (Y : GS ℚ) [Y.IsSplitSemiAV] (p : Nat.Primes)

variable {ι : Type} (b : Basis ι ℚ Y.Lie)

def cp : Matrix ι (P.J Y.primary).shape (C.R.F p) :=
  (P.jetJ Y.primary p).coord (Y.emptyMotive.tangentBasis p b) ()

def cpInv : Matrix (P.J Y.primary).shape ι (C.R.F p) :=
  (P.jetJ Y.primary p).embed (Y.emptyMotive.tangentBasis p b) ()

lemma cp_apply (i a) :
    P.cp Y p b i a = ((P.jetJ Y.primary p).row ((Y.emptyMotive.tangentBasis p b).coord i)).matrix () a := rfl

lemma cpInv_apply (a i) :
    P.cpInv Y p b a i = ((P.jetJ Y.primary p).col ((Y.emptyMotive.tangentBasis p b) i)).matrix a () := rfl

lemma cp_proj :
    P.cp Y p b * ((P.J Y.primary).finite p).proj = P.cp Y p b :=
  Columns.coord_proj ..

lemma proj_cpInv :
    ((P.J Y.primary).finite p).proj * P.cpInv Y p b = P.cpInv Y p b :=
  Columns.proj_embed ..

lemma cp_unit_diag :
    ((Raw.unit C.R.A).finite p).proj () () = 1 := by
  change C.R.af p (C.R.W.aAQ 1) = 1
  simp

lemma cp_cpInv [DecidableEq ι] :
    P.cp Y p b * P.cpInv Y p b = 1 :=
  Columns.coord_embed _ _ _ (cp_unit_diag p)

variable [Fintype ι]

lemma cpInv_cp :
    P.cpInv Y p b * P.cp Y p b = ((P.J Y.primary).finite p).proj := by
  let : Subsingleton (((Raw.unit C.R.A).finite p).shape) := inferInstanceAs (Subsingleton Unit)
  exact Columns.embed_coord ..

variable [DecidableEq ι]

/-- Coordinate isomorphism. -/
def cpIso : ((P.J Y.primary).finite p) ≅ Raw.free (C.R.F p) (.of ι) := by
  letI : Subsingleton (((Raw.unit C.R.A).finite p).shape) := inferInstanceAs (Subsingleton Unit)
  exact (P.jetJ Y.primary p).iso (Y.emptyMotive.tangentBasis p b) () (cp_unit_diag p)

@[simp] lemma cpIso_hom_matrix : (P.cpIso Y p b).hom.matrix = P.cp Y p b := rfl

@[simp] lemma cpIso_inv_matrix : (P.cpIso Y p b).inv.matrix = P.cpInv Y p b := rfl

end

/-! Read as columns for rational vectors via the Lie algebra form. -/

private theorem lie_form (Y : GS ℚ) [Y.IsSplitSemiAV] (p : Nat.Primes) :
    Columns.IsForm (K := ℚ_[p]) (Y.lieExtend ℚ_[p]) := by
  let b := Module.finBasis ℚ Y.Lie
  exact ⟨_, inferInstance, b, Y.lieBasisOver ℚ_[p] b,
    fun i => (Y.lieBasisOver_apply ..).symm⟩

variable {Y : GS ℚ} [Y.IsSplitSemiAV] {a : Shape} (M : OneMotive Y a) (p : Nat.Primes)

@[no_expose] def finLie :
    Columns ℚ Y.Lie ((Raw.unit C.R.A).finite p) ((P.J M.primary).finite p) :=
  ((P.jetJ M.primary p).reindex (M.cofLieChart p).symm).restrict (lie_form Y p)

theorem finLie_col (x) :
    (P.finLie M p).col x =
      (P.jetJ M.primary p).col ((M.cofLieChart p).symm (Y.lieExtend ℚ_[p] x)) := by
  rw [finLie, Columns.restrict_col, Columns.reindex_col]
  rfl

variable {ι : Type} (b : Basis ι ℚ Y.Lie)

theorem finLie_col_basis (i) :
    (P.finLie M p).col (b i) = (P.jetJ M.primary p).col (M.tangentBasis p b i) := by
  rw [finLie_col, OneMotive.tangentBasis, Basis.map_apply, Y.lieBasisOver_apply]

theorem finLie_row_basis [Fintype ι] (i) :
    (P.finLie M p).row (b.coord i) =
      (P.jetJ M.primary p).row ((M.tangentBasis p b).coord i) := by
  apply (P.finLie M p).col_basis_ext b
  intro j
  classical
  rw [Columns.col_row, finLie_col_basis, Columns.col_row]
  erw [b.coord_apply, (M.tangentBasis p b).coord_apply,
    b.repr_self_apply, (M.tangentBasis p b).repr_self_apply]
  split_ifs <;> simp

theorem finLie_col_ι (x) :
    (P.finLie Y.emptyMotive p).col x ≫
      (P.jmap Y.primary M.primary M.ι.geo).finite p =
      (P.finLie M p).col x := by
  rw [finLie_col,finLie_col,OneMotive.cofLieChart_empty,M.cofLieChart_symm]
  exact P.jetJ_mapJ p (⟨M.ι⟩ : Y.primary ⟶ M.primary) _

variable (Y)

theorem finLie_embed :
    (P.finLie Y.emptyMotive p).embed b () = P.cpInv Y p b := by
  ext a i
  rw [Columns.embed_apply,finLie_col_basis,cpInv_apply]

theorem finLie_coord [Fintype ι] :
    (P.finLie Y.emptyMotive p).coord b () = P.cp Y p b := by
  ext a i
  rw [Columns.coord_apply,finLie_row_basis,cp_apply]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool
