module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.CR
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Columns.ColumnMatrix

/-!
Archimedean Lie coordinate matrices from the Hodge comparison.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool
open Log _root_.CategoryTheory CategoryTheory Module Common

variable {C : Context} (P : Pool C)
variable (Y : GS ℚ) [Y.IsSplitSemiAV]
variable {ι : Type} (b : Basis ι ℚ Y.Lie)

def cr : Matrix ι (P.J Y.primary).shape (CategoryTheory.End C.R.W.arch) :=
  (P.archLie Y.emptyMotive).coord b ()

def crInv : Matrix (P.J Y.primary).shape ι (CategoryTheory.End C.R.W.arch) :=
  (P.archLie Y.emptyMotive).embed b ()

lemma cr_apply (i a) :
    P.cr Y b i a = ((P.archLie Y.emptyMotive).row (b.coord i)).matrix () a := rfl

lemma crInv_apply (a i) :
    P.crInv Y b a i = ((P.archLie Y.emptyMotive).col (b i)).matrix a () := rfl

lemma cr_proj :
    P.cr Y b * (P.J Y.primary).real.proj = P.cr Y b :=
  Columns.coord_proj ..

lemma proj_crInv :
    (P.J Y.primary).real.proj * P.crInv Y b = P.crInv Y b :=
  Columns.proj_embed ..

lemma cr_unit_diag :
    (Raw.unit C.R.A).real.proj () () = 1 := by
  change (C.R.W.archAQ.comp C.R.W.aAQ) 1 = 1
  exact map_one _

lemma cr_crInv [DecidableEq ι] :
    P.cr Y b * P.crInv Y b = 1 :=
  Columns.coord_embed _ _ _ cr_unit_diag

variable [Fintype ι]

lemma crInv_cr :
    P.crInv Y b * P.cr Y b = (P.J Y.primary).real.proj := by
  let : Subsingleton ((Raw.unit C.R.A).real.shape) := inferInstanceAs (Subsingleton Unit)
  exact Columns.embed_coord ..

variable [DecidableEq ι]

/-- Coordinate isomorphism. -/
def crIso : (P.J Y.primary).real ≅ Raw.free (CategoryTheory.End C.R.W.arch) (.of ι) := by
  letI : Subsingleton ((Raw.unit C.R.A).real.shape) := inferInstanceAs (Subsingleton Unit)
  exact (P.archLie Y.emptyMotive).iso b () cr_unit_diag

@[simp] lemma crIso_hom_matrix : (P.crIso Y b).hom.matrix = P.cr Y b := rfl

@[simp] lemma crIso_inv_matrix : (P.crIso Y b).inv.matrix = P.crInv Y b := rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool
