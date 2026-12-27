module
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.Exists
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.Raw
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Proj.Raw
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CoeffGeo
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Lie
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Columns.ColumnMatrix

/-!
# Lie coordinates

Arithmetic Lie coordinates for split semiabelian varieties over ℚ.
`P.lie M` is a basis-free identification for a (possibly marked) motive:
the Lie quotient `P.J` (on its primary coefficient, rationalized)
is identified with the rational Lie algebra tensored with the unit.
We also name the coordinate matrices `P.c Y b` for the variety itself.

For the finite jet and archimedean formulas see adjacent modules.

-/

public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool
open Log _root_.CategoryTheory CategoryTheory Module Common

variable {C : Context} (P : Pool C)
variable {Y : GS ℚ} [Y.IsSplitSemiAV]

/-- Arithmetic Lie coordinates. -/
noncomputable def lie {a : Shape} (M : OneMotive Y a) :
    Columns ℚ Y.Lie ((Raw.unit C.R.A).rational) ((P.J M.primary).rational) := by
  exact (P.exists_lie M).choose

@[expose] section

variable (Y)
variable {ι : Type} (b : Basis ι ℚ Y.Lie)

def c : Matrix ι (P.J Y.primary).shape C.R.AQ :=
  (P.lie Y.emptyMotive).coord b ()

def cInv : Matrix (P.J Y.primary).shape ι C.R.AQ :=
  (P.lie Y.emptyMotive).embed b ()

lemma c_apply (i a) :
    P.c Y b i a = ((P.lie Y.emptyMotive).row (b.coord i)).matrix () a := rfl

lemma cInv_apply (a i) :
    P.cInv Y b a i = ((P.lie Y.emptyMotive).col (b i)).matrix a () := rfl

lemma c_proj :
    P.c Y b * (P.J Y.primary).rational.proj = P.c Y b :=
  Columns.coord_proj ..

lemma proj_cInv :
    (P.J Y.primary).rational.proj * P.cInv Y b = P.cInv Y b :=
  Columns.proj_embed ..

lemma c_unit_diag :
    (Raw.unit C.R.A).rational.proj () () = 1 := by
  change C.R.W.aAQ 1 = 1
  exact map_one _

lemma c_cInv [DecidableEq ι] :
    P.c Y b * P.cInv Y b = 1 :=
  Columns.coord_embed _ _ _ c_unit_diag

variable [Fintype ι]

lemma cInv_c :
    P.cInv Y b * P.c Y b = (P.J Y.primary).rational.proj := by
  let : Subsingleton ((Raw.unit C.R.A).rational.shape) := inferInstanceAs (Subsingleton Unit)
  exact Columns.embed_coord ..

variable [DecidableEq ι]

/-- Coordinate isomorphism. -/
def cIso : (P.J Y.primary).rational ≅ Raw.free C.R.AQ (.of ι) := by
  letI : Subsingleton ((Raw.unit C.R.A).rational.shape) := inferInstanceAs (Subsingleton Unit)
  exact (P.lie Y.emptyMotive).iso b () c_unit_diag

@[simp] lemma cIso_hom_matrix : (P.cIso Y b).hom.matrix = P.c Y b := rfl

@[simp] lemma cIso_inv_matrix : (P.cIso Y b).inv.matrix = P.cInv Y b := rfl

end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool
