module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.Coords
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.Real
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.Accessor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Columns.ColumnTransport

/-!
Archimedean reading of the arithmetic Lie coordinates.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool
open Log _root_.CategoryTheory CategoryTheory Module Common

variable {C : Context} (P : Pool C)
variable {Y : GS ℚ} [Y.IsSplitSemiAV] {a : Shape} (M : OneMotive Y a)

/-- Arithmetic coordinates read the archimedean ones. -/
theorem lie_toReal :
    (P.lie M).push (Raw.baseChange C.R.W.archAQ) = P.archLie M := by
  rw [lie_eq]
  exact (P.exists_lie M).choose_spec.1

theorem lie_col_toReal (v) :
    ((P.lie M).col v).toReal = (P.archLie M).col v := by
  rw [← lie_toReal]
  rfl

theorem lie_row_toReal (u) :
    ((P.lie M).row u).toReal = (P.archLie M).row u := by
  rw [← lie_toReal]
  rfl

variable (Y) {ι : Type} (b : Basis ι ℚ Y.Lie)

theorem c_cr :
    (P.c Y b).map C.R.W.archAQ = P.cr Y b := by
  rw [cr,← lie_toReal,Columns.push_coord]
  rfl

theorem cInv_crInv :
    (P.cInv Y b).map C.R.W.archAQ = P.crInv Y b := by
  rw [crInv,← lie_toReal,Columns.push_embed]
  rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool
