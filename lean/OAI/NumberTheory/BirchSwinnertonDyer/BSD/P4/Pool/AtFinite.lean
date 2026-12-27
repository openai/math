module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.Coords
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.Finite
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.Accessor

/-!
Finite reading of the arithmetic Lie coordinates.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool
open Log _root_.CategoryTheory CategoryTheory Module Common

variable {C : Context} (P : Pool C)
variable {Y : GS ℚ} [Y.IsSplitSemiAV] {a : Shape} (M : OneMotive Y a)
variable (p : Nat.Primes)

/-- Arithmetic coordinates read the finite ones. -/
theorem lie_toFinite :
    (P.lie M).push (Raw.baseChange (C.R.af p)) = P.finLie M p := by
  rw [lie_eq]
  exact (P.exists_lie M).choose_spec.2 p

theorem lie_col_toFinite (x) :
    ((P.lie M).col x).toFinite p =
      (P.jetJ M.primary p).col ((M.cofLieChart p).symm (Y.lieExtend ℚ_[p] x)) := by
  rw [← finLie_col,← lie_toFinite]
  rfl

variable {ι : Type} (b : Basis ι ℚ Y.Lie)

theorem lie_col_basis_toFinite (i) :
    ((P.lie M).col (b i)).toFinite p =
      (P.jetJ M.primary p).col (M.tangentBasis p b i) := by
  rw [← finLie_col_basis,← lie_toFinite]
  rfl

theorem lie_row_basis_toFinite [Fintype ι] (i) :
    ((P.lie M).row (b.coord i)).toFinite p =
      (P.jetJ M.primary p).row ((M.tangentBasis p b).coord i) := by
  rw [← finLie_row_basis,← lie_toFinite]
  rfl

variable (Y)

theorem c_cp [Fintype ι] :
    (P.c Y b).map (C.R.af p) = P.cp Y p b := by
  rw [← finLie_coord,← lie_toFinite,Columns.push_coord]
  rfl

theorem cInv_cpInv :
    (P.cInv Y b).map (C.R.af p) = P.cpInv Y p b := by
  rw [← finLie_embed,← lie_toFinite,Columns.push_embed]
  rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool
