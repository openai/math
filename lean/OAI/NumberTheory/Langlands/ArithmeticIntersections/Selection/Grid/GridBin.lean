module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Grid
public import OAI.NumberTheory.Langlands.Groupoid
public import OAI.NumberTheory.Langlands.SGBin

/-! # Monoidal coherence of a slice -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Grid

open Lab

variable {K L : LabelKit} (R : Grid K L)

def bin (d : Slice) : SGBin (R.part d.lhs).sg (R.part d.rhs).sg (R.part d.total).sg where
  app A := R.combine d A
  natural g := Gate.ext fun _ => (R.combine_gate ..).symm
  mul X Y := Gate.ext fun _ => R.combine_pair ..
  unit := Gate.ext fun _ => by
    apply (R.part d.total).read_ext
    intro i
    exact Subsingleton.elim (α := K.unit) _ _

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Grid
