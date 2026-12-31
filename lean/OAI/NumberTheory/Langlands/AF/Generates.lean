module

public import OAI.NumberTheory.Langlands.AF.Wire
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormPole
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form.Segment
public import OAI.NumberTheory.Langlands.AF.SubquotDense

/-!
# Generation over wires

Paper 2, e.g. fc:lev:coherent.

Models both envelope (bundles are intervals of wires), and its completion
(such forms are dense on each generic object). Also require generic
subquotient density.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.AF

open ArithmeticIntersections Arith

variable {C : Ac} {R : Arith}

/-- Forms realized as intervals of wires. -/
def intervals (F : AF C R.B) (Y : R.G) : Set (Form Y) :=
  { M | ∃ X, (F.bundle X).form.Interval M }

/-- Generation by wires. If `close`, allow closure on forms. -/
structure FormGenerates (F : AF C R.B) (close : Bool) : Prop where
  generic : (F.seq R.gen).SubquotDense
  forms (Y : R.G) : ∀ M, M ∈ if close then closure (F.intervals Y) else F.intervals Y

variable {F : AF C R.B} {close : Bool} {Y : R.G}

theorem FormGenerates.interval (h : F.FormGenerates false) (M : Form Y) :
    ∃ X, (F.bundle X).form.Interval M :=
  h.forms Y M

theorem FormGenerates.dense (h : F.FormGenerates close) (Y : R.G) :
    Dense (F.intervals Y) := by
  cases close
  · exact fun M => subset_closure (h.interval M)
  · exact h.forms Y

theorem FormGenerates.toClose (h : F.FormGenerates close) : F.FormGenerates true :=
  ⟨h.generic, h.dense⟩

end OAI.NumberTheory.Langlands.AF
