module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Dial
import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Hit

/-!
# Calibrated tape from a narrow screen

This `Plate` is our first complete stage before using prime distribution.
Its machine has actual slots and the comparison to the reader is installed.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.First

variable [Fire] {o : OrdFrame} {B : Base} {T : PlaceTower} {C : GField → ℝ}
  {N : Sky o.kit B.R} [B.Regular] [N.Good]

structure Plate (N : Sky o.kit B.R) (T : PlaceTower) (C : GField → ℝ) where
  screen : Sky.Screen B N (narrow o T C)
  valid : screen.Valid Set.univ o.labScale.rate 1

namespace Plate

open ArithmeticGeometry.Langlands

variable (P : Plate N T C)

abbrev dial := Dial.install P.valid
abbrev console := P.dial.S

omit [Fire] [B.Regular] [N.Good] in
lemma on : P.dial.On Set.univ := P.valid

def slots : Machine.SlotsOf P.console.base.toEngine :=
  letI : Nonempty (Machine.SlotsOf P.console.base.toEngine) := ⟨P.console.base.slot⟩
  Classical.epsilon fun s => (P.console.base.load s).Calibrated P.console.roller

@[instance_reducible] def machine := P.console.base.load P.slots

lemma run [N.Grouped] : P.console.Valid Set.univ := P.on.valid

variable [N.Grouped] [B.R.Grouping] [B.R.GroupingEval] [BoxBranchAPI] [ReadTheory]

lemma calibrated : P.machine.Calibrated P.console.roller := by
  have narrow : ∀ c : Case o, c.Narrow → P.console.roller.Shot Set.univ C c :=
    fun c hc => P.on.hit ⟨c,hc⟩ trivial ((c.narrow_iff.mp hc).le)
  exact Classical.epsilon_spec (P.console.base.exists_calibrated _ P.run.works narrow
    (ReadTheory.separates o))

lemma amp : P.machine.Amp :=
  P.calibrated.amplify P.run.amp

end Plate
end OAI.NumberTheory.Langlands.ArithmeticIntersections.First
