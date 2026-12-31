module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Variable.Pair
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.WidthRatio
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Reader

/-!
# Coupling widths in fixed ratio
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Supply Emission

variable {L : Ac.{0}} [Tensor L] {S : Script}
variable {I : Type} {d e : I → Multiplier} {r : ℝ}

namespace WidthRatio

lemma stretches (h : WidthRatio d e r) {v : Variable L S Multiplier}
    (g : v.Grows Subtype.val) : v.Stretches d e r :=
  g.stretches h.pos (fun i => (d i).2) h.le h.div

lemma stretches_real (h : WidthRatio d e r) {v : Variable L S ℝ}
    (g : v.Grows id) : v.Stretches (Vice.wide d) (Vice.wide e) r :=
  g.stretches h.pos (fun i => (d i).2) h.le h.div

end WidthRatio

end OAI.NumberTheory.Langlands.ArithmeticShtukas
