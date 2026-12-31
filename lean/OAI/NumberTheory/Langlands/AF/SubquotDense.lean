module

public import OAI.NumberTheory.Langlands.AbelConcrete

@[expose] public section

namespace OAI.NumberTheory.Langlands.AF

variable {C D : Ac} [Abel D]

/-- Each object in the target is a subquotient of some image. -/
def SubquotDense (F : AF C D) : Prop :=
  ∀ Y : D, ∃ (X : C) (Z : D) (i : Mor Z (F X)) (p : Mor Z Y), i.Monic ∧ p.Epic

end OAI.NumberTheory.Langlands.AF
