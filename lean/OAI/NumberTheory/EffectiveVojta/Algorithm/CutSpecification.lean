module

public import OAI.NumberTheory.EffectiveVojta.CutSolver.Specification
public import OAI.NumberTheory.EffectiveVojta.Algorithm.ViolationTest

/-! # Interface to proof search -/

@[expose] public section

namespace OAI.NumberTheory.EffectiveVojta.Algorithm

/-- Sort of number field elements. -/
abbrev fieldSort : Fam World :=
  ⟨tag% "Algorithm.fieldSort", World.F, fun _ => inferInstance⟩

/-- Client data for the cut solver. -/
def task : CutSolver.Ctx Packet Params fieldSort :=
  ⟨World.β, World.xs, World.slack, Bad⟩

/-- If any world can reject the answer, proof search may *not* return it. -/
abbrev Reject : World → Query → Answer → Prop :=
  task.Reject

end OAI.NumberTheory.EffectiveVojta.Algorithm
