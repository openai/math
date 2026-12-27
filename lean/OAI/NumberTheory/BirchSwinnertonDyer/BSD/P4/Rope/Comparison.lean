module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rope.Program
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rope.Prediction
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rope.Beats
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rope.Impl.Access

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rope
open CategoryTheory Limits

theorem program_correct {P : Config} {C : Type*} [Category* C] [Abelian C]
    [HasLimitsOfSize.{0,0} C] {X : Sys P C} {l : X.Laws} (F : Expansion l) (he : F.Epic) :
    (program P).Correct F := by
  rw [Impl.program_eq]; exact (Impl.script_win F he).correct

theorem program_pulse {P : Config} {C : Type*} [Category* C] [Abelian C]
    {X : Sys P C} {l : X.Laws} (F : Expansion l) (he : F.Epic) :
    (program P).Pulse X := by
  rw [Impl.program_eq]; exact (Impl.script_win F he).pulse

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rope
