module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rope.Alignment
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rope.Program
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rope.Impl.Access

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rope
open CategoryTheory

theorem program_aligned {P : Config} {C : Type*} [Category* C] [Abelian C]
    {X : Sys P C} {l : X.Laws} (F : Expansion l) (he : F.Epic) :
    (program P).Aligned F := by
  rw [Impl.program_eq]; exact (Impl.script_win F he).aligned

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rope
