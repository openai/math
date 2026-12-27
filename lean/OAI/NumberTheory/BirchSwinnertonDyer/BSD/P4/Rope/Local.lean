module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rope.Program
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rope.Beats
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rope.Impl.Access

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rope
open CategoryTheory

/-- Applicability of the fixed-window recurrence. See also the formal
comparison theorem (which, in abelian categories with countable
products, may use epicity of face evaluations rather than
`Split`). -/
theorem program_sound {P : Config} {C : Type*} [Category* C] [Preadditive C]
    {X : Sys P C} (h : X.Laws) (split : X.Split) :
    (program P).Sound X := by
  rw [Impl.program_eq]; exact (Impl.script_local h split).1

theorem program_local_pulse {P : Config} {C : Type*} [Category* C] [Preadditive C]
    {X : Sys P C} (h : X.Laws) (split : X.Split) :
    (program P).Pulse X := by
  rw [Impl.program_eq]; exact (Impl.script_local h split).2

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rope
