module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rope.Output
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rope.Impl.Program

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rope

/-- Universal script for the fixed-window recurrence. -/
noncomputable def program (P : Config) : Script P := by
  exact Impl.script P

theorem program_quality (P : Config) : (program P).Quality := by
  exact Impl.script_quality P

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rope
