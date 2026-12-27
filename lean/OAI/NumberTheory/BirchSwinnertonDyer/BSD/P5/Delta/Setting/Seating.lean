module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta.Trial
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta.Bell
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta.Seated

/-! The actual tested deck. -/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta.Setting

theorem seating_tested (s : Setting) : Tested s.seating := by
  exact s.tested

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta.Setting
