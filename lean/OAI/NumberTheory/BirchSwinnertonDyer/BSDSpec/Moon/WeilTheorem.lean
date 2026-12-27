module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Moon.Goal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.TracePlusFrame
import OAI.NumberTheory.BirchSwinnertonDyer.TateTheorem
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Moon.SpreadTheorem
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Moon.NFTheorem


public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Moon

theorem theoremGoal : Goal Trace.canonical := by
  exact ⟨liftGoal, tateGoal, smooth_proper_spreads, nfGoal⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Moon
