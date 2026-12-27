module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Moon.NF
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Moon.Spread


public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Moon

/-- The lisse pole formula, its smooth proper application over finitely generated fields,
and the smooth proper case over number fields with good factors. -/
structure Goal (F : Trace.Framing) : Prop where
  lift : LiftGoal
  tate : TateGoal
  spread : SpreadGoal
  nf : NFGoal F

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Moon
