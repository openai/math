module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Charter
import all OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.SupportReal
import all OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Relations
import all OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Rational
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.SupportReal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Rational
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Relations

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Contract

theorem eq_realSupport (R : Realization) :
    R.realSupport = R.program.real := by
  rfl

theorem eq_relations (R : Realization) (m) [NeZero m] :
    R.relations m = R.program.system m := by
  rfl

theorem eq_Λsupport (R : Realization) :
    R.Λsupport = R.program.rational := by
  rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Contract
