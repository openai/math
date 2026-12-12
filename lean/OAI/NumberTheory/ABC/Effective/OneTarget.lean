module

public import OAI.NumberTheory.ABC.Effective.Criterion
import OAI.NumberTheory.ABC.Effective.Assembly
import OAI.NumberTheory.ABC.Effective.Fold.SimultaneousTransport
import OAI.NumberTheory.ABC.Effective.Price.RepeatedTarget

namespace OAI.NumberTheory.ABC.Effective

/-- Simultaneous transport and the price obstruction rule out a single saving target. -/
public theorem one_target : Criterion :=
  Assembly.criterion_of_transport Fold.simultaneous_transport Price.obstruction

end OAI.NumberTheory.ABC.Effective
