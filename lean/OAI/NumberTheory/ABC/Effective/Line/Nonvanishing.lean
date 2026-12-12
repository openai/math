module

public import OAI.NumberTheory.ABC.Effective.Line.Statement
import OAI.NumberTheory.ABC.Effective.Line.FrobeniusComparison
import OAI.NumberTheory.ABC.Effective.Line.ValuedZeroEstimate
import OAI.NumberTheory.ABC.Effective.Line.DerivativeEstimate
import OAI.NumberTheory.ABC.Effective.Line.SpanIdentity
import OAI.NumberTheory.ABC.Effective.Line.DegreeRestoration
import OAI.NumberTheory.ABC.Count.Main
import OAI.NumberTheory.ABC.Effective.Line.Specialization

/-!
# Nonvanishing on the line

Frobenius comparison gives a valued zero estimate and hence a large
invariant derivative. The span identity and degree restoration then
yield a nonvanishing polynomial at each admissible ratio.
-/

namespace OAI.NumberTheory.ABC.Effective.Line

public theorem nonvanishing : Nonvanishing := by
  refine Specialize.reduction ABC.Count.auxBound ?_ restore
  intro s T _
  exact (derivativeBound (Valued.estimate Root.comparison) (Fin 2) s T).mono
    (fun _ h => Span.identity h)

end OAI.NumberTheory.ABC.Effective.Line
