module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Cap.ArityAPI.Arity
public import OAI.NumberTheory.Langlands.ED.Code.Unary
import OAI.NumberTheory.Langlands.BlochKato.TP.Cap.Arity.ArityLift
import OAI.NumberTheory.Langlands.BlochKato.TP.Cap.Arity.ArityExchange

/-!
# High arity cap lift
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Cap

open ED ED.Torsion

theorem arityAPI [Division] [TorsionData] [Code.Phases] [Code.PhaseLaws] [Code.UnaryLaws]
    [Quartic] [QuarticLaws] [Package] : ArityAPI :=
  Arity.of_exchange fun _ => Arity.exchange

end OAI.NumberTheory.Langlands.BlochKato.TP.Cap
