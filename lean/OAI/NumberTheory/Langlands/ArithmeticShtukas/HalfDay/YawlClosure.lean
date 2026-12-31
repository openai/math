module

import OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay.Lantern
import OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay.Run
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest.Light
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest.Activation
import OAI.NumberTheory.Langlands.LatticeModifications.AwlLaw.HemClosure
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pallas.InletClosure
import OAI.NumberTheory.Langlands.LatticeModifications.TicketClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Stitch
import OAI.NumberTheory.Langlands.RankQuotClosure
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Config.HasDonors

/-!
# Era illumination activation

-/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay
open LatticeModifications _root_.Filter

public theorem eventually_light [Zenith] : ∀ᶠ t in season, Tempest.Illumination t.W := by
  have := ticketKit
  have := cableKit
  have := AwlLaw.proved
  filter_upwards [hearth, executed, promenade] with t heat ex prom
  have := t.g.hasDonors t.W.T.K
  refine Tempest.illuminate heat ex.gUp
    (fun d hd => (ex.standing d hd).toFunded) t.W.inlet ?_ ?_
  · intro I U S s τ ss e hd hs x r lane A z rate p
    exact prom.gpass ss τ lane rate
  · intro I U S s τ ss T tc ti μ e hd hs x r lane A z rate p
    exact prom.give ss τ lane rate

end OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay
