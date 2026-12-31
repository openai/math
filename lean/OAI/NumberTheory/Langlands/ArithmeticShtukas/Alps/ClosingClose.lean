module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.ClosingSummons.Closing
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena.Closing.Total
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.AgenClose
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.SponsorClose
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.PrizeClose
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Weather
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.GlossClose
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper.Close
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.GridClosure
import OAI.NumberTheory.Langlands.DG.DeepClose

/-!
Closure for ClosingSummons.
-/

public section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps

open LatticeModifications

attribute [local instance] agenSummons sponsorSummons prizeSummons glossSummons
attribute [local instance] PIT.Upper.close DG.roofLaw PIT.gridLaw

theorem closingSummons : ClosingSummons := by
  constructor
  · intro _ _ _ _ _ _ _ F _ _ S B p l y I U m t _ g s f Flt c μ x d r H sep σ h le tale
    have prize := PrizeSummons.prize sep σ h le
    have pm := pmDischarge sep σ tale
    exact Arena.Closing.total _ (AgenSummons.agen tale.story)
      (SponsorSummons.sponsor sep σ tale.story).tent prize.rise prize.renew prize.produce
      pm.1 pm.2 (fun p B e r ext => GlossSummons.gloss sep σ tale.story p B e r ext)
  · intro _ _ _ _ _ _ _ F _ _ S B p l y I U m t _ g s f Flt c μ z R K Q Z τ L M sep σ pays k r h
    have tale : Tale μ c (pays.paid k h) := .paid M pays k h
    have prize := (PrizeSummons.powered sep σ pays k h).prize
    have pm := pmDischarge sep σ tale
    exact Arena.Closing.total _ (AgenSummons.agen tale.story)
      (SponsorSummons.sponsor sep σ tale.story).tent prize.rise prize.renew prize.produce
      pm.1 pm.2 (fun p B e r ext => GlossSummons.gloss sep σ tale.story p B e r ext)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps
