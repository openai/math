module

public import OAI.NumberTheory.Langlands.AR.UltraQuotAPI
public import OAI.NumberTheory.Langlands.Serre.AbelDefs
import OAI.NumberTheory.Langlands.AR.LooseQuo
import OAI.NumberTheory.Langlands.AR.TraceLoose
import OAI.NumberTheory.Langlands.AR.UltraClosure

/-!
# Passive ultralimits with neutral quotients

First form an ultralimit with traces, then change the target to its ladder
of neutral segments (which has the needed quotients).
-/

namespace OAI.NumberTheory.Langlands.AR

public theorem ultraQuotAPI [Serre.Available.{0}] : UltraQuotAPI where
  exists_ladder {I J Ω n} U hU k hk Z L h := by
    let d : LadderSeries n Ω J := ⟨U, k, hk, Z, L, h⟩
    have : d.U.CI := hU
    have := ultraAPI
    let o := d.ultra
    refine ⟨o.good.loose .zero, o.good.loose_good, loose_hasQuotients _ _, fun X hx => ?_⟩
    exact ⟨_, ⟨(o.trace ((d.level 0).row X hx)).whole o.good .zero⟩⟩

end OAI.NumberTheory.Langlands.AR
