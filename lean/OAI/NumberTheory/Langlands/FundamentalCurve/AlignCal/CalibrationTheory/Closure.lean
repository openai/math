module

public import OAI.NumberTheory.Langlands.FundamentalCurve.AlignCal.API
public import OAI.NumberTheory.Langlands.FundamentalCurve.MatchRecord.API
public import OAI.NumberTheory.Langlands.Recording.HasDotPerm.DotPermAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.AlignCal.First
import OAI.NumberTheory.Langlands.FundamentalCurve.AlignCal.Last
import OAI.NumberTheory.Langlands.FundamentalCurve.AlignCal.StageBalance
import OAI.NumberTheory.Langlands.FundamentalCurve.AlignCal.Oracle.Valid.SlotBook

/-!
# Calibration closure

Connects the two passes at their Buds interface, still conditional on
recording and wire extraction APIs.
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.AlignCal

open scoped Ac

open Recording

theorem CalibrationTheory.proved
    [HasDotPerm.{0}] [MatchRecord.Law] [ExtractionAPI] : CalibrationTheory := by
  exact {
    seeds hsep laws ho hp :=
      let hb := balance laws
      AlignCal.seeds (ho.battery.via laws.amp) hb (buds hsep ho hb) hp
  }
