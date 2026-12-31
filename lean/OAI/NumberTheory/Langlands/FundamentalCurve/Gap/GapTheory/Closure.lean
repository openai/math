module

public import OAI.NumberTheory.Langlands.FundamentalCurve.GapAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.Gap.SectorPay
import OAI.NumberTheory.Langlands.FundamentalCurve.Gap.Calibrate
import OAI.NumberTheory.Langlands.FundamentalCurve.Gap.Law

/-!
# Closure for GapTheory
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Gap

theorem GapTheory.proved : GapTheory := by
  exact {
    gap := Gap.gap
    calibration _ha h _ _ hg ht := Gap.calibration h hg ht
    semistable _ha h hm ht := w_semi h hm ht }

end OAI.NumberTheory.Langlands.FundamentalCurve.Gap
