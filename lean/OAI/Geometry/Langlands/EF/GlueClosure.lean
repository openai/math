module

public import OAI.Geometry.Langlands.EF.GlueAPI
import OAI.Geometry.Langlands.EF.Assembly.Closure
import OAI.Geometry.Langlands.EF.CurrencyClosure
import OAI.Geometry.Langlands.EF.World.RankLE.ExpanderClosure
import OAI.Geometry.Langlands.EF.Glue.Violation
import OAI.Geometry.Langlands.EF.Shrink.Closure
import OAI.Geometry.Langlands.EF.Tag.Closure
import OAI.Geometry.Langlands.EF.UniversalClosure

/-!
# Gluing

Integration of the EF strategy (as first committed, still depends on closure placeholders).
-/

public section

namespace OAI.Geometry.Langlands.EF

theorem glue : GlueTheorem := by
  intro W k hk hr ht
  exact Glue.violation hk universalTheorem Assembly.claim
    (Tag.remove k hk (currencyExists k hk W hr ht))
    (Shrink.shrink hr.expanders ht)

end OAI.Geometry.Langlands.EF
