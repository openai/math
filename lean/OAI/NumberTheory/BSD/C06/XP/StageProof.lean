module

public import OAI.NumberTheory.BSD.C06.XP.Stage
public import OAI.NumberTheory.BSD.AG.Stage.Geo
public import OAI.NumberTheory.BSD.AG.Nary.Kunneth
import OAI.NumberTheory.BSD.AG.Stage.IsPi

/-!
# Stage geometry from Künneth and the stage pencil setup
-/

public section
namespace OAI.NumberTheory.BSD.LexMod
open AG

theorem mkXPStageAPI [stage.GeoAPI] [stage.SetupAPI] [FiniteKunneth] :
    XPStageAPI where
  kunneth h E K _ _ t := by
    have : ∀ s, QCS (stage E K t s) := stage.qcs E K t
    exact (h.isPi E K t).homKunneth
  good := stage.setup_good

end OAI.NumberTheory.BSD.LexMod
