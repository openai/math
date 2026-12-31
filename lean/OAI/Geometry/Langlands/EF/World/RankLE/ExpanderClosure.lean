module

public import OAI.Geometry.Langlands.EF.Expanders
import OAI.Geometry.Langlands.EF.Expander.Rigid
import OAI.Logic.Langlands.GeoClosure

public section
namespace OAI.Geometry.Langlands.EF

theorem World.RankLE.expanders {W : World} {k : ℕ} (h : W.RankLE k) :
    Expanders W := by
  let := frameAPI
  exact Expander.rank_expand h

end OAI.Geometry.Langlands.EF
