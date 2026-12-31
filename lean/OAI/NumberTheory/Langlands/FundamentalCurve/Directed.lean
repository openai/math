module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LevelBuild
public import OAI.NumberTheory.Langlands.FundamentalCurve.LevelSplit
import OAI.NumberTheory.Langlands.Base.Coherent
import OAI.NumberTheory.Langlands.CoverSkew
import OAI.NumberTheory.Langlands.FundamentalCurve.IsCover.RepresentsCover
import OAI.NumberTheory.Langlands.WireSys.OfCategoryComplete
import OAI.NumberTheory.Langlands.OfCategoryIndependent
import OAI.NumberTheory.Langlands.CocycleProduct
import OAI.MeasureTheory.Langlands.LocallyCompactPolish

/-!
# Common refinement

Each level is detected by a scalar cocycle: receiving a transition
from another level is equivalent to having the cocycle split there.
That criterion allows bundling any two levels via the product cocycle;
split in a new level.
-/

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open MeasureTheory.Langlands

open WireSys

attribute [local instance 90] polishSpace_of_lc

public theorem levelDirected_of_apis
    [LevelCoverAPI] [LevelAttainmentAPI] [ScalarLevelAPI] [TransitionAPI] [SplitLevelAPI] :
    LevelDirectedAPI where
  directed := by
    intro B _
    have : B.D.sub.sys.Complete := B.scalar_isLevel.cover.complete
    constructor
    intro i j
    obtain ⟨_, _, hp, h₁⟩ := i.level.cover.exists_cocycle
    obtain ⟨_, _, hq, h₂⟩ := j.level.cover.exists_cocycle
    obtain ⟨w,hw,-,hh⟩ := hp.exists_product hq
    obtain ⟨G, _, _, _, _, _, m, u, hm, -, hu, hu'⟩ :=
      SplitLevelAPI.split_level B _ _ (hw.emb B.D.sub.incl) (Sub.hasLabel_incl w)
    have := hm.attained
    have hle := hm.cover.extends_scalar.1
    obtain ⟨u, rfl⟩ := hu'.exists_lift
    obtain ⟨h₃,h₄⟩ := (hh (Sub.inclusion hle)).mp ⟨u, m.D.sub.incl.label_splits.mp (by
      rw [← Emb.comp_label]
      exact hu)⟩
    exact ⟨.of m hm, (hm.exists_transition_iff i.level).mpr ((h₁ hle).mp h₃),
      (hm.exists_transition_iff j.level).mpr ((h₂ hle).mp h₄)⟩

end OAI.NumberTheory.Langlands.FundamentalCurve
