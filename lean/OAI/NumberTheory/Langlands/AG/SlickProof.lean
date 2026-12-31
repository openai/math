module

public import OAI.NumberTheory.Langlands.AG.Slick
public import OAI.NumberTheory.Langlands.AG.ChowBuild

/-! Proving Slick by the Chow build. -/

public section

namespace OAI.NumberTheory.Langlands.AG

lemma slick (k : Type) [Field k] [ChowBM k] [Biv (Space k)] [Orientation k]
    [ChartChow k] [ChartPullFlat k] [EtaleModelAPI k] [FlatBasic k] [QPFlatAPI k] :
    Slick k where
  et_bsmooth := PerfectQP.bsmooth
  et_flat := etPull_flat

end OAI.NumberTheory.Langlands.AG
