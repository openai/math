module

public import OAI.NumberTheory.BSD.C06.Frame.Output
public import OAI.NumberTheory.BSD.C06.Orient.SplitInto
public import OAI.NumberTheory.BSD.C06.Forge.Input

@[expose] public section

namespace OAI.NumberTheory.BSD.C06.Orient

open RankCircuits.EC (Geo)

class API [AG.stage.GradeAPI] : Prop where
  orient {E : Geo} {R : RankStage} {P : RankStage → Prop}
    (out : Frame.Output E R) (split : R.SplitInto P) :
      ∃ T, P T ∧ Forge.Input E T

end OAI.NumberTheory.BSD.C06.Orient
