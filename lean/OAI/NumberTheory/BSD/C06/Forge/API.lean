module

public import OAI.NumberTheory.BSD.C06.Forge.Input
public import OAI.NumberTheory.BSD.C06.Forge.Lim
public import OAI.NumberTheory.BSD.C12.Test.Defs

set_option autoImplicit false

@[expose] public section
namespace OAI.NumberTheory.BSD.C06.Forge

open RankCircuits.EC (Geo)

class API [AG.stage.GradeAPI] : Prop where
  synth {E : Geo} {R : RankStage → Prop} (closed : RankStage.UltraClosed R)
    {S : RankStage} (h : R S) (input : Input E S) :
    ∃ T, R T ∧ ∃ p : Probes E T.C, p.Good T.k

end OAI.NumberTheory.BSD.C06.Forge
