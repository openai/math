module

public import OAI.NumberTheory.BSD.C07.Melt.Rank.Make
public import OAI.NumberTheory.BSD.C07.Trial.TrialInput
public import OAI.NumberTheory.BSD.C12.Test.Defs
public import OAI.NumberTheory.BSD.Cat.Neutral.Linear

public section
set_option autoImplicit false

open OAI.NumberTheory.RankCircuits.EC (Geo)

namespace OAI.NumberTheory.BSD.C07.Trial

class Reactor [RFClosed] : Prop where
  good_fuel {S : ArithSys} {E : Geo} {P : Probes E S.A.N}
    (hp : P.Good S.k.N) (i : Index) :
    (fuel S E P i).Neutral ∧ 0 < (fuel S E P i).rank
  thaw {S : ArithSys} {E : Geo} {P : Probes E S.A.N}
    (hp : P.Good S.k.N)
    {ι : Type} [Finite ι] {F : Fridge S E ι (fuel S E P)} {K}
    (h : F.Valid K) :
    Nonempty (TrialInput F.root (recipe S E P none))

end OAI.NumberTheory.BSD.C07.Trial
