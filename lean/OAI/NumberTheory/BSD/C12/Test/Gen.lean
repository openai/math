module
public import OAI.NumberTheory.BSD.C12.Test.Core
public import OAI.NumberTheory.BSD.C12.Test.Neutral

/-! Neutral probes seen in arithmetic bundles and generically. -/

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage
open OAI.NumberTheory.RankCircuits.EC

namespace OAI.NumberTheory.BSD.Probes
open EP

variable {E : Geo} {A : AC} (P : Probes E A.N)

@[implicit_reducible]
def gen : Probes E A.G := P.push A.nG

@[implicit_reducible]
def oneB (t : Test) := BLex.ofNeutral (P.one t)

theorem oneB_gen (t) : (P.oneB t).gen = P.gen.one t := rfl

end OAI.NumberTheory.BSD.Probes
