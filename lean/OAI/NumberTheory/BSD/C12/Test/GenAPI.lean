module
public import OAI.NumberTheory.BSD.C12.Test.API
public import OAI.NumberTheory.BSD.C12.Test.Gen
public import OAI.NumberTheory.BSD.Cat.Neutral.Linear

/-! Neutral probes induce good probes generically. -/

public noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage OAI.NumberTheory.RankCircuits.EC

namespace OAI.NumberTheory.BSD.Probes

theorem Good.gen {A : AC} [A.Tensor] [A.Ntensor] [API] {E : Geo}
    {P : Probes E A.N} {k : A.KLin Kalg} (hp : P.Good k.N) :
    P.gen.Good k.G :=
  hp.api.good_push k.nG_linear (fun _ => rfl)

end OAI.NumberTheory.BSD.Probes
