module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.ZeroFree
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.B
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TateEulerDefs

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Full


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5

open Common

theorem positive {K : Type} [Field K] [NumberField K] [Places K] (A : AV K)
    (h : ZeroFree A.euler.L) :
    HasLead A.euler.L A.rank A.B := by
  exact positive_branch A h

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5
