module

public import OAI.NumberTheory.BSD.C03.ExtD.ReconHyp
public import OAI.NumberTheory.BSD.C03.ExtD.Trial.Defs
public import OAI.NumberTheory.BSD.Cat.Cyl.Retain

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C03.ExtD

class BestKit : Prop where
  choose (I : Input) (start : ∃ T : Trial I, T.err = 0) :
    ∃ (T : Trial I) (ret : ∀ x, T.Cut x → Prop), T.err = 0 ∧
      T.A.IsRetained ret ∧ T.A.Independent ret ∧
      T.cost.MaxKept ret ∧ T.cost.RetDense ret ∧
      T.cost.RightLower ret ∧ T.cost.CallUpper ret

end OAI.NumberTheory.BSD.C03.ExtD
