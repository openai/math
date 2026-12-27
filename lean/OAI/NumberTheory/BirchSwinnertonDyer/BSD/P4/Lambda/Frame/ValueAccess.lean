module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Lambda.Via
import all OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Lambda.Frame.Value
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Lambda.Frame.Value

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Lambda

open Log

lemma Frame.val_eq_reduce {R : P2.Realization} {X : Raw R.A} {ι : Type} [Fintype ι]
    (f : Frame X ι) : f.val = reduce f.key := by
  rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Lambda
