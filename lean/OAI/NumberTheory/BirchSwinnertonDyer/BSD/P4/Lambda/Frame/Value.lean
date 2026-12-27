module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Frame
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Lambda.Lambda
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Lambda.Via

/-!
# Numerical frame classes
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Lambda

open Log

variable {R : P2.Realization} {X : Raw R.A} {ι : Type} [Fintype ι]

/-- Value of the local frames, as a family modulo summable sum-zero families. -/
noncomputable def Frame.val : Frame X ι → Class := by
  exact fun f => reduce f.key

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Lambda
