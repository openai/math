module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Laurent.Result
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC.Theorem


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits

namespace BSDSpec.Laurent

open SAC

def Theorem : Prop :=
  ∃ (w : Weights) (A : Stock w), Solution A ∧ Result A

end BSDSpec.Laurent

end OAI.NumberTheory.BirchSwinnertonDyer
