module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Samples.Back
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleSpec.Core
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Symbol.Symbol
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleSpec.Back.BackProof

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleSpec

open BSDSpec.Samples

theorem backed_iff {V : P4.Coeff} (s : P4.Symbol V) :
    Backed atlas (markEquiv V s) ↔ s.Backed := by
  exact Back.iff_backed s

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleSpec
