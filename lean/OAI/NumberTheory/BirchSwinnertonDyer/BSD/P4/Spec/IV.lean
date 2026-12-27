module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Offsets
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Machine
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Pantry
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.IV.IVImpl


namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec

open BSDSpec.Ports

public theorem paperIV (B : Basin) : PaperIV (machine B) pantry (offsets B) := by
  exact IV.impl B

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec
