module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.RegularModel.RegularModel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Preadditive
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Part

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Element

/-- The regular language of Parts on reduced abelian sheaves. -/
noncomputable def language (P : Probe) : RegularModel.Language P.RAb where
  pred X := X.Part
  rel := (· ≤ ·)
  top _ := ⊤
  meet := (· ⊓ ·)
  pull f S := S.preimage f
  push f S := S.image f

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Element
