module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Motor
public import OAI.NumberTheory.BirchSwinnertonDyer.Presentation
public import OAI.NumberTheory.BirchSwinnertonDyer.All
public import OAI.NumberTheory.BirchSwinnertonDyer.FullyFaithful

/-!
# Targets

These are abbreviations; for `HasFiniteBiproducts` use
`attribute [local instance] CategoryTheory.Abelian.hasFiniteBiproducts`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Formal

open _root_.CategoryTheory CategoryTheory Limits SharedCat Raw

variable (C : P4.Context)

abbrev IP := Ind (Pro (Curr C))

/-- Category for formal face results. -/
abbrev PIP := Pro (IP C)

abbrev incl : Curr C ⥤ IP C := Pro.const ⋙ Ind.yoneda
abbrev castOut : Book C ⥤ PIP C := Pro.map (incl C)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Formal
