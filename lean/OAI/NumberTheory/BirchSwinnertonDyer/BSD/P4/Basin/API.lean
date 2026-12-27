module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin.Stitch
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin.Tension


public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin

open _root_.CategoryTheory CategoryTheory
variable (B : Basin)
variable {C : Type*} [Category* C] [Abelian C] (J : Air B.R ⥤ C) [J.Additive]

/-- Starwise seams. -/
noncomputable def stitching (p : Rect.Site) : B.Stitching J p := by
  exact B.tension J p

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin
