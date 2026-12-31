module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Gm.GmClass
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Site.Location

/-! # Pic comparison API -/

public section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

/-- Comparing Pic and H¹. For spaces with local framings. -/
class PicDescent : Prop where
  bijective {S : Site} [S.Spatial] {X : Spc} (h : Gm.Framed S X) :
    Function.Bijective (Gm.c (X := X) S)

end OAI.AlgebraicGeometry.Langlands.EtaleTheory
