module

public import OAI.NumberTheory.BSD.C05.GeoMark.Defs
public import OAI.NumberTheory.BSD.C05.Action.Spec

public section
set_option autoImplicit false
open OAI.NumberTheory.RankCircuits.EC (Geo)

namespace OAI.NumberTheory.BSD.C05

/-- Each geometric marker algebra supplies the richness and
auxiliary marked wall in an extension, for the action theorem. -/
class GeoRipe : Prop where
  rich (E : Geo) (c : Color) : (geoMarkAlg E c).Rich
  ripe (E : Geo) (c : Color) : Ripe (geoMarkAlg E c)

end OAI.NumberTheory.BSD.C05
