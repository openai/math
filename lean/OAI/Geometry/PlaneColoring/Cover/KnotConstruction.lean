module

public import OAI.Geometry.PlaneColoring.Cover.WideLever
public import OAI.Geometry.PlaneColoring.Cover.CrystalLever
public import OAI.Geometry.PlaneColoring.Cover.CrossedKnots

/-! # Knots rules from tag validity -/

public section

namespace OAI.Geometry.PlaneColoring.Cover

theorem knots_of_valid_tags (H : Cover) [H.Good] [H.HasParity] [H.ResidualPaletteSeparation]
    [Tag.ExistsValid H] : H.Knots := by
  obtain ⟨s,w,v⟩ := Tag.ExistsValid.witness (H := H)
  have u := v.canonical
  have sig := u.signature
  have ties := u.ties
  have arcs := u.arcs
  have chains := mkChainRules (H := H)
  exact ⟨sig,ties,arcs,chains,u.crossing,mkCrystalRules s,u.wideRules⟩

end OAI.Geometry.PlaneColoring.Cover
