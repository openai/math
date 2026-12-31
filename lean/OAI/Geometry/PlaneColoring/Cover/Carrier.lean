module

public import OAI.Geometry.PlaneColoring.Carrier
public import OAI.Geometry.PlaneColoring.Cover.Surgery
import OAI.Geometry.PlaneColoring.Cover.CarrierBuild.Existence

/-!
# Construction of the carrier
-/

public section
namespace OAI.Geometry.PlaneColoring.Cover

theorem Surgery.hasCarriers {H : Cover} [H.Good] [H.HasParity] [H.Knots]
    [H.Shapes] {P : Post} (G : H.Surgery P) : P.HasCarriers := by
  exact CarrierBuild.hasCarriers G

theorem exists_post_with_carriers (H : Cover) [H.Good] [H.HasParity] [H.ResidualPaletteSeparation] [H.Knots]
    [H.Shapes] [H.Recurrent] :
    ∃ P : Post, P.HasCarriers ∧
      ((∃ c, P.Seed c) ∨ P.Tame ∨ P.WheelCase ∨ P.DoubleCase) := by
  obtain ⟨P,⟨G⟩⟩ := H.exists_surgery
  refine ⟨P, G.hasCarriers, ?_⟩
  by_cases hex : ∃ W : Wheel H, W.period = 5
  · obtain ⟨W,hW⟩ := hex
    exact Or.inl ⟨_, G.seed W hW⟩
  · exact Or.inr (G.cases_no_five (not_exists.mp hex))

end OAI.Geometry.PlaneColoring.Cover
