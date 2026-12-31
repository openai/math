module

public import OAI.Geometry.PlaneColoring.StationaryLaw

-- Listing the geometry first lets Lake build it while the finite searches run.
import OAI.Geometry.PlaneColoring.Cover.KnotConstruction
import OAI.Geometry.PlaneColoring.Cover.Shapes
import OAI.Geometry.PlaneColoring.Cover.Carrier
import OAI.Geometry.PlaneColoring.Pipes.Interpolation
import OAI.Geometry.PlaneColoring.SkeletonExistence
import OAI.Geometry.PlaneColoring.Skeleton.CurvatureObstruction
import OAI.Geometry.PlaneColoring.NoFiveWheelObstruction

import OAI.Geometry.PlaneColoring.Book.Correctness
import OAI.Geometry.PlaneColoring.Cover.RibbonConstruction
import OAI.Geometry.PlaneColoring.Cover.BlockerClassification
import OAI.Geometry.PlaneColoring.Pipes.CensusAndReduction
import OAI.Geometry.PlaneColoring.Cover.SixfoldExclusion
import OAI.Geometry.PlaneColoring.Band.KnotsFromBand

/-!
# The obstruction to a stationary law

`Cover.exists_event` supplies a cover with the geometric properties needed
for the palette classification. Its two final cases lead to contradictions.
In one case the skeleton violates the curvature bound. In the other,
separated holes yield a limiting frontier that violates the palette rules.
-/

namespace OAI.Geometry.PlaneColoring

private theorem Cover.knots_of_palette_separation (H : Cover) [H.Good] [H.HasParity]
    [H.ResidualPaletteSeparation] : H.Knots := by
  obtain ⟨s⟩ := Pipes.exists_score H
  have := Book.sound
  have := Pipes.score_census s
  have := Pipes.score_hasTickets s
  have := Book.base_correct
  have := Book.base_good s
  have := Book.crossingCrown H
  have := Band.exists_valid_tag s
  exact H.knots_of_valid_tags

/-- No probability measure on covers is invariant under all the shifts indexed by `Site`. -/
public theorem Cover.not_hasLaw : ¬ Cover.HasLaw := by
  intro h
  obtain ⟨H, hgood, hevent⟩ := Cover.exists_event h
  have := H.parity_of_palette_bound H.palette_card_le_five
  have := Book.residualPaletteSeparation H
  have := H.knots_of_palette_separation
  have := H.ribbon_of_knots
  have := H.shapes_of_ribbon
  have := H.recurrent_of_event hevent
  obtain ⟨P, hcarriers, hseed | hother⟩ := H.exists_post_with_carriers
  · obtain ⟨c, hc⟩ := hseed
    obtain ⟨S⟩ := hc.skeleton hcarriers
    exact S.curvature_obstruction
  · exact P.no_five_wheel_obstruction hcarriers hother

end OAI.Geometry.PlaneColoring
