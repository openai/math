module

public import OAI.Geometry.PlaneColoring.Cover.KnotRules
public import OAI.Geometry.PlaneColoring.Cover.PersistenceAndRecurrence
public import OAI.Geometry.PlaneColoring.StationaryLaw
public import OAI.Geometry.PlaneColoring.Cover.Ribbon
public import OAI.Geometry.PlaneColoring.Cover.WheelsAndPods
import OAI.Geometry.PlaneColoring.Cover.ShapeGeometry.Construction
import OAI.Geometry.PlaneColoring.Cover.ShapeGeometry.Recurrence

/-! Wheels and pods, and recurrence for the shapes. -/

public section

namespace OAI.Geometry.PlaneColoring.Cover

variable (H : Cover)

theorem shapes_of_ribbon [H.Good] [H.HasParity] [H.Knots] [H.Ribbon] : H.Shapes :=
  ShapeGeometry.models H

/-- The recurrence package with the geometric hypotheses suspended. -/
def Event : Prop :=
  H.Good → H.HasParity → H.Knots → H.Ribbon → H.Shapes → H.Recurrent

theorem recurrent_of_event [h : H.Good] [hp : H.HasParity] [hk : H.Knots]
    [hr : H.Ribbon] [hs : H.Shapes] :
    H.Event → H.Recurrent :=
  fun e => e h hp hk hr hs

theorem exists_event (law : Cover.HasLaw) : ∃ H : Cover, H.Good ∧ H.Event := by
  obtain ⟨H,g,e⟩ := ShapeGeometry.Marker.recurrent law
  exact ⟨H,g,fun _ _ k _ => e k⟩

end OAI.Geometry.PlaneColoring.Cover
