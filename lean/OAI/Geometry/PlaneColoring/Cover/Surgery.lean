module
public import OAI.Geometry.PlaneColoring.Cover.SurgeryGeometry
public import OAI.Geometry.PlaneColoring.Cover.PersistenceAndRecurrence
public import OAI.Geometry.PlaneColoring.Cover.KnotRules
import OAI.Geometry.PlaneColoring.Cover.PostSurgeryConstruction

/-!
# Surgery

Surgery erases parts of a color region and fills them according to choices at the
pods. The resulting system gives the palettes and comparisons used to construct a
carrier.

`Cover.Token.ConflictRule` controls when components of colors may meet.
`Cover.KeptCorners` describes the corners that remain after filling. The pockets at
wheels and pods allow comparisons to be chosen locally, including near a double
root.

`Cover.JointAlignment` aligns the comparisons at joints.
`Cover.Token.SynchronizedApproximation` extends them away from exceptional joints.
`Cover.PostSurgeryConstruction` assembles the resulting system.
-/

public section

namespace OAI.Geometry.PlaneColoring.Cover

theorem exists_surgery (H : Cover) [H.Good] [H.HasParity] [H.ResidualPaletteSeparation] [H.Knots]
    [H.Shapes] [H.Recurrent] : ∃ P : Post, Nonempty (H.Surgery P) :=
  ⟨H.post,H.surgery_post⟩

end OAI.Geometry.PlaneColoring.Cover
