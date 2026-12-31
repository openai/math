module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach.Door
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach.RollSpool
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach.Beacon.Shines

/-!
# Tracking on the creased branch

At the tangent splice and through the slow station end (Id3).
For a sufficiently slow schedule, every fixed door aperture works:
through the signal deck we reach post markers, while excluding pre
markers, on the seam of the scaled door pattern.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach.Beacon

set_option autoImplicit false

@[expose] public section
noncomputable section

open Filter

class TrackAPI [Target] [Setup] [Lyric] [ECore] [Front] : Prop where
  shines {R : Reel} (roll : R.Unspools (fun δ => δ ^ 2)) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ j in atTop, Shines (Cyl.ge (R.g j)) (Front.P.scale (R.c j)).T Front.r a
      Setup.P (ECore.src 0)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach.Beacon
