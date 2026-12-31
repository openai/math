module

public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Realization.Basins
public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.ReturnTheory
public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.PersistentFrames
import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.ProfileLimit
import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.ProfileSize

/-! # Returning profiles from locking data (§9)

We instantiate `StoryTheory` and `BoxTheory` for Paper V.
-/

public section

namespace OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Realization

instance instStoryTheory : StoryTheory := storyTheory

instance instBoxTheory : BoxTheory := boxTheory

end OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Realization

end
