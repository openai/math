module

public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Realization.Return
public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking.Scalars
public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.SpectralCounts
public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Construction.Produce
public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.PersistentFrames
import OAI.MathematicalPhysics.NavierStokes.Singularities.Assembly.Realized.Locking
import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.StableClasses

/-! # Stable returning profiles (Theorem 1.5)

`stable_returning_profiles` proves Theorem 1.5 of Paper V.
-/

public section

namespace OAI.MathematicalPhysics.NavierStokes.ReturningProfiles

theorem Construction.production : Construction.Production := Construction.produce

instance Realization.instSagaTheory : SagaTheory := Construction.sagaTheory

theorem stable_returning_profiles : StableReturningProfiles := prove_rank

end OAI.MathematicalPhysics.NavierStokes.ReturningProfiles

end
