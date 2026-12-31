module

public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Realization.Basins
public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Schedule.Statement
public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Schedule.Theorem

/-! # Simultaneous tracking (§16, Theorems 1.6 and 1.7)

`Schedule.profiles_on_one_ray` proves Theorem 1.6 of Paper V.
`Schedule.simultaneous_tracking` proves Theorem 1.7.
-/

public section

namespace OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Schedule

theorem uniform_preparation :
    UniformPreparation := prove_uniform

theorem interpolation : Interpolation := prove_interpolation

theorem simultaneous_tracking :
    SimultaneousTracking := prove_simultaneous

theorem range_of_settings : RangeOfSettings := prove_range

theorem profiles_on_one_ray : ProfilesOnOneRay := prove_ray

theorem finite_prescription :
    FinitePrescription := prove_finite

end OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Schedule

end
