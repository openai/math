module

public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Kick.Recovery
public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Realization.Topology
public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.StableReturningProfiles

/-!
# Returning profiles for Navier–Stokes

All names below are in `OAI.MathematicalPhysics.NavierStokes.ReturningProfiles`.

* Theorem 1.5 is `stable_returning_profiles`.
* Theorems 1.6 and 1.7 are `Schedule.profiles_on_one_ray` and
  `Schedule.simultaneous_tracking`.
* Theorem 1.8 is the instance `Realization.instBasinTopology` of `BasinTopology`.

For Corollary 7.9 on stability under late kicks, see `Kick.stability`.
-/
