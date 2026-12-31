module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.SecondFoundryInstalled
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthExteriorDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthExteriorPeriod
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthViewDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinLinear

/-!
# Station settings (EXLow)

Settings `stationX` for the local wave equation at station on each side,
collecting also the definitions for posing a slowly varying source problem.
`Balance` has the solver and estimates.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

open ER Cyl

/-- Local settings at station. -/
@[expose] def stationX [Epoch] [Cur] (s : Side) : Frozen :=
  ⟨(station.par s).base.a, 0, 0⟩

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
