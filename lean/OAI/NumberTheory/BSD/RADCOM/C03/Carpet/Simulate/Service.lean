module
public import OAI.NumberTheory.BSD.RADCOM.C03.Carpet.Simulate.Simulation
public import OAI.NumberTheory.BSD.RADCOM.C03.Carpet.Simulate.Universal

/-!
# Simulation service
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Carpet

theorem simulationTheory [Builder.Whiskering.Available] : SimulationTheory where
  simulation _ := simulate
  universal := universal

end OAI.NumberTheory.BSD.RADCOM.Carpet
