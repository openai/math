module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.TraceJoint
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.TracePlusFrame
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Band
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sums.Goal
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.TransferAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Log.API
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.SharpComparator
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Late.Goal
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Moon.WeilTheorem
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Numeric.Goal
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Postcard.P8SonarPostcardTheorem

/-! # Joint endpoint -/

set_option autoImplicit false

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace

theorem bundle : Bundle canonical :=
  ⟨matrixGoal, Sums.seqGoal, rhoGoal, transferGoal, Log.goal, BSD.P7.sharp_spec, Late.goal,
   Moon.theoremGoal, Numeric.goal, Sonar.Postcard.goal⟩

theorem joint : Joint := ⟨_, bundle⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace
