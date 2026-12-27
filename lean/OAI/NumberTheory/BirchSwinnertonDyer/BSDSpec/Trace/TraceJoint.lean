module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Moon.Goal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Postcard.StatementsSonarPostcardTheorem
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Late.Late
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Matrix
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Numeric.Numeric
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.SharpAV


set_option autoImplicit false

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace

structure Bundle (F : Framing) : Prop where
  matrix : MatrixGoal F
  seq : Sums.SeqGoal
  rho : RhoGoal
  transfer : TransferGoal F
  log : Log.Goal
  sharpAV : SharpAV
  late : Late.Goal F
  moon : Moon.Goal F
  numeric : Numeric.Goal F
  postcard : Sonar.Postcard.Goal F

def Joint : Prop := ∃ F, Bundle F

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace
