module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.EchoChamber.Endpoint
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rose.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Session
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.Jet
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Lat.EvalFull
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rose.CalibrationImpl
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.HighOn.Activation

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rose

open EchoChamber

/-- The circle walk, available for external tensoring. -/
public theorem tether (B : Basin) :
    Tether B.R.W B.R.W (B.R.W.evalA.obj (B.pool.D Y)) := by
  have := HighOn.enabled; exact tetherImpl B

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rose
