module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.EchoChamber.Endpoint
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.ArchDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.BlochSemi
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CoeffGeo
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Session
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.Jet
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Lat.EvalFull
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Garland

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Graph

open EchoChamber Common

/-- In the one-column Bloch case the arithmetic unit is tethered to Lie. -/
public theorem av_tether (B : Basin) (A : AV ℚ) [A.BlochSetup] [Unique A.MarkIdx] :
    Tether B.R.W B.R.W (B.R.W.evalA.obj (B.pool.J A.G.primary)) := by
  exact av_tether_impl B A

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Graph
