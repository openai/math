module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.World
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Kit.RealDim
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Accessor

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory

namespace BSD.P2.Realization

/-- Losses of a world's base probe site come from real dimensions. -/
public theorem dimensioned (R : Realization) [R.World] :
    ∃ D : R.P.k.RealDim, ∀ {X Y} (f : X ⟶ Y), R.P.loss f = ENNReal.ofReal (D.loss f) := by
  exact R.world_heavy.dimensioned

end BSD.P2.Realization

end OAI.NumberTheory.BirchSwinnertonDyer
