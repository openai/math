module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.SurfaceAPI
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Topology
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SelSub

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Palette.Planes

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.J

open Common BSDSpec.P8.VII

/-- Two-descent for the explicit surface. -/
public theorem card_sel : Nat.card (J.SelLev 2) = 2 := by
  exact Palette.conclusion.1

open scoped Analytic

/-- Normalized local coordinate for the seed. -/
public theorem dyadic :
    ∃ f : J.pts ℚ_[2] →+ ℤ_[2], Continuous f ∧
      f (α.app (algebraMap ℚ ℚ_[2]) (Cpt.seed _)) = 1 := by
  exact Palette.conclusion.2

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.J
