module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdRibbonTubeCasing
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeUncutTapes
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeUncutTuned
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdFillBase
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthExteriorDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthViewDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.SecondFoundryPeriod
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate

/-!
# Annular collar specifications for the slow field (EXLow.5)

Definitions for `Stitch`. Under generic epoch hypotheses, given `Cuffs`, the `stitch`
theorem supplies `Stitched` with strong agreement in `cuff`, eventually changing
nothing outside `work 40`.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill

set_option autoImplicit false
open scoped Accelerate

open ER Cyl Filter Topology

@[expose] public section
variable [Epoch]

/-- Order retained for the collar comparison. -/
def cuffOrder := Epoch.num 26_600_000

/-- The incoming approximation. -/
structure Cuffs (f : ℋ TenF) : Prop where
  periodic : Ev (Periodic f Δ)
  band : (View.all H _).Band 0 (0.1 * hostX) 0 f
  low : (View.of H (tube 1)).Low cuffOrder (-0.1) (f - station.g .inner)

/-- Collar where we want accurate agreement. -/
def cuff [Cur] : Set (X 4) :=
  {x ∈ tube 1 | startX .inner x ∈ Set.Icc 0.17 32}

/-- Approximation with stronger properties in the collar. -/
structure Stitched (f : ℋ TenF) : Prop extends Cuffs f where
  wave : (View.of H cuff).Low cuffOrder (-1000000 * lowX) (f + uWavesOn tuned - gStar)
  fit {A : ℋ Rail} {x : ℋ (X 4)} {t : ℋ ℝ} :
    Ev (x ∈ cuff) →
    FitsCase A t x ((uLoomOn tuned).back x) →
    Ev (f =ᶠ[𝓝 x] (uLoomOn tuned).G)

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill
