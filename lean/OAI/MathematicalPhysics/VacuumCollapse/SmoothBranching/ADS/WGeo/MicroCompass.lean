module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.MicroNeedle
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Passage
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.MachineTorusCore

/-!
# The angular field in cell units

Reflecting proof; see ADS `isynth` and `hgeo`. The delay of a radial probe reads
a scalar (timing) error, while taking its gradient in the y-variables of
`needle` also sees angular and energy motion. This file specifies this motion
at the primary. We work with the full compact packet interaction, in cell
units in the primary chart, before any approximation by the membrane system.

Detuning adds the term displayed (longitude rotation for axial Ω): change
of time-rate has zero y-gradient at zero.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Wave

variable [Request] [Design] [Block] [Loom]

/-- Radial momentum velocity at a phase. -/
def windRead (v : Boat) (θ : Phase) (n : KS2) : Fin 3 → K :=
  (fun i => -difZ (fun y => (Pack.optic (v.wave θ) (v.wave θ)
    (Pack.twLoc 0 (v.grid.u 0) (needle n y))).re) 0 (Pi.single i 1)) +
  cross3 (v.grid.u 0 • v.speed.Ω) n.val

/-- The angular field (momentum velocity), phase-averaged. -/
def breeze (v : Boat) (n : KS2) : Fin 3 → K :=
  ∫ᶻ θ, windRead v θ n ∂Phase.haar

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo
