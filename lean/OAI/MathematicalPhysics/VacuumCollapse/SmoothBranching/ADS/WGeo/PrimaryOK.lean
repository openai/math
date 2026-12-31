module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Preset
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Air
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Slope
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseShadow

/-!
# Primary solve: the tuned solution

Part of reflecting proof; ADS §H, solving at a regular pose and tuning.
See also `PrimeLaws` (`WGeo.Lace`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Wave Wave.Mem

variable [Request] [Design] [Book] [Block] [Loom] [Through]

/-- The external potential used to compensate radial delay exactly. -/
def compensator (x : Sheaf) : KS2 → K :=
  Through.val 0 (budρ 0 x) - air x

open WGeo.Prime (stem pose)

/-- Primary solution is the preset pose solution at the compensating
sky. All temporary knobs are zero and we have tuned the slope of
meridional motion. Also record limiting values. -/
class PrimeOK [Prime] [Preset] : Prop where
  raw : RawSky (compensator stem.X)
  cell : Preset.cell pose (compensator stem.X) = stem
  knobs : Preset.knobs pose (compensator stem.X) = 0
  tuned : slopeAt stem.X = K.sqrt plume
  b (i) : Shadows (pose.b i) (book.lock i / (2 * book.m i))
  pot : Shadows (stem.pot (KS2.longitude 0 0))
    (-book.factor * (book.level + book.total * (Real.log 2 - 1)))
  ext : Shadows (stem.W (KS2.longitude 0 0) - stem.b)
    (book.factor * book.total / 2 -
      book.factor * (book.level + book.total * (Real.log 2 - 1)))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo
