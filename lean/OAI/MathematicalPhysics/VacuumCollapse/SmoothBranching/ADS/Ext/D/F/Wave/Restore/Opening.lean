module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Wave.RestoreRecover
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Wave.Cashbox

/-!
# Opening for the high clearance (ADS demit)

Inputs handed off from wave solving: the high workshop on actual notes,
giving a correction and the concentrated seal we must still absorb,
and an initialization at a sufficient price.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Wave.Restore

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc T.Glide Spool Pict
open scoped Matrix ComplexConjugate FastAdd

variable [Request] [Design] [Forecast] [Zoom]

abbrev opening (b : House) : ℝ := 41.8 * b.u

/-- Through the opening price, represent the debt in test by a cheap
global note. -/
structure Start (b : House) (u : Fan.Ash b.active) (f : Gateway) : Prop where
  run : ∃ g s, Fund b u f (rise b) g 0 ∧ Note b f (pen b) s ∧ Price (opening b) s ∧
    Price 0 (b.debt (entry b u) g 0) ∧ Mute f (b.debt (entry b u) g 0 - s)

/-- Concentrated near the sealing depth and the apertures, on nonempty
slots only. -/
structure Locked (f : Gateway) (s : TLine) : Prop where
  support (k v) : v ∈ f.c.b.pocketBand → s k (f.c.b.pocketChart v) ≠ 0 →
    Price (0.28 * f.c.ω) (v 2 - f.center) ∧ f.c.d.Ap f.c.b 510 (v 3)
  tight (i j) {v} : v ∈ f.c.box → ∀ t θ a,
    f.road.proj (Sweep.slice (component s i j) t) 0 (f.road.point θ a v) = 0

/-- Price required of the wave solution and incurred seal. -/
abbrev soft (b : House) (p : ℝ) : ℝ := p - b.z.x * ADS.c 80

/-- The solve stage of high clearance. This stage may **leave behind**
a concentrated seal. -/
structure Workshop (b : House) (f : Gateway) : Prop where
  wardrobe : Wardrobe b f
  solve {p n s} : houseSize b ≤ n → n ≤ ceiling b → Note b f n s → Price p s →
    ∃ y sealOut, Chord b f n y ∧ Chord b f n sealOut ∧
      Price (soft b p) y ∧ Price (soft b p) sealOut ∧ Locked f sealOut ∧
      Mute f (Pict.lin b.blank y + s - sealOut)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Wave.Restore
