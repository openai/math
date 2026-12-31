module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Slip.RSiloSlipYear

/-!
# Dial for the station solve

In one generation we run a finite (but very long) iteration for the
stationary effective twin. At dawn this is done with a ladder through
the layers (ADS `rell`). At renewal the starting ask is already very high
and we can work with a single target.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open ZoomCalc

variable [Request] [Design] [Forecast]

abbrev Year.farPay (y : Year) : ℝ := y.f * y.menu.v 234.8

namespace Room.Station

structure Dial where
  y : Year
  start : ℝ
  goal : ℝ
  first : ℝ

/-- Top dawn target. -/
abbrev summit (y : Year) : ℝ := y.f * y.menu.v 234.9

/-- Intermediate target. -/
abbrev stop (y : Year) (j : Year.Rank) : ℝ := 10 * y.P j

namespace Dial

def dawn (y : Year) : Dial :=
  ⟨y, y.f * y.menu.v 234.3, summit y, y.x * c 72⟩

def renew [Zoom] (s : Slip) (next : Year) : Dial :=
  ⟨s.year, 40 * s.year.farPay, 10^6 * next.farPay,
    if s.age = 0 then s.x * c 75 else s.old * c 77.5⟩

variable (d : Dial)

abbrev N : ℕ := d.y.menu.v 241
abbrev gain : ℝ := d.y.f * d.y.menu.v 205
abbrev fee : ℝ := d.y.x / d.y.menu.v 243

def progress (i : ℕ) : ℝ := (i : ℝ) / d.N
def width (i : ℕ) : ℝ := d.first + i * d.fee

def ask (i : ℕ) : ℝ :=
  min (d.start + i * d.gain) (d.goal + 4 * d.gain)

/-- Ladder rung for dawn: least through-wall layer with
target-plus-margin covering the ask, or else 9 (summit).
Layer 0 at the bottom, wall layer 8. -/
def stage (i : ℕ) : Year.Rank :=
  Finset.min' (Finset.univ.filter fun j =>
    j = 9 ∨ d.ask i ≤ stop d.y j + 4 * d.gain)
    ⟨9, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩⟩

end Dial
end Room.Station

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext
