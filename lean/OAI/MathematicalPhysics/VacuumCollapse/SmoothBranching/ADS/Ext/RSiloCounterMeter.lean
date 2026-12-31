module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloCounterToll

/-!
# Economy meter for solutions using ordinary pens

In the all-time exterior machine (ADS `breact`), this data is used for
an individual invocation of the solver, i.e. specifying a configuration
of pens from one or two years. It helps fix the width and price budgets
along the way, as well as in comparing results across invocations.

* The mileage indicates the years, which are either equal or consecutive.
* The "now" year determines evaluation depth (`Year.depth`) and how
  much we can pay per motion (in particular, for conditioning fees when
  constructing effective kernels).
* The "ahead" year determines some width and price thresholds; **only**
  the ahead year needs to be shared for comparing at these rates. For
  example it isn't necessary to have identical depth.
* Pens themselves (e.g. their width shelves) are calibrated at the year
  they belong to.

This file just fixes numbers and data.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

variable [Request] [Design] [Forecast]

namespace Year
variable (z : Year)

/-- For evaluation through a certain degree: basic price per degree. -/
abbrev spin : ℝ := z.x * z.menu.v 210

/-- Target reserve in price estimates. -/
abbrev reserve : ℝ := z.x * z.menu.v 215

/-- Default price to demand, e.g., per program insertion. -/
abbrev dues : ℝ := z.x * z.menu.v 220

end Year

namespace Counter

structure Mileage where
  /-- Now. -/
  y : Year
  /-- Ahead. -/
  z : Year

namespace Mileage

def Long (m : Mileage) : Prop := m.y.menu.Next m.z.menu ∧ m.z.x = m.y.f

def OK (m : Mileage) : Prop := m.z = m.y ∨ m.Long

variable {m : Mileage}

theorem OK.next (h : m.OK) : m.y.menu.Next m.z.menu := by
  rcases h with h | h
  · rw [h]; exact Menu.Next.refl _
  · exact h.1

theorem OK.depth (h : m.OK) : m.y.depth ≤ m.z.depth := h.next.le _

end Mileage

structure Meter where
  m : Mileage
  t : Toll
  /-- Incoming offset width. -/
  u : ℝ
  /-- Select especially low width costs. -/
  narrow : Bool

namespace Meter

structure OK (p : Meter) : Prop where
  mileage : p.m.OK
  toll : p.t.Valid p.m.y p.u

variable (p : Meter)

/-- Global width. -/
def w : ℝ :=
  if p.narrow then p.m.z.x * c 154 else p.m.z.x * c 190

/-- Width for optics and post-evaluation. -/
def ow : ℝ :=
  if p.narrow then p.m.z.x * c 155 else p.m.z.x * c 191

/-- Contraction increment to request. No need to optimize this. -/
abbrev gain : ℝ := p.m.y.η

end Meter
end Counter

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext
