module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Cape.Scepter
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Coat.OfWind
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.FareActual

/-!
# Sleeve: in/out of the clipped station

Access to a program calculation appropriate both for comparing to the
clipped equations (surrogate, meaning at most one program marker), and
for handing off. We provide the comparison on common marks.

As in Scepter, some packets are omitted. Here, the change in
our effective Hamiltonian when we omit them will be expensive
*even by the two-tier standard*. Thus the graph price of a
given target will continue to meet that standard, stricter outside
the aperture. Likewise the year's station earnings on the
effective vacuum equation.

This is an exchange through the door 40a.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Silo Stage Clip

namespace Cape

variable [Zoom]

/-- Spectator after projection. -/
abbrev ν (c : Cadence) (v : K) : K := c.project (Sky.rest v) 2

theorem project_rest (c : Cadence) (v : K) :
    c.project (Sky.rest v) = Sky.rest (ν c v) := by
  cases c
  · rfl
  · rfl
  · exact (still_rest v).trans Sky.rest_zero.symm

@[simp] theorem ν_zero (c : Cadence) : ν c 0 = 0 := by cases c <;> rfl

theorem ν_simple (c : Cadence) : ν c = id ∨ ∃ v, ν c = fun _ => v := by
  cases c
  · exact .inl rfl
  · exact .inl rfl
  · exact .inr ⟨0,rfl⟩

end Cape

variable [Request] [Design] [Forecast] [Block]
variable [Relay.Press] [T.Disk.Engine] [Aperture] [Vista] [Bell] [AlmanacTables]
variable [Geo.Widget] [Relay.Head] [RSky.Lamp] [Pen.Press] [Pen.Chief]
variable [Script] [Cast] [NomNext] [E.Size] [G.Maker]

namespace Cape

variable [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand]

abbrev jacket (c : Cadence) (w : Wind purse.active) (v : K) :=
  Coat.ofWind w (ν c v)

section

variable (c : Cadence) (w : Wind purse.active) (g : K → Cloth K)

/-- Bed g written as a field of the station wind w. -/
structure Cut : Prop where
  stage : (c = .entered ∧ w.f = 0) ∨ c = .merged
  ready : purse.Ready 16 c w
  link (v x) : w.g (ν c v) x = (g v x).map (↑)
  healthy (v x) : Healthy (g v x)
  width : UniformZ (purse.width 75) (Function.uncurry g)
  price (v x) : Price (purse.z.x * purse.z.page.v 225) (g v x - NomNext.g (ν c v) x)

abbrev account : Bundle :=
  annual ahead ahead.hall.lam false (ν c) (jacket c w) g

/-- The effective fields at spectator v. -/
abbrev note : K → Prize K KC := (account c w g).prize

/-- What a cut offers. -/
structure Deal : Prop where
  eligible : (account c w g).Ready false
  vac {x l} (hx : x ∈ purse.door (40 * purse.z.dial.a)) (hi : l ≤ 1) (v : K) :
    Price (purse.tier l x) ((note c w g v).E x - (w.take (c.project (Sky.rest v))).F1 x)
  tie {x l} (hx : x ∈ purse.door (40 * purse.z.dial.a)) (hi : l ≤ 1) :
    Prize.Tie (purse.tier l x) x (note c w g 0) (purse.prize .surrogate w)

end
end Cape

open Cape

class Sleeve : Prop where
  accepts [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] {c w g} :
    Cut c w g → Deal c w g

alias Cape.Cut.deal := Sleeve.accepts

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D
