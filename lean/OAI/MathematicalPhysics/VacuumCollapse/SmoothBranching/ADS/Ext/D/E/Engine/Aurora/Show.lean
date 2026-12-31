module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Array
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Aurora.Motion

/-!
# The calendar canvas

Scan tests on demodulated fields under various weather conditions
and shears. Only the day weather test gets used in the canvas itself,
and not e.g. probes for even broader widths during preparation.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Aurora.Show

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc

variable [Request] [Design] [Forecast] [Zoom]
    {b : Place.Book} {j : Jar b} (s : Show j)

def motion (d : K → SeatPoint) : Scan b.page where
  wash := .day
  path := d
  turn := fun _ => id
  dye := fun t => s.dye (d t)

def probe (q : Shear b.page) (d : SeatPoint) : Scan b.page where
  wash := .rate (j.toll q.hue q.tag)
  path := fun _ => d
  turn := fun t => q.slide t
  dye := fun t l => KC.wave (t * q.cost j.g l) * s.dye d (q.slide t l)

def motions (scopes : Set G.Wx.Scope) : Set (Scan b.page) :=
  s.motion '' {d | ∃ sc ∈ scopes, s.ZoomPose sc d}

def probes : Set (Scan b.page) :=
  {t | s.cellar = none ∧ ∃ q, ∃ (d : SeatPoint), s.Open d.2.2 ∧ s.probe q d = t}

def canvas : Canvas b.page where
  w := j.wide
  allow := s.Admits
  scans := s.motions {s.day} ∪ s.probes
  dry := {X | ¬b.Lit X}

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Aurora.Show
