module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Aurora.Contract
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Head.Roll

/-!
# Slot demodulation

Combine E slot wages with G at the same sky slide as used in the
slots. Weather examination of demodulated fields will use poses
as here, under various scopes.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Aurora

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Place G.Head
open scoped Classical ComplexConjugate

/-- Cartesian sky slide. -/
def flight [Zoom] (v : KV 3) (X : KV 4) :=
  AxK.shiftT (v 0) (AxK.rot (v 1) X)

variable [Request] [Design] [Forecast] [Zoom] {b : Book}

/-- G demodulation, including hard streams even in the case where a
knot vanishes but ticks remain. -/
def Jar.dyeG (j : Jar b) (d : SeatPoint) (g : Score b.page K) : KC :=
  let x := flight d.1 d.2.2
  conj ((∏ h ∈ Finset.univ.filter (fun h => g.hard h ≠ 0), j.g.loop g h x) *
    j.g.tone g false x)

namespace Show
variable {j : Jar b} (s : Show j)

def dye (d : SeatPoint) (l : Ticket b.page) :=
  s.dyeE d l.1 * j.dyeG d l.2

def day : G.Wx.Scope :=
  G.Wx.dayScope b.yr s.time s.x

/-- Pose throughout a weather scope, with day-resolution pulse
variation. Pose path's raw angle is only constrained modulo one. -/
def ZoomPose (sc : G.Wx.Scope) (d : K → SeatPoint) : Prop :=
  ∃ (v : K → KV 3) (ξ : K → K) (p : K → KV 4),
    G.Wx.Probe b.ann sc v p ∧ Arc ξ ∧
    Set.MapsTo ξ delta (disc s.x (ξ 0)) ∧
    ∀ t ∈ delta, (d t).1 = v t ∧ (d t).2.2 = b.ann.pocketChart (p t) ∧
      IntK ((d t).2.1 - (ξ t - j.yaw (d t).1 (d t).2.2))

theorem zoomPose_day {v ξ p} (h : s.Pose v ξ p) :
    s.ZoomPose s.day (fun t => j.field (v t) (ξ t) (p t)) :=
  ⟨_, _, _, h.probe, h.arc, fun _ ht => h.pulse ht,
   fun _ _ => ⟨rfl, rfl, by simp [Jar.field, Jar.ring, IntK.zero]⟩⟩

end Show

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Aurora
