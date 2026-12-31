module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band.Guard
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band.Deliver
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Screen
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.UniformZ.BRawRegular

/-!
# Day to day

ADS dann, F.D9–10. Working through a cut or through the late rental
shifts requires scheduling, including occasional moves to a wider day.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Engine Place

variable [Request] [Design] [Forecast] [E.Size] [Socket] [Zoom]
variable {b : Book} (o : Office b) (e : Age)

structure Forecasting : Prop where
  running : Running b e
  valid : (e.showing o.toJar).Valid
  scalar {f : Air → K4 → KC} : (o.hearth e).space (fun z => f z.1 z.2.2) ↔
    UniformZ o.oracle.w (Function.uncurry f) ∧ G.Wx.Test b.ann (climate b e) f
  blankDay : b.blank ≤ b.dayX e.t
  full : (o.hearth e).space.Full o.oracle.w
  widens {e'} : e.Widens e' → Running b e' → (e.stage = .late ∨ e'.stage = .cut) →
    (o.hearth e).space ≤ (o.hearth e').space
  cid : 2.08 * b.d ≤ o.oracle.w

variable {o e}

theorem Forecasting.met (h : Forecasting o e) {d} :
    (o.hearth e).Met d ↔
      UniformZ o.oracle.w (Function.uncurry d) ∧ G.Wx.Test b.ann (climate b e) d := by
  constructor
  · intro m
    have s (i j) := (h.scalar (f := fun a x => d a x i j)).mp (m i j)
    exact ⟨UniformZ.matrix fun i j => (s i j).1,
      fun _ h₁ _ _ h₂ i j => (s i j).2 h₁ h₂⟩
  · exact fun v i j => (h.scalar (f := fun a x => d a x i j)).mpr
      ⟨v.1.entry i j, fun _ st _ _ p => (v.2 st p).entry i j⟩

variable (o e)

/-- Enter with a gate taking care of earlier trips; allow
the local rail check to be applied only on a loitering zone. -/
def Security : Prop :=
  ∀ g : Gate b.page,
  let s := e.showing o.toJar
  g.Tile s .bare → g.Tile s .second → g.focus = lobby b →
  g.Rail s .wall (loiter b) →
  ∀ {Y}, Legal o e Y → Watched b g Y → Watched b g (restore o Y)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band
