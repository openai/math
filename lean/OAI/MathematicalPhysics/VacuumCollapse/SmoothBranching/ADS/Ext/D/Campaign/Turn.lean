module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Wx.RatesNative
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.FareWind
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Hall.RSiloHall
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloWire

/-!
# Rotating families at the warm probes

ADS `dann`, the annular chamber. Response to changing sky: axial
invariance and warm widths before commissioning an era.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Campaign

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open T.Glide G Rotate Ultra ZoomCalc
open scoped Matrix

section
variable [Zoom]

/-- Rotate as in `Wind.metric`. -/
def turnMF (g : K → MF) (a : Sky) : MF := a.turn.pull (g (a 2))

def turnBed (g : K → Cloth K) : Sky → MF := turnMF (fun v x i j => g v x i j)

@[simp] theorem turnMF_rest (g : K → MF) (v : K) :
    turnMF g (.rest v) = g v := by simp [turnMF]

set_option backward.isDefEq.respectTransparency.types false in
@[simp] theorem turnBed_rest (g : K → Cloth K) (v : K) :
    turnBed g (.rest v) = fun x i j => (g v x i j : KC) := by simp [turnBed]

variable [Request] [Design] [Forecast]

/-- Literally attains the warm widths over a shelf. -/
structure WarmBox (b : Ann K) (y : Slip) (S : Set K) (g : K → Cloth K) : Prop where
  wx (v p) : p 2 ∈ Wx.field y ∩ S →
    Hol (fun q : K × K4 => g q.1 (b.pocketChart q.2))
      (disc (y.x * c 170) v ×ˢ box (Wx.warmWidths y (p 2)) p)
  axial (v x) : b.level x ∈ Wx.field y ∩ S → ∀ z,
    g v (AxK.rot z x) = AxK.rotM z * g v x * (AxK.rotM z)ᵀ

/-- Cutoff for sector comparisons. -/
structure Visage (b : Ann K) (y : Slip) (j : K) (β : K4 → K) : Prop where
  uniform : UniformZ y.x β
  range (x) : β x ∈ Set.Icc 0 1
  period (x t z) : β ((Iso.az t z).pos x) = β x
  on {x} : Fuzzy |b.level x| (3 * y.nextDial.Hdiam) → y.nextDial.Admit b (j + 1) x → β x = 1
  support {x} : β x ≠ 0 → y.nextDial.Admit b j x

end

class TurnTheory : Prop where
  uniform_turnMF [Zoom] {g : K → MF} {m} {w} (hw : 0 ≤ w)
      (h : UniformZ w (Function.uncurry g)) (far : ∀ v x, 6 ≤ Hall.radius x → g v x = m) :
      UniformZ w (Function.uncurry (turnMF g))
  uniform_turnBed [Zoom] {g : K → Cloth K} {m} {w} (hw : 0 ≤ w)
      (h : UniformZ w (Function.uncurry g)) (far : ∀ v x, 6 ≤ Hall.radius x → g v x = m) :
      UniformZ w (Function.uncurry (turnBed g))
  test [Request] [Design] [Forecast] [Zoom] {y b S g}
      (h : Wx.Climate y b) (s : Wx.ZoneSafe y S) (w : WarmBox b y S g) :
      Wx.Test b (Wx.warmOn y S) (turnBed g)
  box [Request] [Design] [Forecast] [Zoom] {y b S} {g : K → Cloth K} {r}
      (h : Wx.Climate y b) (s : Wx.ZoneSafe y S)
      (p : ∀ v x, b.level x ∈ Wx.field y ∩ S → Price r (g v x))
      (t : Wx.Test b (Wx.warmOn y S) (turnBed g)) :
      WarmBox b y S g
  visage [Request] [Design] [Forecast] [Zoom] {y b j}
      (h : Wx.Climate y b) (pos : 0 ≤ j) : ∃ β, Visage b y j β
  warm_joint [Request] [Design] [Forecast] [Zoom] {y b} {X : Type} [Arcs X]
      (h : Wx.Climate y b) (f : K → K4 → X) (v) {p : K4}
      (hp : p 2 ∈ Wx.field y)
      (reg : Hol (Function.uncurry f) (disc (0.759 * y.nextDialPrices.W) (v, b.pocketChart p))) :
      Hol (fun q : K × K4 => f q.1 (b.pocketChart q.2))
        (disc (y.x * c 170) v ×ˢ ZoomCalc.box (Wx.warmWidths y (p 2)) p)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Campaign
