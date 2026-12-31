module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Aurora.Cues

/-!
# Prelude: geometry of movements and wages
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Aurora

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Place

variable [Request] [Design] [Forecast] [Zoom]
variable {b : Book} {j : Jar b}

/-! ## Weather estimates through broader poses in the aperture -/

open Weather

/-- Widths for looking through the dust box. -/
def Widths.hazy (b : Book) : Widths :=
  ⟨dust b, dust b, 0, True⟩

/-- Additional properties of the aperture. -/
structure Frost (b : Book) : Prop where
  chill ⦃w : Widths⦄ : b.blank ≤ w.x → b.blank ≤ w.time →
    ∀ ⦃v p⦄, G.Wx.Probe b.ann (w.scope b) v p →
    (∃ t ∈ delta, b.Lit (b.ann.pocketChart (p t))) →
    (∀ t ∈ delta, b.Shutter (p t)) ∧
      Set.MapsTo p delta (box (frost b b.blank) (p 0))
  warm ⦃sc⦄ : sc ∈ G.Wx.warm b.yr → ∀ ⦃v p⦄, G.Wx.Probe b.ann sc v p →
    (∃ t ∈ delta, b.Lit (b.ann.pocketChart (p t))) →
    (∀ t ∈ delta, b.Shutter (p t)) ∧
      Set.MapsTo p delta (box (frost b b.blank) (p 0))
  hazy ⦃p q⦄ : b.Shutter p → Arc q → Set.MapsTo q delta (box (frost b (dust b)) p) →
    ∀ v, G.Wx.Probe b.ann ((Widths.hazy b).scope b) (fun _ => v) q

namespace Show
variable (s : Show j)

/-- Staying in focus over longer perturbations. -/
structure Awake : Prop where
  posed ⦃w : Widths⦄ : w.Moderate b s.x →
    ∀ ⦃d t t' c job e y⦄, s.ZoomPose (w.scope b) d → t ∈ delta → t' ∈ delta →
      s.Entry (d t) c job e y → s.Entry (d t') c job e y
  boxlet ⦃d d' c job e y⦄ : s.Entry d c job e y → j.beat d = j.beat d' →
    b.Boxlet d.2.2 d'.2.2 → s.Entry d' c job e y
  dust ⦃d d' c job e y p p'⦄ : s.Entry d c job e y → j.beat d = j.beat d' →
    b.Shutter p → b.ann.pocketChart p = d.2.2 → b.ann.pocketChart p' = d'.2.2 →
    p' ∈ box (frost b (dust b)) p → s.Entry d' c job e y

/-- Some estimates on finer scales. -/
structure Glitter : Prop where
  pose ⦃d₀ : SeatPoint⦄ : b.Lit d₀.2.2 → ∀ ⦃d⦄, Arc d →
    Set.MapsTo d delta (disc (100*b.d) d₀) → s.ZoomPose s.day d
  dye ⦃d₀ : SeatPoint⦄ : b.Lit d₀.2.2 → ∀ ⦃l⦄, s.Admits d₀ l → ∀ ⦃d⦄, Arc d →
    Set.MapsTo d delta (disc (b.d * c 13.02) d₀) → Arc (fun t => s.dye (d t) l)
  raw ⦃d c job e y q⦄ : s.Entry d c job e y → j.Point c d q →
    Hol (fun q' => s.dyeE (j.patron c d q') e * KC.phase (j.a.tel c e.1 q'))
      (disc (b.i 50) q)

end Show

variable (j)

/-- Prelude in this Jar. -/
structure Prelude : Prop where
  lens : Lens j
  usher : j.Usher
  frost : Frost b
  awake ⦃s : Show j⦄ : s.Sound → s.Awake
  glitter ⦃s : Show j⦄ : s.Sound → s.Glitter
  veil ⦃s : Show j⦄ : s.Sound → s.Veil
  closeup ⦃s : Show j⦄ : s.Valid → Closeup j s
  party ⦃s : Show j⦄ : s.Valid → ∀ f : Fuse b.page, f.Ready s → (f.party s).Valid s

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Aurora
