module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.EngineOffice

/-!
# Local multiplier and translation criteria

For the axial calendar in ADS dann. We need localized regularity
even on factors not controlled on the whole meridian or slot.
To transport tests by small Cartesian moves we need to account for
the change in yaw adjusting the pulse coordinate.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Engine
open ZoomCalc Raw Engine.Aurora
open scoped ComplexConjugate

variable [Zoom] [Request] [Design] [Forecast] {b : Place.Book} {m : Menu}

/-- A multiplier good near X. We ask for the lift only in this boxlet,
but for arc tests across the whole pose when hitting the boxlet. -/
structure Place.Book.Glaze (b : Place.Book) (X : K4) (z : Air × K4 → KC) : Prop where
  lift : LiftsOn z {p | b.Boxlet X p.2}
  arc ⦃r⦄ : r ∈ G.Wx.warm b.yr → ∀ ⦃a p⦄, G.Wx.Probe b.ann r a p →
    (∃ t ∈ delta, b.Boxlet X (b.ann.pocketChart (p t))) →
    Arc (fun t => z (a t, b.ann.pocketChart (p t)))

namespace Engine

def PixelSite.slide (h : K4) (d : PixelSite) : PixelSite :=
  (d.1, d.2.1, d.2.2 + h)

def Hop.slide (h : K4) : Hop m := ⟨fun d _ => d.slide h, 1⟩

namespace Aurora
variable {j : Jar b}

/-- A small regular yaw adjustment for a Cartesian shift. -/
def Jar.Jitter (j : Jar b) (h : K4) : Prop :=
  ∃ δ : Air × K4 → K, UniformZ j.wide δ ∧
    G.Wx.Test b.ann (G.Wx.warm b.yr) (Function.curry δ) ∧
    Price (j.wide + 1) δ ∧
    ∀ a X, b.Lit X → IntK (j.yaw a (X + h) - j.yaw a X - δ (a, X))

/-- Calendar criterion for a small shift. -/
structure Show.Slips (s : Show j) (h : K4) : Prop where
  lit (X) : b.Lit X ↔ b.Lit (X + h)
  back {d : PixelSite} {l} : CartInt l → s.Admits (d.slide h) l → s.Admits d l
  safe {p} : p ∈ s.canvas.scans → (Hop.slide h).Safe s.Admits p s.canvas.scans
  ratio : s.program.stage = .idle → ∀ ⦃a ξ X l⦄, CartInt l →
    s.Admits (j.ring a ξ X) l → l.1 ≠ 0 →
    b.Glaze X (fun z =>
      let d : PixelSite := j.ring z.1 ξ z.2
      s.dyeE d l.1 * conj (s.dyeE (d.slide h) l.1))

end Aurora
end Engine

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E
