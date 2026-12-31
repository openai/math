module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.ArkRise
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Ark.Color

/-!
# Corridor palette

Interface for reading off the payload for incidence tests at the exit
(`dann`, F.D). At sunset just single-ray labels are eligible through
a whole shallow corridor. This gives

* the possibility of exact polarization by projection using just this
  corridor,
* the auxiliary axiality gate to impose after projection,
* the palette on the stall needed to recover outgoing leg tests
  (including on optics constructed via the gate).

See `Palette` and `Prism.Ready` for criteria allowing these assertions
to be used structurally.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Ark

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Campaign Engine Place

variable [Request] [Design] [Forecast] [E.Size] [Socket]

section
variable [Zoom]

abbrev finalShow {b : Book} (o : Office b) := (sunset b).showing o.toJar

abbrev coin {b : Book} (o : Office b) (X : KV 4) (l : Label b.page) :=
  o.vignette.coin X l.1

def stripe (b : Book) : Set K4 :=
  {X | Fuzzy (0.3e-14 * b.dial.Ldiam) (b.ann.level X) ∧
    Fuzzy (b.ann.level X) (4 * b.dial.Ldiam)}

structure Board (b : Book) (o : Office b) (r : Purse)
    (g : Gate b.page) (C : F.Fan.Cast) : Prop where
  axis {d} : g.axis d ↔ d.2.2 ∈ stripe b
  ok (d l) : g.ok d l
  quiet : g.quiet = ∅
  valid : g.Valid (finalShow o).canvas
  soft (d) : g.axis d → ∀ u k, g.weight u d (0,k) = 1
  fixed : ∃ w, ∀ x y, Price w (y - x) → ∀ a θ l, g.axis (a,θ,x) →
    ∀ u, g.weight u (a,θ,x) l = g.weight u (a,θ,y) l
  clear : C.Clear r.y r.h.ann r.h.mz r.h.lam (F.geo r.y)
  palette : Palette (finalShow o) (fun d => coin o d.2.2) g C (F.stall r)
  coin_zero (X) : X ∈ corridor b → coin o X 0 = 0
  closed (X) : X ∈ corridor b → ¬ (finalShow o).Open X
  negate {d : PixelSite} {l} :
    d.2.2 ∈ corridor b → CartInt l → (finalShow o).Admits d l →
    coin o d.2.2 (-l) = -coin o d.2.2 l
  spin {d : PixelSite} {l} :
    d.2.2 ∈ corridor b → CartInt l → (finalShow o).Admits d l →
    ∀ a : Sky, coin o (a.turn.pos d.2.2) l = coin o d.2.2 l
  ready {tint : KV 4 → K} : UniformZ (finalShow o).canvas.w tint →
    (∀ d, (finalShow o).ZoomPose (finalShow o).day d → Arc (fun t => tint (d t).2.2)) →
    Price 0 tint → (∀ X, tint X ≠ 0 → X ∈ corridor b) →
    Prism.Ready ⟨tint, coin o⟩ (finalShow o)

end

class Arena [Charter] : Prop where
  board [Zoom] {i z o r} : Office.Honest i z o → Tide i z o r →
    ∃ g C, Board (port i) o r g C

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Ark
