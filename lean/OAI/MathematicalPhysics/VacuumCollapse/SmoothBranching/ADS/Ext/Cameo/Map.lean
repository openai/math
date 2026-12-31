module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Cameo.Film
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ribbon.Loom
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.WZ.Gig
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Visage.Lamp

/-!
# One-step optical prescription

In breact correction we can prescribe the leading optical term of
a single transaction, in the following sense:

* at poses with coverage,
* for positive polarity,
* in finitely many angular jet coordinates (here DD readings),
* up to a power gain on cost of prescription.

Price budget in demand: no fee proportional to jet order. Wages for a
program are 24-leaf cost below the demand price. We get very little
vacuum contamination. Width is preserved.

This is for the isolated through-pen leading coefficient (actual
transaction W as exposed by Gig).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Cameo

set_option autoImplicit false
set_option genSizeOf false

@[expose] public section
noncomputable section

open ZoomCalc Credit Ribbon Pass WZ Pen
variable [Request] [Design] [Forecast] [Press] [Chief]

section
variable [Zoom] {e : Venue}

abbrev gig (w : e.Wings) (a : Addr e.y) : Gig e := ⟨w.1, a⟩

structure Capture (w : e.Wings) (s : Spool) (a : Addr e.y)
    (l : Lease) (g : K) (q : ℝ) (D : Framelet → Fiber) (f : Item e.y) : Prop where
  play : (gig w a).Play l (q - 24 * e.y.p e.j) f
  mirror : f.Mirror e.group
  housed : Housed w s g 0.615 f
  vac (neg v X t x) : Price (q + e.y.x * c 179) ((gig w a).Vac f neg v X t x)
  bare (neg v X t z) : z ∈ zone → Price (q + e.y.x * c 179) ((gig w a).Bare f neg v X t z)
  focus (d X p) : Noon w s p →
    Price (q + e.y.x) (Visage.tape w ((gig w a).W f false) d X p - D d X p)

end

class MapTheory : Prop where
  capture [Zoom] {e : Venue} (he : e.OK) {r : Tray} (hr : r.OK e)
    {w : e.Wings} {s : Spool} (hs : s.Works r e w)
    {a : Addr e.y} (ha : a.wing = w.2) (hm : a.task.solo = false)
    {l : Lease} (hl : l.Good e.y e.j)
    {g : K} (hg : 0.03 ≤ g)
    {q : ℝ} {D : Framelet → Fiber}
    (hf : ∀ d, Weft w s g 0.615 l ((gig w a).charge false) (D d))
    (hp : Price q D) :
    ∃ f, Capture w s a l g q D f

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Cameo
