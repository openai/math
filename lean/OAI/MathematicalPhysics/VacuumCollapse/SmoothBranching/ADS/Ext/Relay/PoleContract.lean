module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Pole.Trench
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastEvent

/-!
# The wall-to-pole interface: launch data on the trench

Bring the trench geometry into an era; in particular we have through-prefix
width guarantees for launching the polar pencils. See `Trench`, `Lode`.
This doesn't yet need any identification of sleeves, or contact information.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Ultra ZoomCalc Stage Silo Set ZoomCalc.Cart
open scoped Matrix

namespace Pole

/-- Polar chart parameters. -/
def capeRaw [Grain] (h : Hall ℝ) (b : Bool) : Bay ℝ :=
  ⟨h.s, Grain.p, Real.sqrt Grain.p, b⟩

variable [Zoom]

def cape [Grain] (h : Hall K) (b : Bool) : Bay K :=
  ⟨h.s, K.real Grain.p, K.real (Real.sqrt Grain.p), b⟩

variable [Request] [Design] [Forecast] [Block] [Grain] [Intake]

/-- The two wall profiles on the specified cap. -/
def supply (y : Brochure) (b : Bool) (v : K) : Conduit K :=
  Intake.zoom y.print (y.ledger v) b

/-- Trench fields, all together. -/
def fields (y : Brochure) (b m : Bool) (x : K × V4 K) :=
  let c := supply y b x.1
  (c.w m x.2, c.F m x.2, c.H m x.2)

/-- Through the trench. -/
def alley : Set (V4 K) :=
  {x | |x 1| ≤ 0.96 ∧ a x ∈ Icc 0.2 0.31}

variable (y : Brochure) (b : Bool)

/-- Nominal width for the smaller calls. -/
def bathed (v : K) (u : ℝ) : Prop :=
  ∀ x ∈ trench, a x ≤ 0.4 →
    Hol (Function.uncurry y.nom) (disc u (v,(cape y.hall b).cart gloss x))

structure Supplied : Prop where
  good (v) : (supply y b v).Good (cape y.hall b)
  link {v} {l : Hy (Ledger ℝ)} : (y.ledger v).Link l →
    (supply y b v).Link (Intake.raw y.print l b)
  lifts (m) : LiftsOn (fields y b m) {x | x.2 ∈ trench}
  wet {v u} : 0 ≤ u → (∀ x : V4 K, 2 ≤ |x 3| → Hol (Function.uncurry y.nom) (disc u (v,x))) →
    ∀ m, ∀ x ∈ trench, Hol (fields y b m) (disc u (v,x))
  small {v u} : 0 ≤ u → bathed y b v u →
    ∀ m, ∀ x ∈ alley, Hol (fields y b m) (disc u (v,x))
  lips {v w} (m) {x} : x ∈ trench →
    size (fields y b m (v,x) - fields y b m (w,x)) ≤ y.hall.d ^ s 620 * min 1 |v-w|
  echo {v w dt} : (∀ x : V4 K, 2 ≤ |x 3| → y.nom w (x + ![bitSign b * dt,0,0,0]) = y.nom v x) →
    ∀ m, ∀ x ∈ trench, fields y b m (w,x + ![dt,0,0,0]) = fields y b m (v,x)

/-- Through both years. -/
structure Joined (c : Coupon) (b : Bool) : Prop where
  diff (m v) {x} : x ∈ trench →
    size (fields c.y b m (v,x) - fields c.z b m (v,x)) ≤ c.y.hall.d ^ s 620
  price (m v) {x} : x ∈ trench →
    Price (c.y.slip.x * c.y.slip.page.v 216)
      (fields c.y b m (v,x) - fields c.z b m (v,x))

end Pole

open Pole

variable [Request] [Design] [Forecast] [Block] [Grain] [Intake]
variable [Aperture] [Vista] [Bell] [Rider]

class Wall.TrenchLease : Prop where
  supply [AlmanacTables] [Zoom] [Desk] [Calendar] {p : Province} {s : Stagebill} :
    p.OK → s.OK p → ∀ b, Supplied s.b b
  joined [AlmanacTables] [Zoom] [Desk] [Calendar] {p : Province} {e : Ensemble} :
    p.OK → e.OK p → ∀ b, Joined e.coupon b

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay
