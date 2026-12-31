module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wall.LauncherContract
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wax.RangeSeal

/-!
# Wax criterion for wall pencils

The launcher's part of sharp-width motions. We ask for the extra
analyticity of the metric needed through the flight; we also ask
for an identification between pose criteria. We use the parameter
charts (`Course`) in the criterion.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wall

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Ultra ZoomCalc Stage Silo
variable [Request] [Design] [Forecast] [Block] [Aperture] [Vista] [Bell] [Rider] [PiecerAll]
open Room Stave Wax Zinc

variable [Grain] [Factory] [Peaks] [Iron]

section
variable [Zoom]

/-- Variation smaller than both angular margins. -/
def Rig.trim (r : Rig K) (a b : K) : Prop :=
  High 0 ((b - a) / (|a - low r.p r.copy| + r.w)) ∧
  High 0 ((b - a) / (|high r.p r.copy - a| + r.w))

/-- Wax input criterion. A small pose displacement in parameter
coordinates, respecting also frame pace in physical coordinates,
should be admissible iff **both** angular margins are respected. -/
def Trimmed (i : Seal) (c : Coupon) (μ : K) (X : Token) (d : Bool)
    (a : Take) (e : Bool) : Prop :=
  let f := Factory.studio
  let w := Copy.ofColor a.color
  let r := f.rig a.b w e
  let pose (z : Param K) (x : Pin) := f.place a.b w e x.1 z = x.2
  ∀ x, i.charge c x → ∀ z, pose z x → r.Zone 44 1.149 z →
  Bright ((a.half e x.1).haze a.short (r.encode z)) →
    (∀ k ∈ route w z, Hol (Function.uncurry a.b.nom)
      (disc (i.T c) (x.1, f.place a.b w e x.1 k))) ∧
    ∀ y, (i.frame c).pace x y → ∀ z', pose z' y → z' ∈ Course.sheet r.p →
      High (i.T c) (z'-z) →
      (y ∈ i.goal c μ X d x ↔ r.trim (z.1 1) (z'.1 1))

end

class Trim : Prop where
  ride [AlmanacTables] [Zoom] [Desk] [Calendar] {p : Province} {g : Ensemble}
      {i : Seal} {μ : K} {X : Token} {d : Bool} {a : Take} {t : Toll} {e : Bool} :
    p.OK → g.OK p → i ≠ .roost → 0 ≤ i.T g.coupon →
    Calendar.dw * s 270 ≤ i.T g.coupon →
    a.role = .wall → t.cap = 0 → a.At (g.day d) t →
    Trimmed i g.coupon μ X d a e →
    ∃ skid, Ride i g.coupon μ X d (a.gear t) a.short (a.half e) skid

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wall
