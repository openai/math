module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.Flights

/-!
# Glider connectors: further estimates

An addendum for `FlightTheory`: sharper information on the turning
rate, launch regularity, quiet-cylinder regularity, and extension
of launch maps.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Geod DSL T.Glide Ultra
open ZoomCalc.Cart (size)

variable [Request] [Design] [Block]

section
variable [Zoom]

structure Table.Polish (h : Hall K) (dw : ℝ) (m : Model) (p : Table K) : Prop where
  torque {e r} : Roll.Matched h dw m p e r →
    ExactPrice 0 (r.rate h m p e / r.gram h m p e 0 0 ^ 2)
  shiftT (x) : |p.shiftT x| ≤ toll h
  shiftZ (x) : |p.shiftZ x| ≤ toll h
  periodic (e l) {z} : Turn z →
    p.q e (l + ![z,0,0]) = p.q e l ∧
    p.lead e (l + ![z,0,0]) = p.lead e l
  frame (e g) {l} : Base h l →
    size ((p.unit h e g).frame l) ≤ toll h
  frame_diff (e g g') {l l'} : Base h l → Base h l' →
    size ((p.unit h e g).frame l - (p.unit h e g').frame l') ≤
      toll h * size (l-l')
  jac (e) {g w} : Air h w g → fare dw ≤ w →
    ∀ {a : Coord K}, Base h a.1 → |a.2| ≤ 12 →
      size ((p.unit h e g).jac a) ≤ toll h
  jac_diff (e) {g g' w w'} : Air h w g → Air h w' g' →
    fare dw ≤ w → fare dw ≤ w' →
    ∀ {a a' : Coord K}, Base h a.1 → Base h a'.1 → |a.2| ≤ 12 → |a'.2| ≤ 12 →
      Still h g a.1 → Still h g' a'.1 →
      size ((p.unit h e g).jac a - (p.unit h e g').jac a') ≤
        toll h * size (a-a')

structure Table.FiberLink (p : Table K) (r : Hy (Table ℝ)) : Prop where
  q (e) : Models (p.q e) (r.q e)
  lead (e) : Models (p.lead e) (r.lead e)

end

open FlightTheory

class Satin [Forecast] [T.Ridge] [Loop] [Cap] [FlightTheory] : Prop where
  polish :
    ∀ [Zoom] {h : Hall K} {dw : ℝ}, Station h dw threshold →
      ∀ m, Table.Polish h dw m (printer.tables h m)
  fiberLink :
    ∀ [Zoom] {h : Hall K} {dw : ℝ}, Station h dw threshold →
      ∀ {r : Hy (Hall ℝ)}, Reads h.d r.d → h.ann.Link r.ann →
        ∀ {τ : Hy ℝ}, Fine (fare dw) τ →
          ∀ m, Table.FiberLink (printer.tables h m) (printer.raw τ r m)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly
