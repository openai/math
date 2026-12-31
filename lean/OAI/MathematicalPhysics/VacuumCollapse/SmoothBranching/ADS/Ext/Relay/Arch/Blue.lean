module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Arch.Clasp
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Rim.Ripple
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.WeylAxis

/-!
# Blue: the arch meeting the caps

We specify some geometry around the cap corners: positioning,
clearance and contacts with the arch (ADS rgeo: shooting with
clearance, corner contacts). See also `Clasp` for the choice
of the targets.

The annulus geometry is needed very finely on the scale of a corner.
Also, a clearance property is needed even *before* proving
nondegeneracy at the turn: that's how we can arrange to have twist
vanishing on the ascent.
Finally, we'll need quantitative comparisons of certain direction
vectors that are not exactly rung velocities. `Rim` has some tests
in pocket coordinates; here we give results instead in the meridian
plane and in terms of the reference arch rays.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Arch

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Ultra Set ZoomCalc Geod DSL Zinc Silo
open ZoomCalc.Cart (size)

variable [Request] [Design] [Forecast] [Block]

section
variable [Zoom]

/-- Rough placement of the two corner targets in pocket coordinates. -/
def Marked (h : Hall K) : Prop :=
  ∀ b,
    let tip := Rim.targetAt h b
    |tip.1 - 0.96875| ≤ 0.005 ∧
    |tip.2 - (if b then 0.25 else -0.25)| ≤ 0.005

namespace Forge

/-- Joint-exposure test: a candidate cap point (with a test velocity family)
has been found near an arch needle labeled x, time t. -/
structure Both (f : Forge K) (h : Hall K) (i : Beam) (x t : K)
    (q : Query) (r : Reply) : Prop where
  time : 1.5 ≤ |t|
  /-- Arch outward-heading tests yield clearance for the cap. -/
  positive {n τ} : |n| ∈ Icc (0.001 : K) 2 → 0 < t*n → size τ ≤ 100 →
    size (difZ (f.folds i) q.x.2 τ - n • f.lineVel i.copy x t) ≤ f.d^s 611 →
    ∀ d, ∀ α ∈ heights, ∀ y ∈ box h q, bite h ≤ r.slope d α y τ
  /-- Cap tests can give arch clearance; sign of x tracks upper or lower face.
  We allow a positive scaling down. -/
  across {τ} : τ ∈ r.test → 0.9 * f.w ≤ |x| →
    ∃ a ∈ Ioc (0 : K) 1, size (a • τ) ≤ 1 ∧
      let c := cross (f.lineVel i.copy x t) (difZ (f.folds i) q.x.2 (a • τ))
      (0 < x → c ≤ -(f.d^s 611)) ∧ (x < 0 → f.d^s 611 ≤ c)

/-- Clearance test at a point y near an arch needle. -/
structure Meets (f : Forge K) (h : Hall K) (i : Beam) (x t : K) (y : K4) : Prop where
  level : h.d^s 611 ≤ h.level y
  off : h.off y ≤ -1
  wet : (t ≤ f.dial.1.1 - f.toe ∨ f.dial.1.2 + f.toe ≤ t) → Rim.Wet h y
  contact {q : Query} {r : Reply} : q.x.2 = y → Rim.Response h q r → f.Both h i x t q r

/-- Guarantees about the arch placement —
progressively, as different properties of the forge are verified. -/
structure Horizon (f : Forge K) (h : Hall K) (dw : ℝ) : Prop where
  targets : f.Targets
  twist : f.Drawn →
    ∀ t ∈ f.span, t ≤ 0 → Ell.Orbit.Z f.g (f.pos f.core t) = 0
  meets : f.Crafted dw →
    ∀ (i : Beam) (x t : K) (y : K4), |x| ≤ f.breadth → t ∈ f.span →
    size (f.folds i y - f.lineSpot i.copy x t) ≤ f.d^s 640 →
    f.Meets h i x t y

end Forge

end

class Blue [Aperture] [Vista] [Bell] [Rider] : Prop where
  horizon [AlmanacTables] [Zoom] [Desk] [Calendar] {p : Province} :
    p.OK → Marked p.hall → (base p).Tiny Calendar.dw →
    (base p).Horizon p.hall Calendar.dw

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Arch
