module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Symbol.Core
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Place.TestOnion
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Minor.Plane.Plane
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice

/-!
# Reference for the pocket minor

See F D5. The same configurations that will provide witnesses for
the tests should already have good algebraic properties at plane
order. This interface collects what we need of the plane reference.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Symbol

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped DesignGate

open Place

variable {d : Dim} {k : Kind}

/-- Velocity-weights sample on the head channel. -/
def head {R : Type} (v : d.Voice k R) : Sample (d.Leg k) R :=
  Sample.make v.x v.z (v.w .head)

variable [Boards]

structure ReadyVoice (v : d.Voice k ℝ) : Prop where
  hum : v.Hum
  fuel : MvPolynomial.eval (head v) (board d k).fuel ≠ 0
  plane (stress : Bool) (h : stress → k = .loom) :
    Minor.Plane (subst (head v)) (matrix d k stress)

/-- Good reference configurations at sufficient loom width. -/
class Rack where
  lanes : ℕ → ℕ
  ref (d : Dim) (k : Kind) : d.Voice k ℝ
  ready {d : Dim} {k : Kind} (hw : d.Wide) (he : Even d.order)
    (hn : lanes d.order ≤ d.lanes) (hk : k = .square ∨ k = .loom) :
    ReadyVoice (ref d k)

variable [Request]

class Boost [Design] [Rack] : Prop where
  lanes : Rack.lanes dims.order ≤ dims.lanes

@[design_gate]
theorem boost [Rack] : DesignGate Boost :=
  (DesignGate.gap (p := 14) (q := 15) (by decide) (by decide) (by decide)
    (fun n => Rack.lanes (4*n))).mono (fun h => ⟨h⟩)

variable [Design]

omit [Boards] in
theorem dims_even : Even dims.order := by
  refine ⟨2 * c 14, ?_⟩
  change 4 * c 14 = _
  omega

omit [Boards] in
theorem dims_wide : dims.Wide := by
  let n := 10000 * (10000 * dims.freq + 100)
  let r := Nat.sqrt dims.order
  have h : 2 * n ≤ r := by
    apply Nat.le_sqrt.mpr
    change 2 * (10000 * (10000 * c 13 + 100)) * (2 * (10000 * (10000 * c 13 + 100))) ≤ 4 * c 14
    exact_mod_cast (show 2 * (10000 * (10000 * (c 13 : ℝ) + 100)) *
      (2 * (10000 * (10000 * (c 13 : ℝ) + 100))) ≤ 4 * c 14 by eprice [])
  have hr : r + 1 ≤ r * 2 := by
    have : 0 < n := by unfold n; omega
    omega
  unfold Dim.Wide
  rw [mul_comm 10000 dims.base, mul_assoc]
  calc
    dims.base * n ≤ r * 2 * n := Nat.mul_le_mul_right n hr
    _ ≤ r * r := by rw [mul_assoc]; exact Nat.mul_le_mul_left _ h
    _ ≤ dims.order := Nat.sqrt_le _

theorem Boost.ready [Rack] [Boost] (hk : k = .square ∨ k = .loom) :
    ReadyVoice (Rack.ref dims k) :=
  Rack.ready dims_wide dims_even Boost.lanes hk

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Symbol
