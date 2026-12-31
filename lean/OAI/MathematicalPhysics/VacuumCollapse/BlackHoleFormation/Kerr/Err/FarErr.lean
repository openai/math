module
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Err.Err
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.ForgetP
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Far.Cost
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Far.Weight
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.FarShapeJet
public import OAI.MathematicalPhysics.VacuumCollapse.VIKerrFarLawOperators
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Spin.WeylPull
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Jet.Deriv

/-!
# The far budget

This supplements the compact-region budget. The projections use the
same splitting as the PDE estimates. Here we keep a cost on the
original Weyl variable, as opposed to its spin version, for convenience.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Err

set_option autoImplicit false
@[expose] public section
noncomputable section

open SmoothBranching.Ultra SmoothBranching.CEFE
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

variable {d : Drum}

open Kerr.Far

def spin (e : Err d) : Jet d.zone Spin := e.w.map Spin.ofTwoL

def rest (e : Err d) : Jet d.zone Spin := weylShape.q e.spin

def basic (e : Err d) : Jet d.zone (Frm TAlg) := e.a.map Kerr.forgetP

def deep (e : Err d) : Jet d.zone (Frm TAlg) :=
  (d.jang.post Kerr.Far.deep (fun _ => contDiff_deep.contDiffAt)).ap e.a

structure Far (e : Err d) (N : ℕ) (ε : Hy ℝ) (θ : Bool) (t : d.Time) : Prop where
  w (l : Level) : FarCost e.w (farWeight l) true (l.order N) ε θ t
  rest (l : Level) : FarCost e.rest (farWeight l) false (l.order N) ε θ t
  a (l : Level) : FarCost e.a (transportWeight l) false (l.order N) ε θ t
  deep (l : Level) : FarCost e.deep (deepWeight l) false (l.order N) ε θ t
  peak (z : ∀ [UIdx], d.zone.Loc) : Ev (z.val 0 ≤ t.val) → Ev (x z.val ≤ 1/8) →
    Jet.ZCap z (N - 15) θ e.basic ε

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Err
