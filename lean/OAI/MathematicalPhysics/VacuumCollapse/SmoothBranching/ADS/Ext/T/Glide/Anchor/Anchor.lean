module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Wing
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Test

/-!
# Plane model and torque by finite tests

We want some properties for glider planes:

* they have limiting models satisfying the interaction condition;
* they pass the arc torque tests.

This file sets up a criterion near a fixed plane model with those
properties. The input besides the plane law and fixed bounds through
order ten is a **finite** list of point tests against that model.
Thus it will be usable when passing between zooms.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Anchor

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc

/-- Reference model hypotheses. -/
structure Good (q : J.Model) (short : Prop) : Prop where
  jcond : q.JCond
  half : Test.Torque.Good q (Real.pi/2)
  half' : Test.Torque.Good q (3*Real.pi/2)
  localTest (h : short) (s : ℝ) (hs : s = 0 ∨ s = Real.pi) :
    1/2 < q.A s ∧ 1/2 < q.ξ s ∧ q.B s = 0

def Bound [Zoom] (M : ℝ) (u : K → K) : Prop :=
  ∀ s, ∀ j : ℕ, j ≤ 10 → |iterZ j u s (fun _ => 1)| ≤ K.real M

/-- Absolute bounds. -/
structure Bounds [Zoom] (M : ℝ) (p : J.Plane) : Prop where
  A : Bound M p.A
  B : Bound M p.B
  C : Bound M p.C
  ρ : Bound M p.ρ
  ξ : Bound M p.ξ
  pos (s : K) : 1 ≤ K.real M * p.A s ∧ 1 ≤ K.real M * p.ρ s ∧ 1 ≤ K.real M * p.ξ s

structure Net where
  C : ℝ
  δ : ℝ
  points : Finset ℝ

/-- Point tests. -/
def Fit [Zoom] (n : Net) (q : J.Model) (p : J.Plane) : Prop :=
  ∀ s ∈ n.points,
    |p.A (K.real s) - K.real (q.A s)| ≤ K.real n.δ ∧
    |p.B (K.real s) - K.real (q.B s)| ≤ K.real n.δ ∧
    |p.ρ (K.real s) - K.real (q.ρ s)| ≤ K.real n.δ ∧
    |p.ξ (K.real s) - K.real (q.ξ s)| ≤ K.real n.δ

structure Works (M : ℝ) (q : J.Model) (short : Prop) (n : Net) : Prop where
  δ_pos : 0 < n.δ
  use [Zoom] {p w} :
    Wing.Law p w → Bounds M p → Fit n q p →
    p.Valid w ∧ Half.Both p ∧
      (∀ L : K, K.real n.C ≤ L → PlaneBound L p) ∧
      (short → ∀ d : K, d ≤ K.real n.δ →
        Half.Short.Test p 0 d ∧ Half.Short.Test p K.pi d)

class Theory : Prop where
  net (M : ℝ) (q : J.Model) (short : Prop) :
    1 ≤ M → Good q short → ∃ n, Works M q short n

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Anchor
