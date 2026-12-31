module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.WeylOrbit
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ExteriorEllAxialK
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Cal.Zoom

/-!
# Twist pair in Cartesian coordinates

There is no polar singularity in this version of the twist. In particular
one can transport it directly along any path to the axis.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Cal Filter EE.Spot ZoomCalc

namespace Orbit

variable [Zoom]

/-- Killing pair for stationary axisymmetric fields. -/
def killing : DuoField K :=
  fun i x => bif i.val == 0 then AxK.dt else AxK.axis x

def Z (g : MetricField K) : Pt K → Two K := twist g killing

end Orbit

open Orbit

class AxisTwistTheory : Prop where
  nice [Zoom] (i : Fin 2) (x : Pt K) : niceV (killing i) x
  nice_Z [Zoom] {g : MetricField K} {x} :
    IsMetricAt g x → niceV (Z g) x
  axis_Z [Zoom] {g : MetricField K} {x} :
    AxK.cylrad x = 0 → Z g x = 0
  conserved_Z [Zoom] {g : MetricField K} {x} {Λ : K} :
    IsMetricAt g x →
    (∀ᶠ y in hood x, AxK.ToricAt g y ∧ ricci g y = Λ • g y) →
    ∀ i a, D i (fun y => Z g y a) x = 0
  lifts_Z [Zoom] {g : MetricField K} (w : ℝ) {u v : Set (Pt K)} :
    LiftsOn g v → (∀ x ∈ u, disc w x ⊆ v ∧ Hol g (disc w x) ∧ (g x).det ≠ 0) →
    LiftsOn (Z g) u
  hol_Z [Zoom] {g : MetricField K} {x w r} :
    Hol g (disc w x) →
    (∀ y ∈ disc w x, Price r (g y).det) → Low r (g x).det →
    Hol (Z g) (disc w x)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell
