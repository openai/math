module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge.Lantern.Launch
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Geod.Round
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorEllBounded

/-!
# A low derivative estimate for the bridge porch

To control low derivatives of our lanterns near launch. In this
short argument we have an enormous reserve in the exponent
controlling numerical growth.

We're on the launch plate and our launch syntax (`Keel`).
The formula here is the unclipped chart, with a fixed rescaling
of launch momentum for use near a center. This lets us assume
third order control takes place in three places only - the yaw
(grazing data here), the launch metric, and the endpoint map as a
black box in normalized variables.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge.Lantern.Porch

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open DSL Ultra ZoomCalc
open Silo Stave Stage
open scoped Matrix ZoomCalc.Fast.Table ZoomCalc.Fast
open Geod

open ZoomCalc.Cart (size)

section
variable [Zoom] [Grain] (k : Keel K) (d : Ledger K)

/-- Normalized launch, near the point of interest. -/
def fromLabel (lam : K) (q : K4) : Phase K × K :=
  let g := k.guide d
  let l := (enc k.spin k.e q).1
  (Round.rescale lam⁻¹ (g.start l (g.j l)),lam*q 3)

def endpoint (d : Ledger K) (b : Phase K × K) := Round.record d.nom b

/-- Unclipped chart. -/
def here (lam : K) (q : K4) := (endpoint d (fromLabel k d lam q)).1.1

def ride (lam : K) (q : K4) := k.view (q 1) (here k d lam q)

/-- Numerical inputs at launch. -/
structure Ready (l : Launch K) (B : K) : Prop where
  radial : |l 2| ≤ reserve / 2
  frame : ∃ A : Mat4 K, size A ≤ B ∧ ∀ a,
    (k.guide d).frame a = AxK.polarJac (k.oval a) * A
  det : B⁻¹ ≤ |((k.guide d).frame l).det|
  gap : B⁻¹ ≤ k.gap l

  b : B⁻¹ ≤ ((k.guide d).socket l ((k.guide d).j l)).b
  delta : B⁻¹ ≤ ((k.guide d).socket l ((k.guide d).j l)).delta
  metric : size (d.nom ((k.guide d).q l)) ≤ B
  regular : B⁻¹ ≤ |(d.nom ((k.guide d).q l)).det|
  hol : HolAt d.nom ((k.guide d).q l)
  cost : Bounded3 B d.nom ((k.guide d).q l)

/-- The angle is represented as a function of scaled labels, using
a slow clock (absorb sign/unit conventions outside `f`). -/
def Turns (k : Keel K) (d : Ledger K) (B : K) : Prop :=
  ∃ (c v μ : K) (f : K4 → K),
    |c| ≤ B ∧ |μ| ≤ B ∧
    (∀ x, |f x| ≤ B ∧ HolAt f x ∧ Bounded3 B f x) ∧
    ∀ q, k.angle d (enc k.spin k.e q).1 = c * f (vec4 v (μ*q 0) (q 1) (q 2))

/-- Numerical inputs including at the endpoint. -/
structure Fresh (q : K4) (lam B : K) : Prop where
  big : 100 ≤ B
  spin : k.spin ∈ Set.Icc B⁻¹ 1
  pitch : |k.deck| ≤ B
  radial : |q 2| ≤ B
  duration : |q 3| ≤ B
  rate : |lam| ∈ Set.Icc B⁻¹ B
  ready : Ready k d (enc k.spin k.e q).1 B
  turns : Turns k d B
  space : size (ksp (here k d lam q)) ≤ B
  cyl : B⁻¹ ≤ AxK.cylrad (here k d lam q)
  view : B⁻¹ ≤ AxK.rot (-q 1) (here k d lam q) 1

  radius : B⁻¹ ≤ AxK.srad (here k d lam q)
  hol : HolAt (endpoint d) (fromLabel k d lam q)
  cost : Bounded3 B (endpoint d) (fromLabel k d lam q)

end

/-- Use a large but fixed exponent for this composition of
third derivative bounds. -/
def power : ℕ := 2^4096

class Theory : Prop where
  fees [Zoom] [Grain] {k d q lam B} :
    Fresh k d q lam B → Bounded3 (B^power) (ride k d lam) q

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge.Lantern.Porch
