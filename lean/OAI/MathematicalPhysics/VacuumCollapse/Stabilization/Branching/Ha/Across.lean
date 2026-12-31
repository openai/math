module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Studio
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World.IVPairSwitch
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha

open scoped Names

open_stabilization_methods

/-!
# Extension across chambers

From shrinking to expanding we use the switch of spacetime charts; the
scale prescription changes too (by twice the radial clock, when adjusting
the metric itself). We pose an extension problem (`Pairing`) in E.

For approximate or off-trial I data we still match through a smaller
overlap, prescribing in E a residual tapered from that of the switched
field (Ha4). This is `Transfer`.

`Variation` and `Tangent` are the corresponding linear systems.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped Extensions.Matrix
open SmoothBranching

open Set Branching.EAlg SmoothBranching.EAlg SmoothBranching.World
open scoped Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

local notation "G" => Ten ℝ

def switchMat (z : V 4) (q : G) : Mat 4 4 :=
  let J := jacmat switchF z
  Real.exp (-2 * radClockF (sp z)) • (Jᵀ * Reduced.decode q * J)

def switched (u : Ground G) (z : V 4) : Mat 4 4 :=
  switchMat z (u.uncurry (switchF z))

/-- Geometric condition for posing extension. -/
structure Tunnel (u : Ground G) : Prop where
  sliced : ∀ z, radF (sp z) ∈ Icc 0.123 0.133 → Sliced (switched u z)
  out : OutflowE (switched u) (Icc 0.123 0.133)

def pass (z : V 4) (q : G) : G := Reduced.encode (switchMat z q)

def across (u : Ground G) : Ground G := fun t x =>
  pass (tx t x) (u.uncurry (switchF (tx t x)))

def dAcross (u du : Ground G) : Ground G := fun t x =>
  let z := tx t x
  fderiv ℝ (pass z) (u.uncurry (switchF z)) (du.uncurry (switchF z))

/-- One through 0.130, zero from 0.132. -/
def taper (x : V 3) : ℝ := Real.smoothTransition (500 * (0.132 - radF x))

def trail (east : Setup) (u : Ground G) : Ground G := fun t x =>
  taper x • Reduced.form.resid ((east.expand 0).envBase t x, (across u).j2 t x)

def dTrail (east : Setup) (u du : Ground G) : Ground G := fun t x =>
  taper x • (Reduced.form.lin
    ((east.expand 0).envBase t x, (across u).j2 t x)).resid ((dAcross u du).j2 t x)

structure Pairing (east : Setup) (ξ : Slots ℝ) (r : ℝ) (u v : Ground G) : Prop where
  tunnel : Tunnel u
  rim : ∀ t x, radF x ∈ Icc 0.123 0.133 → v t x = across u t x
  solves : ∀ t x, x ∈ ke r → (east.expand ξ).F v t x = 0

structure Transfer (east : Setup) (ξ : Slots ℝ) (r : ℝ) (u v : Ground G) : Prop where
  tunnel : Tunnel u
  rim : ∀ t x, radF x ∈ Icc 0.123 0.130 → v t x = across u t x
  solves : ∀ t x, x ∈ ke r → (east.expand ξ).F v t x = trail east u t x

structure Variation (east : Setup) (ξ : Slots ℝ) (r : ℝ) (u v du dv : Ground G)
    (dξ : Slots ℝ) : Prop where
  rim : ∀ t x, radF x ∈ Icc 0.123 0.133 → dv t x = dAcross u du t x
  solves : ∀ t x, x ∈ ke r → (east.expand ξ).dFξ v dv dξ t x = 0

structure Tangent (east : Setup) (ξ : Slots ℝ) (r : ℝ) (u v du dv : Ground G)
    (dξ : Slots ℝ) : Prop where
  rim : ∀ t x, radF x ∈ Icc 0.123 0.130 → dv t x = dAcross u du t x
  solves : ∀ t x, x ∈ ke r →
    (east.expand ξ).dFξ v dv dξ t x = dTrail east u du t x

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha
