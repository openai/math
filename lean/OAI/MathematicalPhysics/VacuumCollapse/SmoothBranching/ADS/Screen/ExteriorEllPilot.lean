module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ExteriorEllAxialK
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcDefs

/-!
# Round-screen stationary pilots

Cf. ADS. Here the inner screen has already been straightened
to r=3 and we don't rescale to mass one; the time coordinate is normalised at
the AF end. Use `AxK` for polar conventions. Price calculus packages the
regularity and asymptotics. Besides the properties below, the metric will
be vacuum. Width refers to a price, not a distance.

Also, weighted spaces for stationary problems. Annuli are scaled by r,
including the time direction (though that makes little difference in this
section). All prices below are in four Cartesian components.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc AxK
open scoped Matrix
variable [Zoom]

structure Pilot where
  g : KV 4 → KMat 4 4
  mass : K
  spin : K
  width : ℝ

/-! ### Function spaces on the exterior -/

/-- Includes a price neighbourhood of the screen. -/
def extAF (w : ℝ) : Set (KV 4) :=
  {x | 3 ≤ srad x ∨ High w (srad x - 3)}

/-- Allowed motions, measured in an annulus. -/
def discAF (w : ℝ) (x : KV 4) : Set (KV 4) :=
  {y | High w ((srad x)⁻¹ • (y - x))}

structure RegAF {E R : Type} [Reps E R] [Arcs E] (w : ℝ) (f : KV 4 → E) : Prop where
  lifts : LiftsOn f (extAF w)
  hol : ∀ x ∈ extAF w, Hol f (discAF w x)

/-- Uniform price p after charging `decay` radial powers, through k ordinary
Cartesian derivatives (one more radial power charged per derivative). -/
def BoundAF {E : Type} [Sub E] [SMul K E] [Prices E] (w : ℝ) (k : ℕ)
    (decay p : ℝ) (f : KV 4 → E) : Prop :=
  ∀ x ∈ extAF w, ∀ s : ℝ, ExactPrice (-s) (srad x) →
    ∀ n ≤ k, ∀ v : Fin n → KV 4, Price 0 v →
      Price (p + (decay + n)*s) (iterZ n f x v)

/-! ### Multipoles at infinity -/

/-- Coefficient at order 1 for unit mass in area-radius coordinates. -/
def monopole (n : KV 3) : KMat 4 4 :=
  (2:K) • (KerrK.square dt + KerrK.square (ktx 0 n))

/-- Order-2 spin coefficient. Multiply by the signed angular momentum. -/
def spinTerm (n : KV 3) : KMat 4 4 :=
  let a := axis (ktx 0 n)
  (-2:K) • (Matrix.vecMulVec dt a + Matrix.vecMulVec a dt)

/-- Exact area-Schwarzschild expression with reciprocal radius z. -/
def schwarzFar (m z : K) (n : KV 3) : KMat 4 4 :=
  keta 4 + (2*m*z) • KerrK.square dt +
    (2*m*z / (1 - 2*m*z)) • KerrK.square (ktx 0 n)

def schwarz (m : K) (x : KV 4) : KMat 4 4 :=
  schwarzFar m (srad x)⁻¹ (sdir x)

/-- Collared variables for an expansion at infinity. -/
def tailDom : Set (K × KV 3) :=
  {q | High 0 q.1 ∧ High 0 (q.2 ⬝ᵥ q.2 - 1)}

namespace Pilot

def HasTail (P : Pilot) : Prop :=
  ∃ e : K × KV 3 → KMat 4 4,
    LiftsOn e tailDom ∧
    (∀ q ∈ tailDom, Hol e (disc 0 q) ∧ Price 0 (e q)) ∧
    ∀ x ∈ extAF P.width, High 0 (srad x)⁻¹ →
      let z := (srad x)⁻¹
      let n := sdir x
      P.g x = schwarz P.mass x + (z^2 * P.spin) • spinTerm n + (z^3) • e (z,n)

/-- Stationary, axisymmetric, inversion-even. Close to Schwarzschild,
with controlled higher jets in the price calculus; smooth AF expansion
with two normalised orders. -/
structure Shape (P : Pilot) : Prop where
  width : 0 ≤ P.width
  mass : High 0 (P.mass - 1)
  spin : High 0 P.spin
  symm : ∀ x ∈ extAF P.width, (P.g x).IsSymm
  toric : ∀ x ∈ extAF P.width, ToricAt P.g x
  even : ∀ x ∈ extAF P.width, EvenAt P.g x
  reg : RegAF P.width P.g
  far : ∀ x, 6 ≤ srad x → Hol P.g (discAF 0 x)
  close : ∃ p > 0, BoundAF P.width 2 1 p (P.g - schwarz 1)
  tail : P.HasTail

end Pilot

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen
