module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Seam.Phase
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.OptBox

/-!
# Geometry on optical sections

Conversions of momentum, traces of the seam phase, and flux. These
definitions target especially the **host** boxes in macro propagation,
where `D=∂t`, depth = 1 and coordinate times differ by a constant.
Here a section is "optical coordinate 0 held fixed", and we mean
the `t` of optical coordinates (slot 1) in `∂t`.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Box

set_option autoImplicit false

open ER

variable (B : Box)

/-- Cylinder velocity of the optical generator. -/
def gen (x : X 4) : X 4 := (B.J x).mv (B.D x)

/-- Spatial cylinder momentum of the generator. -/
def genP (x : X 4) : X 3 := X.tail ((tensor B.g (B.y x)).mv (B.gen x))

/-- Spatial cylinder unit direction covector. -/
def genDir (x : X 4) : X 3 := (len (B.genP x))⁻¹ • B.genP x

/-- A measure of angular separation for cylinder spatial momentum `p` from
the optical generator: sup-distance on the Euclidean unit sphere in
nondegenerate cases. -/
def angle (x : X 4) (p : X 3) : ℝ :=
  dist ((len p)⁻¹ • p) (B.genDir x)

/-- Section tangential momentum of a cylinder covector. -/
def tangent (x : X 4) (p : X 3) : X 3 :=
  X.tail ((B.J x).tp.mv (Ray.cov (tensor B.g (B.y x)) 0 p))

/-- Augment a section tangential momentum to a full null momentum:
zeroth slot in optical coordinates, by solving the null equation (linear
in this slot; we use this away from glancing). -/
def normal (x : X 4) (ξ : X 3) : ℝ :=
  let k := X.cons 0 ξ
  (B.metric x).inv.bil k k / (2 * B.L x 0 * (B.D x ⬝ᵥ k))

/-- Convert section tangential momentum back to cylinder spatial momentum. -/
def untangent (x : X 4) (ξ : X 3) : X 3 :=
  X.tail ((B.J x).inv.tp.mv (X.cons (B.normal x ξ) ξ))

/-- Scalar symmetrizer squared on section, for negative generator pairing
`τ` and unit depth. -/
def flux (x : X 4) (τ : ℝ) : ℝ :=
  √|(B.metric x).det| * B.L x 0 * (-τ)

variable (G : X 4 → Mat 4) (s : ℝ)

/-- Ray point in optical coordinates, parametrized by cylinder time. -/
def ray (z : Ray.Phase 3) (t : ℝ) : X 4 :=
  B.inv (Seam.endpt G s z t)

/-- Landing at optical point `x` with given tangential momentum. -/
def Lands (z : Ray.Phase 3) (x : X 4) (ξ : X 3) : Prop :=
  Seam.endpt G s z (B.y x 0) = B.y x ∧
  B.tangent x (Ray.flow G 0 s (B.y x 0) z).2 = ξ

/-- Retrace from a landing. -/
def traceBack (x : X 4) (ξ : X 3) : Ray.Phase 3 :=
  Ray.flow G 0 (B.y x 0) s (X.tail (B.y x), B.untangent x ξ)

/-- Phase of a seam wave restricted to a section. -/
def phase (u : ℝ) (q : Ray.Phase 3) : ℝ :=
  Seam.φ G s (B.y (X.cons u q.1), q.2)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Box
