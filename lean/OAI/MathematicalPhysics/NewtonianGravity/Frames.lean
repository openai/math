module

public import OAI.MathematicalPhysics.NewtonianGravity.AngularDefs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Quaternion
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Calculus.FDeriv.Defs

/-!
# Rotation frames

Definitions: axes, rotations, operations on frames, and spinors for
parametrizing frames.

As throughout most of this library we're interested in d = 2 (plane)
or d = 3 (space). Validity conditions such as nonvanishing or input
being a unit vector are on the lemmas; definitions are totalized.

The last coordinate (of angular momentum) is positive spin for the first
two coordinate axes. In the plane rotations have no tilt variables, but
the azimuthal angle has the same convention as in space.
-/

@[expose] public section
noncomputable section
namespace OAI.MathematicalPhysics.NewtonianGravity

open scoped RealInnerProductSpace
open ContinuousLinearMap

variable {d : ℕ}

local notation "End" d:arg => V d →L[ℝ] V d

/-! ## Rotations -/

/-- Cartesian coordinate axis, or zero if index out of range. -/
def axis (d i : ℕ) : V d :=
  if h : i < d then EuclideanSpace.single (⟨i, h⟩ : Fin d) 1 else 0

/-- Positive spin axis (last coordinate of angular momentum in the plane or space). -/
def north (d : ℕ) : Biv d := wedge (axis d 0) (axis d 1)

/-- Rodrigues rotation around oriented plane `a`, for a simple unit bivector `a`;
in space this is rotation around unit vector `a`. -/
def turn (a : Biv d) (θ : ℝ) : V d →L[ℝ] V d :=
  1 + Real.sin θ • spin a + (1 - Real.cos θ) • (spin a * spin a)

/-- Azimuthal rotation. -/
def azimuth (d : ℕ) := turn (north d)

abbrev turn2 := azimuth 2

abbrev turn3 (a : V 3) := @turn 3 a

/-- Short rotation from unit vector x to unit vector y (non-antipodal). -/
def shortestRot (x y : V d) : V d →L[ℝ] V d :=
  let A := spin (wedge x y)
  1 + A + (1 + ⟪x, y⟫)⁻¹ • (A * A)

/-- Cayley chart for rotations near the identity in the plane or space.
Parameter is tangent of half angle times unit bivector. -/
def cayleyRot (a : Biv d) : V d →L[ℝ] V d :=
  1 + (2 / (1 + ‖a‖ ^ 2)) • (spin a + spin a * spin a)

/-! ## Frame operations -/

section
open scoped FastHom
variable {m : ℕ}

/-- Adjoint for Cartesian spaces; a CLM over ℝ. -/
def vadj : (V d →L[ℝ] V m) →L[ℝ] (V m →L[ℝ] V d) :=
  adjoint.toContinuousLinearEquiv.toContinuousLinearMap

/-- Recover imaginary/skew part in angular coordinates. -/
def unspin : (End d) →L[ℝ] Biv d :=
  (2⁻¹ : ℝ) • ∑ i : Fin d, (wedge (axis d i)).comp (apply ℝ _ (axis d i))

/-- Body-angular Maurer–Cartan one-form. -/
def bodyMC (R : End d) : (End d) →L[ℝ] Biv d :=
  unspin.comp (compL ℝ (V d) (V d) (V d) (adjoint R))

/-- Lab-angular Maurer–Cartan one-form. -/
def labMC (R : End d) : (End d) →L[ℝ] Biv d :=
  unspin.comp ((compL ℝ (V d) (V d) (V d)).flip (adjoint R))

/-- One plus cosine of rotation angle in d = 2,3. -/
def cayleyDen (R : End d) : ℝ :=
  (4 - (d : ℝ) + ∑ i : Fin d, R (axis d i) i) / 2

/-- Inverse Cayley chart for rotations with nonzero denominator. -/
def cayleyInv (R : End d) : Biv d :=
  (cayleyDen R)⁻¹ • unspin R

/-- Left-invariant density in a Cayley chart. -/
def cayleyDensity (a : Biv d) : ℝ :=
  |((bodyMC (cayleyRot a)).comp (fderiv ℝ cayleyRot a)).det|

open InnerProductSpace (rankOne)

/-- Flip the given axis (or identity if out of range). -/
def flipAxis (d i : ℕ) : End d :=
  1 - (2 : ℝ) • rankOne ℝ (axis d i) (axis d i)

/-- Include Cartesian block of coordinates starting at index k. -/
def blockIncl (n d k : ℕ) : V n →L[ℝ] V d :=
  ∑ i : Fin n, rankOne ℝ (axis d (k + i)) (axis n i)

def planeIncl : V 2 →L[ℝ] V 3 := blockIncl 2 3 0

/-- Include all but the first coordinate. -/
def tailIncl (d : ℕ) : V (d - 1) →L[ℝ] V d := blockIncl (d - 1) d 1

/-- Unit direction. -/
def unitDir (x : V d) : V d := ‖x‖⁻¹ • x

/-- Oriented frame with first column e, in d=3 second column f.
In d=2, ignores f. Assumes these columns orthonormal. -/
def mkFrame : V d → V d → (End d) := match d with
  | 2 => fun e _ =>
    rankOne ℝ e (axis _ 0) + rankOne ℝ (perp e) (axis _ 1)
  | 3 => fun e f =>
    rankOne ℝ e (axis _ 0) + rankOne ℝ f (axis _ 1) + rankOne ℝ (wedge e f) (axis _ 2)
  | _ => fun _ _ => 0

/-- Gram–Schmidt orientation from d−1 independent inputs; ignores y in d=2. -/
def gramRot (x y : V d) : End d :=
  let e := unitDir x
  mkFrame e (unitDir (y - ⟪e, y⟫ • e))

end

/-!
## Spinor convention

To work globally with frame and positive angular momentum modulus `I`,
we sometimes use the standard double cover: conjugation by a nonzero
quaternion. We put it in Darboux coordinates, so spin and orientation can
enter symplectic calculations as ordinary Cartesian variables. Both lifts
are used interchangeably for reading the frame.

In the plane we take the complex subalgebra spanned by 1 and k; this
represents the case of **positive** angular momentum (as in space, `J`
always has modulus `I`). Reflect the whole picture for negative.
-/

/-- Coordinates for frame and angular momentum modulus `I`, canonical
position-momentum order. -/
abbrev Spinor (d : ℕ) := V (d - 1) × V (d - 1)

namespace FastSpinorHom

-- As in OAI.MathematicalPhysics.NewtonianGravity.FastHom, cache the instance arguments of CLMs which are
-- themselves arguments of CLMs (to speed up later coercions to functions).
scoped instance (priority := 1001) : TopologicalSpace (Spinor d →L[ℝ] Spinor d) := inferInstance
scoped instance (priority := 1001) : AddCommMonoid (Spinor d →L[ℝ] Spinor d) := inferInstance
scoped instance (priority := 1001) : Module ℝ (Spinor d →L[ℝ] Spinor d) := inferInstance
scoped instance (priority := 1001) : TopologicalSpace (Spinor d →L[ℝ] ℝ) := inferInstance
scoped instance (priority := 1001) : AddCommMonoid (Spinor d →L[ℝ] ℝ) := inferInstance
scoped instance (priority := 1001) : Module ℝ (Spinor d →L[ℝ] ℝ) := inferInstance

end FastSpinorHom

open scoped FastSpinorHom

namespace Spinor

/-- Euclidean inner product (note the product norm is not Euclidean). -/
def dot : Spinor d →L[ℝ] Spinor d →L[ℝ] ℝ :=
  (innerSL ℝ).bilinearComp (fst ..) (fst ..) +
  (innerSL ℝ).bilinearComp (snd ..) (snd ..)

/-- Angular momentum modulus. -/
def I (w : Spinor d) : ℝ := dot w w / 4

/-- Complex structure (q,p) ↦ (p,-q). -/
def halfTurnGen : Spinor d →L[ℝ] Spinor d := (snd ..).prod (-fst ..)

/-- Change meridian by angle θ; Hamiltonian flow of I for time θ. -/
def yaw (θ : ℝ) : Spinor d →L[ℝ] Spinor d :=
  Real.cos (θ / 2) • 1 + Real.sin (θ / 2) • halfTurnGen

open scoped Quaternion

/-- Package spinor as quaternion; image is the complex plane 1,k
in the planar case; isomorphism in the spatial case. -/
def quat : Spinor d →L[ℝ] ℍ := LinearMap.toContinuousLinearMap {
  toFun w := ⟨⟪axis _ 0, w.1⟫, ⟪axis _ 1, w.1⟫, ⟪axis _ 1, w.2⟫, ⟪-axis _ 0, w.2⟫⟩
  map_add' := by intros; ext <;> simp [inner_add_right]
  map_smul' := by intros; ext <;> simp [real_inner_smul_right]
}

/-- Left inverse to quat in plane or space. -/
def ofQuat (d : ℕ) : ℍ →L[ℝ] Spinor d := LinearMap.toContinuousLinearMap {
  toFun x := (x.re • axis _ 0 + x.imI • axis _ 1, x.imJ • axis _ 1 + x.imK • (-axis _ 0))
  map_add' := by
    intro x y
    simp only [Quaternion.re_add, Quaternion.imI_add, Quaternion.imJ_add,
      Quaternion.imK_add, add_smul]
    exact Prod.ext (add_add_add_comm ..) (add_add_add_comm ..)
  map_smul' := by intros; simp [smul_add, smul_smul]
}

def one (d : ℕ) : Spinor d := ofQuat d 1

/-- Quaternion multiplication of spinors. -/
def mul : Spinor d →L[ℝ] Spinor d →L[ℝ] Spinor d :=
  (compL ℝ _ _ _ (ofQuat d)).comp ((ContinuousLinearMap.mul ℝ ℍ).bilinearComp quat quat)

/-- Cartesian vector as a pure imaginary quaternion. -/
def cart : V d →L[ℝ] ℍ := LinearMap.toContinuousLinearMap {
  toFun x := ⟨0, ⟪axis _ 0, x⟫, ⟪axis _ 1, x⟫, ⟪axis _ 2, x⟫⟩
  map_add' := by intros; ext <;> simp [inner_add_right]
  map_smul' := by intros; ext <;> simp [real_inner_smul_right]
}

def ofCart (d : ℕ) : ℍ →L[ℝ] V d := LinearMap.toContinuousLinearMap {
  toFun x := x.imI • axis _ 0 + x.imJ • axis _ 1 + x.imK • axis _ 2
  map_add' := by
    intro x y
    simp only [Quaternion.imI_add, Quaternion.imJ_add, Quaternion.imK_add, add_smul]
    rw [add_add_add_comm (x.imI • _), add_add_add_comm]
  map_smul' := by intros; simp [smul_add, smul_smul]
}

/-- Frame read off from spinor (`w ≠ 0`). -/
def frame (w : Spinor d) : V d →L[ℝ] V d :=
  let m := ContinuousLinearMap.mul ℝ ℍ
  (ofCart d).comp ((m.flip (quat w)⁻¹).comp ((m (quat w)).comp cart))

/-- Spin pole. -/
def pole (w : Spinor d) : Biv d := wedgeMap w.frame (north d)

/-- Angular momentum. -/
def J (w : Spinor d) : Biv d := w.I • w.pole

/-- Angular bivector as pure imaginary quaternion. -/
def imagQuat : Biv d →L[ℝ] ℍ := match d with
  | 2 => (EuclideanSpace.proj 0).smulRight ⟨0, 0, 0, 1⟩
  | 3 => @cart 3
  | _ => 0

/-- Pure imaginary spinor. -/
def imag : Biv d →L[ℝ] Spinor d := (ofQuat d).comp imagQuat

/-- Shortest rotation from unit x to unit y (non-antipodal), lifted to unit spinor. -/
def shortest (x y : V d) : Spinor d :=
  let c := 1 + ⟪x, y⟫
  (Real.sqrt (2 * c))⁻¹ • (c • one d + imag (wedge x y))

/-- Meridian based at north. -/
def meridian : Biv d → Spinor d := match d with
  | 3 => @shortest 3 (north 3)
  | _ => fun _ => one _

/-- Cayley chart lift to unit spinor with positive real part. -/
def cayley (a : Biv d) : Spinor d :=
  (Real.sqrt (1 + ‖a‖ ^ 2))⁻¹ • (one d + imag a)

/-- Read spinor for frame R and positive action j, based at a nonzero spinor.
Use when relative frame is in the Cayley chart. -/
def read (w₀ : Spinor d) (R : End d) (j : ℝ) : Spinor d :=
  Real.sqrt (j / w₀.I) • mul (cayley (cayleyInv (R * vadj w₀.frame))) w₀

end Spinor
end OAI.MathematicalPhysics.NewtonianGravity
