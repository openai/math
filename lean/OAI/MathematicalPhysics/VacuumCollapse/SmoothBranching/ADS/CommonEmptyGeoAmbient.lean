module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Collar.CommonEmptyGeoCollar

/-!
# Ambient formulas in disk coordinates

Definitions for curvature computations on the empty model, both over the reals
and in the zoom calculus (ADS; in particular `qecho`). Signature mostly plus.
We use the compact stereographic metric `Collar.g`, defining function `Collar.z`.

* ESU frame formulas in these coordinates.
* Physical immersion `X=n/z` in the hyperboloid model (ambient dimension 5).
  We use the rescaled frame `e=z dX`. Both `X` and `e` are singular at the wall;
  `n` and `dn` are smooth through it.
* Six-dimensional variant: cone model of the conformal compactification.
  Position vector is (n,z); all formulas smooth through wall.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Matrix

namespace Cal

/-- Data for the time circle. -/
class Circle (F : Type) where
  cos : F → F
  sin : F → F

open Circle

class CircleLaw (F : Type) [Field F] [Spots F F] [Circle F] : Prop where
  cos_add (x y : F) : cos (x+y) = cos x * cos y - sin x * sin y
  sin_add (x y : F) : sin (x+y) = sin x * cos y + cos x * sin y
  sin_sq_add_cos_sq (x : F) : sin x ^ 2 + cos x ^ 2 = 1

  nice_cos (x : Unit → F) : nice (fun y => cos (y ())) x
  nice_sin (x : Unit → F) : nice (fun y => sin (y ())) x
  D_cos (x : Unit → F) : D () (fun y => cos (y ())) x = -sin (x ())
  D_sin (x : Unit → F) : D () (fun y => sin (y ())) x = cos (x ())

end Cal

namespace Hyp

open Collar Cal.Circle

abbrev V5 (F : Type*) := Fin 5 → F
abbrev M5 (F : Type*) := Matrix (Fin 5) (Fin 5) F
abbrev V6 (F : Type*) := Fin 6 → F
abbrev M6 (F : Type*) := Matrix (Fin 6) (Fin 6) F

section Algebra

variable {F : Type*}

def pair (s t : F) (u : V3 F) : V5 F := Fin.cons s (put t u)

def last (w : V5 F) (c : F) : V6 F := Fin.snoc w c

variable [CommRing F]

def η4 : M4 F := Matrix.diagonal (put (-1) 1)
def eta : M5 F := Matrix.diagonal (pair (-1) (-1) 1)
def η6 : M6 F := Matrix.diagonal (last (pair (-1) (-1) 1) 1)

def dot (a b : V5 F) : F := a ⬝ᵥ eta *ᵥ b
def dot6 (a b : V6 F) : F := a ⬝ᵥ η6 *ᵥ b

end Algebra

variable {F : Type} [Field F]

/-! ### Stereographic chart and right frame -/

/-- Spatial part of unit quaternion. Real part is `z`. -/
def spatial (x : V4 F) : V3 F := factor (tail x) • tail x

def crossMat (u : V3 F) : M3 F :=
  Matrix.of fun i j => spin u (Pi.single j 1) i

/-- Spatial orthogonal part of coframe. -/
def axes (x : V4 F) : M3 F :=
  z x • (1 : M3 F) + factor (tail x) • (nn (tail x) + crossMat (tail x))

/-- Canonical coframe (time first, then right-invariant on 3-sphere). -/
def coframe (x : V4 F) : M4 F := border (factor (tail x) • axes x)
def frame (x : V4 F) : M4 F := border ((factor (tail x))⁻¹ • (axes x)ᵀ)

/-- Physical background metric. -/
def G (x : V4 F) : M4 F := (z x ^ 2)⁻¹ • g x

/-- Covector dz. -/
def v (x : V4 F) : V4 F :=
  put 0 ((-(factor (tail x) ^ 2)) • tail x)

/-- Vector dual of dz for compact metric. -/
def vsharp (x : V4 F) : V4 F := put 0 (-tail x)

/-- Time translation plus orthogonal transformation. -/
def transform (τ : F) (R : M3 F) (x : V4 F) : V4 F :=
  put (x 0 + τ) (R *ᵥ tail x)

/-- Derivative of `transform` in frames. -/
def frameRot (R : M3 F) (x : V4 F) : M4 F :=
  coframe (transform 0 R x) * border R * frame x

variable [Cal.Circle F]

/-! ### Hyperboloid -/

def n (x : V4 F) : V5 F := pair (cos (x 0)) (sin (x 0)) (spatial x)

def dn (x : V4 F) : Matrix (Fin 5) (Fin 4) F :=
  Matrix.of fun a i =>
    let b : V4 F := Pi.single i 1
    pair (-sin (x 0) * b 0) (cos (x 0) * b 0)
      (factor (tail x) • tail b + v x i • tail x) a

def X (x : V4 F) : V5 F := (z x)⁻¹ • n x

def e (x : V4 F) : Matrix (Fin 5) (Fin 4) F :=
  dn x - Matrix.vecMulVec (X x) (v x)

def eUp (x : V4 F) : Matrix (Fin 5) (Fin 4) F := e x * (g x)⁻¹

/-- Unscaled dX. -/
def ee (x : V4 F) : Matrix (Fin 5) (Fin 4) F := (z x)⁻¹ • e x

/-- X + e·vsharp simplifies to this. -/
def m (x : V4 F) : V5 F := z x • pair (cos (x 0)) (sin (x 0)) 0

def rot (τ : F) (R : M3 F) : M5 F :=
  Matrix.of <| pair
    (pair (cos τ) (-sin τ) 0)
    (pair (sin τ) (cos τ) 0)
    (fun i => pair 0 0 (R i))

/-! ### Cone -/

def n6 (x : V4 F) : V6 F := last (n x) (z x)
def e6 (x : V4 F) : Matrix (Fin 6) (Fin 4) F := Matrix.of (last (dn x) (v x))
def m6 (x : V4 F) : V6 F := last (pair (-cos (x 0)) (-sin (x 0)) 0) 0

def rot6 (τ : F) (R : M3 F) : M6 F :=
  Matrix.of <| last
    (fun i => last (rot τ R i) 0)
    (last 0 1)

end Hyp

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
