module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonKVec
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Kerr.ExteriorEllKerr

/-!
# Axial and Kerr conventions over the zoom field

See `Axial` and `Kerr` for interpretation.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc
open scoped Matrix

variable [Zoom]

def ZoomCalc.K.arctan (x : K) : K :=
  K.of (Real.arctan (rep x))

namespace AxK

open ZoomCalc.K (sin cos)

def srad (p : KV 4) : K :=
  K.sqrt (ksp p ⬝ᵥ ksp p)

/-- Unit spatial direction. -/
def sdir (p : KV 4) : KV 3 :=
  (srad p)⁻¹ • ksp p

def cylrad (p : KV 4) : K := K.sqrt (p 1 ^ 2 + p 2 ^ 2)

def dt : KV 4 := vec4 1 0 0 0

def dr (p : KV 4) : KV 4 :=
  ktx 0 ((srad p)⁻¹ • ksp p)

def axis (p : KV 4) : KV 4 := vec4 0 (-p 2) (p 1) 0

def shiftT (t : K) (p : KV 4) : KV 4 :=
  ktx (p 0 + t) (ksp p)

def rot (z : K) (p : KV 4) : KV 4 :=
  vec4 (p 0) (cos z * p 1 - sin z * p 2) (sin z * p 1 + cos z * p 2) (p 3)

def rotM (z : K) : KMat 4 4 :=
  rows4
    (vec4 1 0 0 0)
    (vec4 0 (cos z) (-sin z) 0)
    (vec4 0 (sin z) (cos z) 0)
    (vec4 0 0 0 1)

def rev (p : KV 4) : KV 4 :=
  vec4 (-p 0) (p 1) (-p 2) (-p 3)

def revM : KMat 4 4 :=
  Matrix.diagonal (vec4 (-1) 1 (-1) (-1))

def shiftZ (z : K) (q : KV 4) : KV 4 :=
  vec4 (q 0) (q 1 + z) (q 2) (q 3)

def unit (z y : K) : KV 3 :=
  vec3 (cos y * cos z) (cos y * sin z) (sin y)

def polar (q : KV 4) : KV 4 :=
  ktx (q 0) (q 2 • unit (q 1) (q 3))

def polarDom : Set (KV 4) :=
  {q | 0 < q 2 ∧ |q 3| < K.pi / 2}

def latitude (p : KV 4) : K :=
  K.arctan (p 3 / cylrad p)

def longitude (z : K) (p : KV 4) : K :=
  z + K.arctan (rot (-z) p 2 / rot (-z) p 1)

def polarInv (z : K) (p : KV 4) : KV 4 :=
  vec4 (p 0) (longitude z p) (srad p) (latitude p)

def polarPatch (z : K) : Set (KV 4) :=
  {q | q ∈ polarDom ∧ |q 1 - z| < K.pi / 2}

def polarTarget (z : K) : Set (KV 4) :=
  {p | 0 < rot (-z) p 1}

def polarRev (q : KV 4) : KV 4 :=
  vec4 (-q 0) (-q 1) (q 2) (-q 3)

def polarJac (q : KV 4) : KMat 4 4 :=
  let z := q 1
  let r := q 2
  let y := q 3
  rows4
    (vec4 1 0 0 0)
    (vec4 0 (-r * cos y * sin z) (cos y * cos z) (-r * sin y * cos z))
    (vec4 0 (r * cos y * cos z) (cos y * sin z) (-r * sin y * sin z))
    (vec4 0 0 (sin y) (r * cos y))

def StationaryAt {α : Type*} (f : KV 4 → α) (p : KV 4) : Prop :=
  ∀ t, f (shiftT t p) = f p

structure ToricAt (g : KV 4 → KMat 4 4) (p : KV 4) : Prop where
  time : StationaryAt g p
  axial : ∀ z, g (rot z p) = rotM z * g p * (rotM z)ᵀ

def ReversibleAt (g : KV 4 → KMat 4 4) (p : KV 4) : Prop :=
  g (rev p) = revM * g p * revM

/-- Spatial inversion. -/
def parity (p : KV 4) : KV 4 := ktx (p 0) (-ksp p)

def parityM : KMat 4 4 := -keta 4

def EvenAt (g : KV 4 → KMat 4 4) (p : KV 4) : Prop :=
  g (parity p) = parityM * g p * parityM

end AxK

namespace KerrK

open AxK

def rplus (a : K) : K := 1 + K.sqrt (1 - a ^ 2)
def rminus (a : K) : K := 1 - K.sqrt (1 - a ^ 2)

def delta (a r : K) : K := r ^ 2 - 2 * r + a ^ 2

def horizVel (a : K) : K := a / (rplus a ^ 2 + a ^ 2)

def kappa (a : K) : K := K.sqrt (1 - a ^ 2) / (rplus a ^ 2 + a ^ 2)

def sigma (a : K) (p : KV 4) : K :=
  srad p ^ 2 + a ^ 2 * (p 3 / srad p) ^ 2

def square (v : KV 4) : KMat 4 4 := Matrix.vecMulVec v v

def unitAngular (p : KV 4) : KMat 4 4 :=
  (srad p ^ 2)⁻¹ • (1 - square dt - square (dr p))

def axialForm (p : KV 4) : KV 4 :=
  (srad p ^ 2)⁻¹ • axis p

def gamma (a : K) (p : KV 4) : KV 4 :=
  dt - a • axialForm p

def adjust (a : K) (p : KV 4) : KMat 4 4 :=
  1 - (a / sigma a p) • Matrix.vecMulVec (axis p) (gamma a p)

def bl (a : K) (p : KV 4) : KMat 4 4 :=
  let d := delta a (srad p)
  let s := sigma a p
  (s / d) • square (dr p) -
    (d / s) • square (gamma a p) +
    s • ((adjust a p)ᵀ * unitAngular p * adjust a p)

/-! ### Polar formulas for convenient use -/

def sigmaPolar (a r y : K) : K := r ^ 2 + a ^ 2 * K.sin y ^ 2

def polarMatrix (tt tz zz rr yy : K) : KMat 4 4 :=
  rows4
    (vec4 tt tz 0 0)
    (vec4 tz zz 0 0)
    (vec4 0 0 rr 0)
    (vec4 0 0 0 yy)

def polarBL (a : K) (q : KV 4) : KMat 4 4 :=
  let r := q 2
  let y := q 3
  let c := K.cos y ^ 2
  let s := sigmaPolar a r y
  let d := delta a r
  polarMatrix
    (-1 + 2 * r / s)
    (-(2 * r / s) * a * c)
    ((r ^ 2 + a ^ 2 + 2 * r / s * a ^ 2 * c) * c)
    (s / d)
    s

def polarInvBL (a : K) (q : KV 4) : KMat 4 4 :=
  let r := q 2
  let y := q 3
  let c := K.cos y ^ 2
  let s := sigmaPolar a r y
  let d := delta a r
  polarMatrix
    (-(r ^ 2 + a ^ 2 + 2 * r / s * a ^ 2 * c) / d)
    (-(2 * r / s) * a / d)
    ((1 - 2 * r / s) / (d * c))
    (d / s)
    s⁻¹

end KerrK

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
