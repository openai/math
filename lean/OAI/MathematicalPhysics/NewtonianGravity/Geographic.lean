module

public import OAI.MathematicalPhysics.NewtonianGravity.Frames
public import OAI.MathematicalPhysics.NewtonianGravity.Center
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

@[expose] public section
noncomputable section
namespace OAI.MathematicalPhysics.NewtonianGravity

open scoped RealInnerProductSpace
open ContinuousLinearMap
variable {d : ℕ}

namespace Center

/-! ## Center operations -/

def pair1 (d : ℕ) : Center d →L[ℝ] Pair := match d with
  | 2 => .id ℝ _
  | 3 => fst ℝ Pair Pair
  | _ => 0

def pair2 (d : ℕ) : Center d →L[ℝ] Pair := match d with
  | 3 => snd ℝ Pair Pair
  | _ => 0

def pack (d : ℕ) : Pair × Pair →L[ℝ] Center d := match d with
  | 2 => fst ℝ Pair Pair
  | 3 => .id ℝ _
  | _ => 0

def area (d : ℕ) (c : Center d) : ℝ :=
  (pair1 d c).1 * (pair2 d c).2 - (pair2 d c).1 * (pair1 d c).2

/-- Negate north pair, corresponding to reflection in equator. -/
def equator (d : ℕ) : Center d →L[ℝ] Center d := match d with
  | 3 => (fst ℝ Pair Pair).prod (-snd ℝ Pair Pair)
  | _ => .id ℝ _

/-- Negate east pair, corresponding to reflection in meridian. -/
def meridian (d : ℕ) : Center d →L[ℝ] Center d := match d with
  | 2 => -.id ℝ _
  | 3 => (-fst ℝ Pair Pair).prod (snd ℝ Pair Pair)
  | _ => .id ℝ _

/-- Reverse momenta. -/
def rev (d : ℕ) : Center d →L[ℝ] Center d :=
  let f := (fst ℝ ℝ ℝ).prod (-snd ℝ ℝ ℝ)
  match d with
  | 2 => f
  | 3 => f.prodMap f
  | _ => .id ℝ _

/-- Include planar pair in spatial center. -/
def incl : Center 2 →L[ℝ] Center 3 := (ContinuousLinearMap.id ℝ Pair).prod 0

end Center

namespace Geographic

/-! ## Rays -/

abbrev Ray (d : ℕ) := V d × V d

def IsRay (x : Ray d) : Prop := ‖x.1‖ = 1 ∧ ⟪x.1, x.2⟫ = 0

abbrev Rays (d : ℕ) := Ray d × Ray d

def IsRays (x : Rays d) : Prop := IsRay x.1 ∧ IsRay x.2

def totalJ (x : Rays d) : Biv d := wedge x.1.1 x.1.2 + wedge x.2.1 x.2.2

def rotate (R : V d →L[ℝ] V d) : Rays d →L[ℝ] Rays d :=
  (R.prodMap R).prodMap (R.prodMap R)

variable {d' : ℕ}

/-- Linear map on both entries. -/
def mapRay (f : V d →L[ℝ] V d') : Ray d →L[ℝ] Ray d' :=
  f.prodMap f

/-- Map on both rays; agrees with `rotate` when dimensions match. -/
def mapRays (f : V d →L[ℝ] V d') : Rays d →L[ℝ] Rays d' :=
  (mapRay f).prodMap (mapRay f)

/-- Scale momenta. -/
def scaleRay (d : ℕ) (a : ℝ) : Ray d →L[ℝ] Ray d :=
  (ContinuousLinearMap.id ℝ (V d)).prodMap (a • ContinuousLinearMap.id ℝ (V d))

def scaleRays (d : ℕ) (a : ℝ) : Rays d →L[ℝ] Rays d :=
  (scaleRay d a).prodMap (scaleRay d a)

/-- Reverse momenta. -/
def revRay (d : ℕ) : Ray d →L[ℝ] Ray d :=
  (ContinuousLinearMap.id ℝ (V d)).prodMap (-ContinuousLinearMap.id ℝ (V d))

def revRays (d : ℕ) : Rays d →L[ℝ] Rays d :=
  (revRay d).prodMap (revRay d)

lemma mapRay_apply (f : V d →L[ℝ] V d') (x : Ray d) :
    mapRay f x = (f x.1, f x.2) := rfl

lemma mapRays_apply (f : V d →L[ℝ] V d') (x : Rays d) :
    mapRays f x = (mapRay f x.1, mapRay f x.2) := rfl

lemma rotate_eq_mapRays (R : V d →L[ℝ] V d) : rotate R = mapRays R := rfl

lemma rotate_apply (R : V d →L[ℝ] V d) (x : Rays d) :
    rotate R x = (mapRay R x.1, mapRay R x.2) := rfl

lemma scaleRay_apply (a : ℝ) (x : Ray d) : scaleRay d a x = (x.1, a • x.2) := rfl
lemma scaleRays_apply (a : ℝ) (x : Rays d) :
    scaleRays d a x = (scaleRay d a x.1, scaleRay d a x.2) := rfl

lemma revRay_apply (x : Ray d) : revRay d x = (x.1, -x.2) := rfl
lemma revRays_apply (x : Rays d) : revRays d x = (revRay d x.1, revRay d x.2) := rfl

/-! ## Stereographic coordinates -/

def stereoDen (q : V d) : ℝ := 1 + ‖q‖ ^ 2 / 4

/-- Inverse stereographic projection, centered at first axis. -/
def stereoDir (d : ℕ) (q : V (d - 1)) : V d :=
  (stereoDen q)⁻¹ • ((2 : ℝ) • axis d 0 + tailIncl d q) - axis d 0

def stereoQ (x : V d) : V (d - 1) :=
  (2 / (1 + ⟪axis d 0, x⟫)) • adjoint (tailIncl d) x

def stereo (c : Center d) : Ray d :=
  let q := Center.qq d c
  let p := Center.pp d c
  let n := stereoDir d q
  (n, stereoDen q • (tailIncl d p - (⟪q, p⟫ / 2) • (n + axis d 0)))

def stereoInv (x : Ray d) : Center d :=
  let q := stereoQ x.1
  (Center.toQP d).symm (q, (stereoDen q)⁻¹ •
    (adjoint (tailIncl d) x.2 - (⟪x.2, axis d 0⟫ / 2) • q))

/-! ## Geographic coordinates -/

/-- Pole in axial (first-coordinate) direction. Zero in plane. -/
def front (d : ℕ) := wedge (axis d 1) (axis d 2)

/-- Pole in east tangent direction (at longitude zero). Zero in plane. -/
def east (d : ℕ) := wedge (axis d 2) (axis d 0)

/-- Frame for given longitude and latitude, columns are ray direction, east,
and (in space) geographic north. -/
def frame (d : ℕ) (θ lat : ℝ) : V d →L[ℝ] V d :=
  azimuth d θ * turn (east d) (-lat)

def attFrame (s : Center d) : V d →L[ℝ] V d :=
  frame d (Center.pair1 d s).1 (Center.pair2 d s).1

/-- Total angular momentum in the geographic frame, given axial momentum u.
In plane u should be 0. In space latitude should avoid cos zero. -/
def attBodyJ (s : Center d) (u : ℝ) : Biv d :=
  let j := (Center.pair1 d s).2
  let lat := (Center.pair2 d s).1
  let l := (Center.pair2 d s).2
  u • front d - l • east d + ((j - Real.sin lat * u) / Real.cos lat) • north d

def attJ (s : Center d) (u : ℝ) : Biv d :=
  wedgeMap (attFrame s) (attBodyJ s u)

/-- Canonical geographic chart. -/
def full (s c : Center d) : Rays d :=
  let y := stereo c
  let X := axis d 0
  let J := attBodyJ s (Center.area d c)
  rotate (attFrame s) ((X, spin (J - wedge y.1 y.2) X), y)

/-- Latitude solution at vertical angular momentum, with prescribed axial u.
In plane u should be 0. In space require `|u| < |j|`. -/
def reducedAtt (d : ℕ) (θ j u : ℝ) : Center d :=
  Center.pack d ((θ, j), (Real.arcsin (u / j), 0))

def reduced (θ j : ℝ) (c : Center d) : Rays d :=
  full (reducedAtt d θ j (Center.area d c)) c

def lift (w : Spinor d) (c : Center d) : Rays d :=
  rotate w.frame (reduced 0 w.I c)

def FullOK (s : Center d) : Prop := |(Center.pair2 d s).1| < Real.pi / 2

def ReducedOK (j : ℝ) (c : Center d) : Prop :=
  d = 3 → |Center.area d c| < |j|

def LiftOK (w : Spinor d) (c : Center d) : Prop :=
  w ≠ 0 ∧ ReducedOK w.I c

def GeoOK (x : Rays d) : Prop :=
  IsRays x ∧ spin (north d) x.1.1 ≠ 0 ∧ 1 + ⟪x.1.1, x.2.1⟫ ≠ 0

/-! ## Readings and inverse formulas -/

/-- Latitude from a unit direction. -/
def latitude (n : V d) : ℝ := Real.arcsin ⟪axis d 2, n⟫

/-- Local longitude (within π/2 of θ₀). -/
def longitude (θ₀ : ℝ) (n : V d) : ℝ :=
  let v := azimuth d (-θ₀) n
  θ₀ + Real.arctan (⟪axis d 1, v⟫ / ⟪axis d 0, v⟫)

def LongitudeOK (θ₀ : ℝ) (n : V d) : Prop :=
  0 < ⟪axis d 0, azimuth d (-θ₀) n⟫

def readAtt (θ₀ : ℝ) (n : V d) (J : Biv d) : Center d :=
  let lat := latitude n
  let θ := longitude θ₀ n
  Center.pack d ((θ, ⟪J, north d⟫), (lat, -⟪J, wedgeMap (frame d θ lat) (east d)⟫))

def fullInv (θ₀ : ℝ) (x : Rays d) : Center d × Center d :=
  let s := readAtt θ₀ x.1.1 (totalJ x)
  (s, stereoInv (rotate (adjoint (attFrame s)) x).2)

/-- Geographic frame at a nonpolar unit vector n. -/
def geoFrame (n : V d) : V d →L[ℝ] V d :=
  mkFrame n (unitDir (spin (north d) n))

/-- Read relative center from first ray direction and second ray data,
without longitude. -/
def readZ (n : V d) (y : Ray d) : Center d :=
  let A := vadj (geoFrame n)
  stereoInv (A y.1, A y.2)

/-- Frame with pole along angular momentum (which must be positive in plane)
and meridian containing n. -/
def readFrame (n : V d) (j : Biv d) : V d →L[ℝ] V d :=
  let e := unitDir (spin j n)
  mkFrame (-spin (unitDir j) e) e

def liftInv (w₀ : Spinor d) (x : Rays d) : Spinor d × Center d :=
  let R := readFrame x.1.1 (totalJ x)
  let y := rotate (vadj R) x
  (Spinor.read w₀ R ‖totalJ x‖, readZ y.1.1 y.2)

end Geographic
end OAI.MathematicalPhysics.NewtonianGravity
