module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Spot.Spot
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Cal.Time

/-!
# Twist, Weyl and spin identities for a metric with two commuting symmetries

Coordinate order t,z,p,s, with t and z along the orbits of the symmetries.
Use (p,s) as coordinates on the "base", whether or not the orthogonal
distribution is integrable. Identities stated locally.

Both for the exterior calculus and the ordinary smooth calculus.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell

set_option autoImplicit false

@[expose] public section
noncomputable section

open Filter Cal EE.Spot
open scoped Matrix

namespace Orbit

abbrev Pt (F : Type) := Fin 4 → F
abbrev Two (F : Type) := Fin 2 → F
abbrev BlockMat (F : Type) := Matrix (Fin 2) (Fin 2) F
abbrev Ten (F : Type) := Matrix (Fin 4) (Fin 4) F
abbrev MetricField (F : Type) := Pt F → Ten F
abbrev DuoField (F : Type) := Fin 2 → Pt F → Pt F

def fib (i : Fin 2) : Fin 4 := Fin.castAdd 2 i
def bas (i : Fin 2) : Fin 4 := Fin.natAdd 2 i

variable {F : Type} [Field F] [Algebra ℚ F] [LinearOrder F] [IsStrictOrderedRing F]
  [Streets F] [Spots F F]

/-- Fiber metric block. -/
def gram (m : Ten F) : BlockMat F := m.submatrix fib fib

def mixed (m : Ten F) : BlockMat F := m.submatrix fib bas

/-- Base connection form, valued in vertical vectors. -/
def slide (m : Ten F) : BlockMat F := (gram m)⁻¹ * mixed m

/-- Vertical component of a vector. -/
def component (m : Ten F) (X : Pt F) : Two F :=
  (X ∘ fib) + slide m *ᵥ (X ∘ bas)

/-- Metric on the base. -/
def base (m : Ten F) : BlockMat F :=
  m.submatrix bas bas - (mixed m)ᵀ * slide m

/-- Positive fiber area. -/
def area (m : Ten F) : F := rt (gram m).det

/-- Positive base volume. -/
def measureB (m : Ten F) : F := rt (base m).det

/-- Fiber shape (negative unit determinant). -/
def shape (m : Ten F) : BlockMat F := (area m)⁻¹ • gram m

def generators : DuoField F :=
  fun a _ => Pi.single (fib a) 1

structure Adapted (g : MetricField F) (x : Pt F) : Prop extends IsMetricAt g x where
  stationary : ∀ᶠ y in hood x, ∀ i, dm g y (fib i) = 0

/-- Adapted and the fiber and base have respectively Lorentzian and
Riemannian signature. -/
structure Placed (g : MetricField F) (x : Pt F) : Prop extends Adapted g x where
  gram_neg : (gram (g x)).det < 0
  base_pos : 0 < (base (g x)).det
  ss : 0 < base (g x) 1 1

def jacForm (g : MetricField F) (X : Pt F → Pt F) (x : Pt F) : Ten F :=
  (Jac (fun y => g y *ᵥ X y) x)ᵀ

def detRows (a b c d : Pt F) : F :=
  (Matrix.of fun i =>
    bif i.val == 0 then a else bif i.val == 1 then b else bif i.val == 2 then c else d).det

/-- Pair of twists: contract the Hodge dual of the exterior derivatives
of the two lowered fields with the original fields. -/
def twist (g : MetricField F) (X : DuoField F) (x : Pt F) : Two F := fun a =>
  vol g x * ∑ i, ∑ j,
    detRows (X 0 x) (X 1 x) (Pi.single i 1) (Pi.single j 1) *
    ((g x)⁻¹ * jacForm g (X a) x * (g x)⁻¹) i j

/-- Connection form is closed at x. -/
def Circular (g : MetricField F) (x : Pt F) : Prop :=
  ∀ a, D 2 (fun y => slide (g y) a 1) x = D 3 (fun y => slide (g y) a 0) x

/-! ### Some base operations -/

def db (f : Pt F → F) (x : Pt F) : Two F := fun i => D (bas i) f x

def curl (u : Pt F → Two F) (x : Pt F) : F :=
  D 2 (fun y => u y 1) x - D 3 (fun y => u y 0) x

/-- Star on base 1-forms for orientation dp ∧ ds. -/
def rotate (m : Ten F) (u : Two F) : Two F :=
  let v := (base m)⁻¹ *ᵥ u
  fun i => measureB m * (bif i.val == 0 then -v 1 else v 0)

def dArea (g : MetricField F) (x : Pt F) : Two F := db (area ∘ g) x

def gradArea (g : MetricField F) (x : Pt F) : Two F :=
  (base (g x))⁻¹ *ᵥ dArea g x

def square (g : MetricField F) (x : Pt F) : F :=
  dArea g x ⬝ᵥ gradArea g x

/-- Logarithmic derivative of area. -/
def rate (g : MetricField F) (x : Pt F) : Two F :=
  (area (g x))⁻¹ • dArea g x

def diff (f : Pt F → BlockMat F) (x : Pt F) (i : Fin 2) : BlockMat F :=
  Matrix.of fun a b => D (bas i) (fun y => f y a b) x

/-- Gram current. -/
def current (g : MetricField F) (x : Pt F) (i : Fin 2) : BlockMat F :=
  (gram (g x))⁻¹ * diff (gram ∘ g) x i

/-- Trace-free current. -/
def shapeCurrent (g : MetricField F) (x : Pt F) (i : Fin 2) : BlockMat F :=
  (shape (g x))⁻¹ * diff (shape ∘ g) x i

def shapeStress (g : MetricField F) (x : Pt F) : BlockMat F :=
  Matrix.of fun i j => (shapeCurrent g x i * shapeCurrent g x j).trace

/-! ### Spin -/

def speed (m : Ten F) : F := rt (base m 1 1)

def lapse (m : Ten F) : F := measureB m / speed m

def tangent (m : Ten F) : Two F := Pi.single 1 (speed m)⁻¹

def normal (m : Ten F) : Two F :=
  fun i => -(lapse m * (base m)⁻¹ i 0)

def normalDerivative (g : MetricField F) (x : Pt F) : BlockMat F :=
  ∑ i, normal (g x) i • diff (gram ∘ g) x i

def gamma (g : MetricField F) (x : Pt F) : Fin 2 → Fin 2 → Fin 2 → F :=
  EE.christ (base (g x))⁻¹ (diff (base ∘ g) x)

/-- Connection form: pairing the base-covariant derivative of normal with tangent. -/
def angle (g : MetricField F) (x : Pt F) : Two F :=
  fun i => lapse (g x) * gamma g x 0 i 1 / speed (g x)

def spin (g : MetricField F) (x : Pt F) : Two F :=
  -angle g x - (2 : F)⁻¹ • rotate (g x) (rate g x)

def pressure (g : MetricField F) (x : Pt F) : BlockMat F :=
  Matrix.of fun i j =>
    (current g x i * current g x j).trace / 8 - rate g x i * rate g x j

/-! ### Vacuum consequences -/

/-- Isothermal coordinates using area. -/
def WeylCoords (m : Ten F) (x : Pt F) : Prop :=
  area m = x 2 ∧ base m = base m 0 0 • (1 : BlockMat F)

/-- Matrix equation ΔQ + (1/W) ∂W Q = ∇Q · Q⁻¹ ∇Q, and first
derivatives of the base conformal factor. -/
structure WeylEquation (g : MetricField F) (x : Pt F) : Prop where
  shape_eq :
    (∑ i, diff (fun y => diff (shape ∘ g) y i) x i) +
      (x 2)⁻¹ • diff (shape ∘ g) x 0 =
    ∑ i, diff (shape ∘ g) x i * shapeCurrent g x i
  conformal₂ :
    D 2 (fun y => base (g y) 0 0) x / (2 * base (g x) 0 0) =
      -1 / (4 * x 2) + x 2 / 8 * (shapeStress g x 0 0 - shapeStress g x 1 1)
  conformal₃ :
    D 3 (fun y => base (g y) 0 0) x / (2 * base (g x) 0 0) =
      x 2 / 4 * shapeStress g x 0 1

structure VacuumFacts (g : MetricField F) (x : Pt F) : Prop where
  harmonic : curl (fun y => rotate (g y) (dArea g y)) x = 0
  dSquare (i) :
    db (square g) x i = rate g x i * square g x / 2 -
      area (g x) / 2 * (shapeStress g x *ᵥ gradArea g x) i +
      area (g x) / 4 * dArea g x i * ((base (g x))⁻¹ * shapeStress g x).trace
  weyl : (∀ᶠ y in hood x, WeylCoords (g y) y) → WeylEquation g x
  spin_eq :
    curl (spin g) x = - measureB (g x) * ((base (g x))⁻¹ * pressure g x).trace

structure Facts (g : MetricField F) (x : Pt F) : Prop where
  twist_iff : twist g generators x = 0 ↔ Circular g x
  rate_eq (i) : rate g x i = (current g x i).trace / 2
  tangent_eq (c : Circular g x) (X Y : Pt F) (hx : X 2 = 0) (hy : Y 2 = 0) :
    lapse (g x) * (∑ i, ∑ j, christ g x 2 i j * X i * Y j) =
      X 3 * Y 3 * speed (g x) * angle g x 1 +
        (component (g x) X ⬝ᵥ (normalDerivative g x *ᵥ component (g x) Y)) / 2
  vacuum : (∀ᶠ y in hood x, Circular g y) → ricci g x = 0 → VacuumFacts g x

/-- Match fields under a chart, allowing a fixed linear combination of
the vector fields and constant metric rescaling. -/
def Correspond (g : MetricField F) (X : DuoField F) (h : MetricField F) (Y : DuoField F)
    (f : Pt F → Pt F) (x : Pt F) : Prop :=
  ∃ (r : F) (B : BlockMat F), r ≠ 0 ∧ B.det ≠ 0 ∧
    ∀ᶠ y in hood x,
      g y = r • ((Jac f y)ᵀ * h (f y) * Jac f y) ∧
      ∀ i, Jac f y *ᵥ X i y = ∑ j, B i j • Y j (f y)

structure LawsFor (F : Type) [Field F] [Algebra ℚ F] [LinearOrder F] [IsStrictOrderedRing F]
    [Streets F] [Spots F F] : Prop where
  placed {g : MetricField F} {x} : Placed g x → Facts g x
  conserved {g : MetricField F} {x} {Λ : F} : Adapted g x → ricci g x = Λ • g x →
    ∀ i a, D i (fun y => twist g generators y a) x = 0
  covariant {g h : MetricField F} {X Y f x} :
    niceV f x → (Jac f x).det ≠ 0 →
    IsMetricAt g x → IsMetricAt h (f x) →
    (∀ i, niceV (X i) x) → (∀ i, niceV (Y i) (f x)) →
    Correspond g X h Y f x → (twist g X x = 0 ↔ twist h Y (f x) = 0)

end Orbit

class OrbitTheory : Prop where
  laws (F : Type) [Field F] [Algebra ℚ F] [LinearOrder F] [IsStrictOrderedRing F]
      [Streets F] [Spots F F] [City F] [Laws F F] : Orbit.LawsFor F

lemma Orbit.Placed.facts [OrbitTheory] {F : Type} [Field F] [Algebra ℚ F] [LinearOrder F]
    [IsStrictOrderedRing F] [Streets F] [Spots F F] [City F] [Laws F F]
    {g : Orbit.MetricField F} {x : Orbit.Pt F} (hg : Orbit.Placed g x) : Orbit.Facts g x :=
  (OrbitTheory.laws F).placed hg

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell
