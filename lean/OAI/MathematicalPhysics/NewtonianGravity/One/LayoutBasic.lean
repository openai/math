module

public import OAI.MathematicalPhysics.NewtonianGravity.Orthogonal
public import OAI.MathematicalPhysics.NewtonianGravity.SitesDefs

/-!
# Shape and group coordinates for sticking arrays (Paper I)

Definitions shared by the layout and joining constructions. This is a variant of §B.5.
We use *undivided* rows, measuring shapes in an explicit triangular gauge. This costs
powers of the row scales in the bounds but avoids limiting charts and is sufficient:
the exponents in those powers are fixed, and we can take the row spread sufficiently
small throughout.

Our formulas are totalized. As with all such conventions, the descriptions
are for use on the relevant domains: plane or space, positive scaling factors,
nondegenerate frames, nonzero pivots and so on.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.One

open Set
open scoped RealInnerProductSpace

/-- Local coordinates `(rotation Cayley parameter, σ, ζ)` for the group of rotations,
velocity similarities (factor `σ`), and an additional position scaling `ζ`. -/
abbrev Gr (d : ℕ) := Biv d × ℝ × ℝ

variable {d p : ℕ}
local notation "End" d:arg => V d →L[ℝ] V d
local notation "Rows" => Y (Fin p) d

/-- Identity group coordinates. -/
def gb (d : ℕ) : Gr d := (0, 1, 1)

namespace Gr

abbrev rot (g : Gr d) := g.1
abbrev sigma (g : Gr d) := g.2.1
abbrev zeta (g : Gr d) := g.2.2

def Q (g : Gr d) : End d := cayleyRot g.rot

-- Length, time and angular momentum multipliers.
def lengthFactor (g : Gr d) : ℝ := g.zeta / g.sigma ^ 2
def timeFactor (g : Gr d) : ℝ := g.zeta / g.sigma ^ 3
def angularFactor (g : Gr d) : ℝ := g.zeta / g.sigma

def Positive (g : Gr d) : Prop := 0 < g.sigma ∧ 0 < g.zeta

/-- Generous compact range; use smaller patches as needed. -/
def box (d : ℕ) : Set (Gr d) :=
  Metric.closedBall 0 1 ×ˢ (Icc (1 / 2) 2 ×ˢ Icc (1 / 2) 2)

/-- Group action on sticking arrays. -/
def act {κ : Type} [Fintype κ] (g : Gr d) : Y κ d →L[ℝ] Y κ d :=
  (Y.act g.Q).comp (Y.scale g.lengthFactor g.sigma)

/-- Left translation (on the patch where the resulting rotation is in the chart).
Accepts the rotation as a map to allow arbitrary rotations. -/
def left (R : End d) (s z : ℝ) (g : Gr d) : Gr d :=
  (cayleyInv (R * g.Q), s * g.sigma, z * g.zeta)

end Gr

/-- Retained coordinate indices (false = positions, true = momenta). Gauge
and angular constraints eliminate the entries below the diagonal. Position and
momentum pivots in the first slot are eliminated as well. -/
abbrev ShapeIx (p d : ℕ) :=
  Bool × { ij : Fin d × Fin p // ij.1.val ≤ ij.2.val ∧ ij.2.val ≠ 0 }

abbrev Shape (p d : ℕ) := EuclideanSpace ℝ (ShapeIx p d)

namespace Gauge

def gapL (j : ℕ) : Rows →L[ℝ] V d :=
  if h : j < p then Y.gap (some ⟨j, h⟩) else 0

def momL (j : ℕ) : Rows →L[ℝ] V d :=
  if h : j < p then Y.mom (some ⟨j, h⟩) else 0

/-- Canonical axes from the first one (plane) or two (space) leaf gap vectors. -/
def frame (y : Rows) : End d := gramRot (gapL 0 y) (gapL 1 y)

/-- Rows in canonical axes. The positions are upper triangular. -/
def canon (y : Rows) : Rows :=
  Y.act (vadj (frame y)) y

def b (y : Rows) (i j : ℕ) : ℝ := ⟪axis d i, gapL j y⟫

def p00 (y : Rows) : ℝ := ⟪axis d 0, momL 0 y⟫

/-- Position factor relative to a reference. -/
def length (y₀ y : Rows) : ℝ :=
  b (canon y) 0 0 / b (canon y₀) 0 0

/-- Momentum factor relative to a reference. -/
def speed (y₀ y : Rows) : ℝ :=
  p00 (canon y) / p00 (canon y₀)

/-- Canonical axes and scales. -/
def normalized (y₀ y : Rows) : Rows :=
  Y.scale (length y₀ y)⁻¹ (speed y₀ y)⁻¹ (canon y)

def project (y : Rows) : Shape p d :=
  WithLp.toLp 2 fun k =>
    let i := k.2.val.1
    let j := k.2.val.2
    if k.1 then (y i).2 j else (y i).1 j

def expand (ξ : Shape p d) : Rows :=
  let v (k : Bool) (i : Fin d) : V p :=
    WithLp.toLp 2 fun j =>
      if h : i.val ≤ j.val ∧ j.val ≠ 0 then ξ (k, ⟨(i, j), h⟩) else 0
  fun i => (v false i, v true i)

def moment (a : Biv d) (i j : ℕ) : ℝ :=
  ⟪wedge (axis d i) (axis d j), a⟫

def cq (y : Rows) (a : Biv d) : ℝ :=
  moment a 0 1 / b y 0 0

def ct (y : Rows) (a : Biv d) : ℝ :=
  if d = 3 then moment a 1 2 / b y 1 1 else 0

def cs (y : Rows) (a : Biv d) : ℝ :=
  (moment a 0 2 - b y 0 1 * ct y a) / b y 0 0

/-- Momentum correction below the diagonal. If gaps are upper triangular
with the requisite positive pivots, this realizes any angular momentum increment. -/
def correction (y : Rows) (a : Biv d) : Rows :=
  fun i => (0,
    if i.val = 1 then cq y a • axis p 0
    else if i.val = 2 then cs y a • axis p 0 + ct y a • axis p 1
    else 0)

/-- Fill the free slots in canonical axes and scales. -/
def raw (y : Rows) (x : Shape p d) : Rows :=
  canon y + expand x

/-- Fill also the lower momentum slots to reach a given angular momentum. -/
def fill (y : Rows) (x : Shape p d) (a : Biv d) : Rows :=
  let v := raw y x
  v + correction v (a - Y.angular v)

/-- Angular momentum in canonical axes and scales. -/
def unmap (g : Gr d) (y : Rows) (a : Biv d) : Biv d :=
  g.angularFactor⁻¹ • wedgeMap (vadj (g.Q * frame y)) a

end Gauge

open Gauge

/-- Read the rotation, even outside the Cayley chart. -/
def readRot (y₀ y : Rows) : End d :=
  frame y * vadj (frame y₀)

/-- Read the group variables. -/
def readGr (y₀ y : Rows) : Gr d :=
  (cayleyInv (readRot y₀ y), speed y₀ y, speed y₀ y ^ 2 * length y₀ y)

/-- Read the shape. -/
def readXi (y₀ y : Rows) : Shape p d :=
  project (normalized y₀ y - canon y₀)

/-- Reconstruct the rows from shape, group and angular momentum. -/
def makeY (y₀ : Rows) (ξ : Shape p d) (g : Gr d) (a : Biv d) : Rows :=
  Y.act (g.Q * frame y₀)
    (Y.scale g.lengthFactor g.sigma (fill y₀ ξ (unmap g y₀ a)))

end OAI.MathematicalPhysics.NewtonianGravity.One
