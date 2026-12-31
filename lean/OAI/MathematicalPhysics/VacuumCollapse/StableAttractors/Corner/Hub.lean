module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Corner.ConDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTube
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinEquation

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Corner

set_option autoImplicit false

@[expose] public section
noncomputable section

/-!
# Node-local diamond

Fixed geometry for a focus patch ([V] §K). Write points in axis coordinates
`x`; the corresponding lab (aligned) point is `h.ax.lab x`. Even when
fields are functions of `x`, we keep lab tensor components. The base solution
pair `g, s` itself takes lab coordinates.

In the construction `h` is standard and `h.Good`. Labels (time and direction,
at the vertex) always refer to base rays, not a perturbed eikonal. The ray
coordinates from `h.heart` use a signed polar radius (positive on the outgoing
branch). See `Tube` for that interface, and `Corner.Ray` for geometry,
transport and estimates used in the corner recursion.
-/

open ER Veil Filter Topology

/-- Geometry of one node; many coils can use the same hub. -/
structure Hub where
  g : TenF
  s : Frozen
  /-- Central label of the packet. -/
  o : Pt
  ax : Axis
  heart : Heart
  R : ℝ
  /-- Limiting half-width in time and angle. Zero except in the linear probe case. -/
  b : ℝ

namespace Hub

variable (h : Hub)

def t : ℝ := h.o 0
def d : X 3 := X.tail h.o

abbrev G : Pt → Mat 4 := tensor h.g

/-- Working diamond for smooth fields (ports and regular part of mean metric). -/
def dom : Set Pt := {x | |x 0 - h.t| + 4 * rad x < h.R}

/-- Punctured working diamond, for outer singular amplitudes. -/
def punct : Set Pt := {x ∈ h.dom | 0 < rad x}

def times : Set ℝ := {s | |s - h.t| < h.R}

/-- Domain for inner fields. -/
def cyl : Set Pt := {x | x 0 ∈ h.times}

def label (B : Branch) (x : Pt) : Pt := (h.heart.back (B.polar x)).2

/-- Closed packet aperture. Measure angular widths by chordal Euclidean distance,
to facilitate matching to Fourier support. -/
def cap (b : ℝ) : Set Pt :=
  {y | Label y ∧ |y 0 - h.t| ≤ b ∧ len (X.tail y - h.d) ≤ b}

/-- Ray incidence. -/
def ray (b : ℝ) (x : Pt) : Prop := ∃ B : Branch, h.label B x ∈ h.cap b

/-- Base outer eikonal coefficient: phase (vertex time) `x₀ + r χ`. -/
def chi (B : Branch) (x : Pt) : ℝ :=
  -B.sgn * h.heart.χ (B.polar x)

/-- Hypotheses about the fixed geometry and base solution. -/
structure Good : Prop where
  b_nonneg : 0 ≤ h.b
  b_small : h.b < h.R / 100
  small : h.R ≤ 1
  label : Label h.o
  heart : h.heart.Good h.ax h.G h.t h.R
  close : ∀ B : Branch, ∀ x ∈ h.punct,
    len (dir x - B.sgn • X.tail (h.label B x)) < 1 / 8
  base : ∀ x ∈ diamond h.t h.R,
    ∀ᶠ p in 𝓝 (h.ax.lab x),
    TemporalAt ⊤ h.G p ∧ CAt ⊤ h.g p ∧
    CAt ⊤ h.s.a p ∧ CAt ⊤ h.s.lam p ∧ CAt ⊤ h.s.f p ∧ h.s.F h.g p = 0

end Hub

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Corner
