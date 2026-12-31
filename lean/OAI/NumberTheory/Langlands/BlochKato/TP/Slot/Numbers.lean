module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Catalog.Catalog

/-!
# Lengths of wall slots: numbers

Two active arithmetic axes x,y and a third (passive) axis z.
A typical slot length before taking a wall is of the form
`f * z * v`: spectator factor × passive width × base area.
Imposing wall vanishing (mod the same slot relations) costs

`f * t * (hz * v + z * q)`

with t the order, hz height on passive, q the active wall slope.
In marked cases (x-pin; or neither axis active), q=0.

See TP WALL.4.
-/

@[expose] public section
noncomputable section
open scoped NNReal

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Slot

/-- Three widths, three marker heights, and spectator factor. -/
structure Rim where
  x : ℝ
  y : ℝ
  z : ℝ
  hx : ℝ
  hy : ℝ
  hz : ℝ
  f : ℝ

namespace Rim

variable (r : Rim)

structure Good : Prop where
  hx : 0 ≤ r.hx
  hy : 0 ≤ r.hy
  hz : 0 < r.hz
  f : 0 ≤ r.f

/-- Width after an x pin of width a. -/
def after (a : ℝ) : Rim := { r with x := r.x - a }

/-- All three axes have positive width, x and y beyond threshold. -/
def Wide (τ : ℝ) : Prop := τ < r.x ∧ τ < r.y ∧ 0 < r.z

/-- Wide enough for the mixed formula at wall order t. -/
def Admits (τ t : ℝ) : Prop :=
  r.Wide τ ∧ t * (r.hx / (r.x-τ) + r.hy / (r.y-τ) + r.hz / r.z) < 1

/-- Rectangle length. -/
def vol : ℝ :=
  r.f * max r.x 0 * max r.y 0 * max r.z 0

/-- Length of the rectangle cut by the wall. -/
def retained (t : ℝ) : ℝ :=
  r.vol * max (1 - t * (r.hx/r.x + r.hy/r.y + r.hz/r.z)) 0

/-- Length for a base area v (before wall). -/
def full (v : ℝ) : ℝ := r.f * v * r.z

/-- Cost of imposing wall vanishing in this slot. -/
def loss (v q t : ℝ) : ℝ := r.f * t * (v * r.hz + q * r.z)

/-- Saturated slot: cost without active contribution. -/
def basic (v t : ℝ) : ℝ := r.f * v * (t * r.hz)

end Rim

/-- Seam parameters: masses, energy, width threshold, and two mixed slopes
(sum/difference marks). Recall x is first coordinate (false). -/
structure Rate where
  μ : ℝ
  ν : ℝ
  E : ℝ
  τ : ℝ
  q : Bool → ℝ

namespace Rate
variable (ρ : Rate)

/-- Base area (slot length excluding passive and spectators). -/
def area (x y : ℝ) : ℝ := x * ρ.ν + y * ρ.μ + (ρ.E - ρ.μ * ρ.ν)

/-- Seam-base length before wall. -/
def full (r : Rim) : ℝ := r.full (ρ.area r.x r.y)

/-- Cost of wall vanishing in the seam slot. -/
def loss (r : Rim) (t : ℝ) : ℝ :=
  r.loss (ρ.area r.x r.y) (ρ.q false) t

/-- Scaling. -/
def scale (s : ℝ) : Rate where
  μ := s * ρ.μ
  ν := s * ρ.ν
  E := s^2 * ρ.E
  τ := s * ρ.τ
  q := fun b => s * ρ.q b

end Rate

/-- Index of mixed upper bounds: depth, two marks, sign, target widths,
length bound for the two-by-two test (before spectator factors). -/
abbrev Mix (D V : Type) := D → V → V → Bool → ℝ → ℝ → ℝ → Prop

variable {D P V : Type} [SMul ℝ≥0 D]

def Reachable (m : Mix D V) (h : V → ℝ) (d : D) (u v : V) (ρ : Rate) : Prop :=
  ∀ b : Bool, ∀ t : ℝ, ∃ x y, t < x ∧ t < y ∧
    ∃ L, m d u v b (x + 4 * h u) (y + 4 * h v) L ∧
      L ≤ ρ.area x y + 2 * ρ.q b

/-- Mixed readiness. The mixed test bound is available cofinally at every
rescaling, and sum and difference slopes obey the parallelogram identity. -/
structure Ready (c : Catalog D P) (m : Mix D V) (h : V → ℝ) (d : D)
    (u v : V) (ρ : Rate) : Prop where
  good : c.Good d
  rate : c.Rate d ρ.μ ρ.ν ρ.E ρ.τ
  threshold : 0 ≤ ρ.τ
  both : ρ.q false + ρ.q true = 2 * (ρ.ν * h u + ρ.μ * h v)
  scaled (s : ℝ≥0) : 0 < s → Reachable m h (s • d) u v (ρ.scale s)

end OAI.NumberTheory.Langlands.BlochKato.TP.Slot
