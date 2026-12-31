module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAxis

/-!
# Packet geometry: vertex neighborhood and ray tubes

Geometry interface for the focused packets in [V] §I–N. A vertex moves
along an `Axis`, in coincidence with its metric-normal velocity, and each
packet occupies rays near one label (vertex time, sky direction). The sky
direction and ray are future-oriented on both halves of the packet.

Two coordinate systems:
* A `Veil.Heart` supplies polar maps through the vertex, using signed radius.
* A `Veil.Beam` follows a whole tube of rays through the wedge, providing
  a smooth inverse label map off the vertices.

Tail/asymptotic geometry is treated separately (`Venue`).
See `Axis` for the sky and momentum normalization.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false
@[expose] public section
noncomputable section

namespace Veil

/-- Ambient point, or (by overloading) ray label: vertex time followed by
three sky coordinates. -/
abbrev Pt := X 4

def Label (x : Pt) : Prop := X.tail x ∈ shell 3

/-- Labels in a closed sup-norm ball. Use smaller widths for margins. -/
def Labels (o : Pt) (w : ℝ) : Set Pt := {x | Label x ∧ dist x o ≤ w}

def radius (p : Pt) : ℝ := len (X.tail p)

def diamond (t R : ℝ) : Set Pt := {p | |p 0 - t| + 4 * radius p ≤ R}

end Veil

open Veil

namespace Axis

variable (a : Axis) (G : Pt → Mat 4)

/-- Ray at lab time `t`, launched at label `x`. -/
def fire (x : Pt) (t : ℝ) : Pt :=
  Sky.hit G (a.pos (x 0)) (X.tail x) t

/-- Transported phase covector on this ray. -/
def q (x : Pt) (t : ℝ) : Pt :=
  Sky.q G (a.pos (x 0)) (X.tail x) t

open Filter Topology

/-- The ray segment from `x` through time `t` lies in the smooth region. -/
def Clear (x : Pt) (t : ℝ) : Prop :=
  Ray.Segment G (x 0) t (Sky.phase G (a.pos (x 0)) (X.tail x))
    {p | ∀ᶠ p' in 𝓝 p, TemporalAt ⊤ G p'}

/-- Local ray decoder. Near (label `x`, time `t`) this reads off the label from
the hit, giving a two-sided local inverse once paired with coordinate time.
Smooth at the hit; includes phase differential there. -/
structure Decodes (dec : Pt → Pt) (x : Pt) (t : ℝ) : Prop where
  forward : ∀ᶠ z : Pt × ℝ in 𝓝 (x, t),
    Label z.1 → dec (a.fire G z.1 z.2) = z.1
  back : ∀ᶠ p in 𝓝 (a.fire G x t),
    Label (dec p) ∧ a.fire G (dec p) (p 0) = p
  smooth : CAt ⊤ dec (a.fire G x t)
  jac : StableAttractors.jac dec (a.fire G x t) 0 = a.q G x t

end Axis

namespace Veil

open Set Filter Topology

/-! ### Whole packets in a domain `D` of interest

We work in coordinates adapted to the base (aligned, in the applications).
`D` is the domain omitting the marked source ray but including any vertex
axes under consideration. `Beam` aims all the way to a time just beyond the
domain; all asserted properties of propagation to this extended time use a
metric also defined and smooth near these rays beyond `D`.
-/

/-- Packet data for ray geometry through a fixed terminal time; cf. `Beam.Good`. -/
structure Beam where
  a : Axis
  /-- Nominal vertex label. -/
  o : Pt
  /-- Terminal lab time. -/
  hi : ℝ
  /-- From lab events back to ray labels. -/
  dec : Pt → Pt

namespace Beam

variable (b : Beam) (G : Pt → Mat 4)

/-- Phase: vertex time as read off by the decoder. -/
def phase (p : Pt) : ℝ := b.dec p 0

/-- Tube swept by the beam, including vertices and terminal slice.
All times up through `hi` are used. -/
def tube (w : ℝ) : Set Pt :=
  {p | p 0 ≤ b.hi ∧ ∃ x ∈ Labels b.o w, b.a.fire G x (p 0) = p}

/-- Through the terminal slice but off the vertices. -/
def punct (w : ℝ) : Set Pt :=
  {p | p 0 ≤ b.hi ∧ ∃ x ∈ Labels b.o w, b.a.fire G x (p 0) = p ∧ p 0 ≠ x 0}

/-- Geometry on the closed packet through terminal time: successful
propagation (including `stay`: no return into `D`), distinct rays off
vertex, smooth decoding. -/
structure Good (D : Set Pt) (w : ℝ) : Prop where
  center : Label b.o
  axis : ∀ t : ℝ, |t - b.o 0| ≤ w → b.a.GoodAt G t
  gap : b.o 0 + w < b.hi
  clear : ∀ x ∈ Labels b.o w, ∀ t ≤ b.hi, b.a.Clear G x t
  stay : ∀ x ∈ Labels b.o w, ∀ t ≤ b.hi, b.a.fire G x t ∈ D →
    ∀ s ≤ t, b.a.fire G x s ∈ D
  vertex : ∀ t : ℝ, |t - b.o 0| ≤ w → b.a.pos t ∈ D
  exit : ∀ x ∈ Labels b.o w, b.a.fire G x b.hi ∉ closure D
  decodes : ∀ x ∈ Labels b.o w, ∀ t ≤ b.hi, t ≠ x 0 →
    b.a.Decodes G b.dec x t
  noVertex : ∀ t : ℝ, |t - b.o 0| ≤ w → b.a.pos t ∉ b.punct G w

end Beam

/-! ### Polar model at the vertex

Use a signed flight duration `s=t_lab−t_vertex`, and similarly signed
spatial radius `r`, negative on the incoming branch. At a hit, the map
from `(s, t_vertex, d)` to axis polar coordinates `(r, t_lab, ω)` and
its inverse are through the vertex. Dot `fst` below is the signed radius
(resp. flight duration) coordinate, `snd` the time-angle point.
-/

abbrev Polar := ℝ × Pt

def blow (z : Polar) : Pt :=
  X.cons (z.2 0) (z.1 • X.tail z.2)

inductive Branch where
  | incoming | outgoing
deriving DecidableEq

namespace Branch

def sgn : Branch → ℝ
  | incoming => -1
  | outgoing => 1

def polar (B : Branch) (p : Pt) : Polar :=
  (B.sgn * radius p, X.cons (p 0) (B.sgn • ang (X.tail p)))

end Branch

/-- Polar model at the vertex (cf. `Heart.Good` for positive size).
The maps act on the ambient `ℝ × Pt`; they give an identification near radius zero
with time near the model center and on the sphere. -/
structure Heart where
  /-- Ray coordinates to axis polar coordinates. -/
  front : Polar → Polar
  /-- Signed radius per signed flight duration. -/
  factor : Polar → ℝ
  /-- Axis polar coordinates to ray coordinates. -/
  back : Polar → Polar
  /-- Signed flight duration per signed radius. -/
  χ : Polar → ℝ

namespace Heart

variable (h : Heart)

/-- Decoder of ray labels in lab coordinates. -/
def read (a : Axis) (B : Branch) (p : Pt) : Pt :=
  (h.back (B.polar (a.localize p))).2

/-- Phase in axis coordinates. -/
def phase (B : Branch) (p : Pt) : ℝ :=
  p 0 - (B.polar p).1 * h.χ (B.polar p)

/-- Rectangular patch, chosen to contain ample margin for the diamond. -/
def patch (t R : ℝ) : Set Polar :=
  {z | Label z.2 ∧ |z.2 0 - t| ≤ R ∧ |z.1| ≤ R}

/-- Shared conventions on smooth polar maps. -/
structure Works (F J : Polar → Polar) (f : Polar → ℝ) (z : Polar) : Prop where
  smooth : CAt ⊤ F z
  smooth_factor : CAt ⊤ f z
  one : z.1 = 0 → f z = 1
  fixed : z.1 = 0 → F z = z
  factor : (F z).1 = z.1 * f z
  bound : f z ∈ Icc (1/2) 2
  label : Label (F z).2
  inverse : J (F z) = z

structure FrontGood (a : Axis) (G : Pt → Mat 4) (z : Polar) : Prop where
  works : Works h.front h.back h.factor z
  time : (h.front z).2 0 = z.2 0 + z.1
  blow : a.lab (blow (h.front z)) = a.fire G z.2 (z.2 0 + z.1)
  der : deriv (fun s => (h.front (s, z.2)).1) z.1 ∈ Icc (1/2) 2
  clear : a.Clear G z.2 (z.2 0 + z.1)
  decoder (B : Branch) (hb : 0 < B.sgn * z.1) :
    a.Decodes G (h.read a B) z.2 (z.2 0 + z.1)

structure BackGood (z : Polar) : Prop where
  works : Works h.back h.front h.χ z
  time : (h.back z).2 0 + (h.back z).1 = z.2 0

/-- Two-sided polar geometry about the vertex at time `t`, on patches
wider than needed for the diamond of size `R`. -/
structure Good (a : Axis) (G : Pt → Mat 4) (t R : ℝ) : Prop where
  axis : ∀ u, |u - t| ≤ 8*R → a.GoodAt G u
  front : ∀ z ∈ patch t (4*R), h.FrontGood a G z
  back : ∀ z ∈ patch t (4*R), h.BackGood z

end Heart
end Veil

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
