module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondFocusJob
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Corner.Hub

/-!
# Venue — ray packets for [V] K

Geometric input to the focused construction. For each node of a
`Focus.Job`, the beam supplies a whole packet and its phase decoder (in
aligned coordinates). A venue adds a diamond and the comoving limit
coordinates on the tail. The depth-limit reference time is always zero in
the node's representative echo. The venue is fixed, not varying with
frequency.

These properties are phrased in terms of the job and venue only.
`Lineup` adds station geometry (in particular, stronger conditions
for stabilization).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false
@[expose] public section
noncomputable section

open Veil Wedge Set Filter Topology

namespace Veil

def Beam.core (b : Beam) (T : ℝ) : Set Pt :=
  b.a.lab '' diamond (b.o 0) T

/-- Combined packet + diamond, in aligned lab coordinates. -/
def Beam.scene (b : Beam) (G : Pt → Mat 4) (T w : ℝ) :=
  b.tube G w ∪ b.core T

/-- Ray labels ↔ record of comoving positions in the limit at the
past end. These positions are coordinates on the label space itself. -/
structure Sail where
  store : Pt → X 3
  load : X 3 → Pt

namespace Sail

variable (s : Sail) (D : Drum) (b : Beam) (G : Pt → Mat 4)

def patch (w : ℝ) : Set (X 3) := s.store '' Labels b.o w

/-- Limiting phase in comoving coordinates. -/
def limit (ζ : X 3) : ℝ := s.load ζ 0

/-- Time + position record → comoving event on the ray. -/
def send (z : Pt) : Pt :=
  uncom D.o D.b 0 (b.a.fire G (s.load (X.tail z)) (z 0))

def gain (t : ℝ) : ℝ := depth D.b 0 t ^ (0.2 * αs D.b 0)

/-- Smooth tail coordinates and estimates to all orders. To be used with
`Beam.Good` for the same width `w` (in particular with its decoder
inverse identities); and with comoving patches avoiding angular zero. -/
structure Good (w : ℝ) : Prop where
  store : ∀ x ∈ Labels b.o w, CAt ⊤ s.store x ∧
    ∀ᶠ y in 𝓝 x, Label y → s.load (s.store y) = y
  load : ∀ x ∈ s.patch b w, CAt ⊤ s.load x ∧
    ∀ᶠ y in 𝓝 x, Label (s.load y) ∧ s.store (s.load y) = y
  positive : ∀ ζ ∈ s.patch b w, 0 < pd 0 s.limit ζ
  error : ∀ z : ℋ Pt, Tendsto (fun c => @z c 0) curU atBot → Ev (X.tail z ∈ s.patch b w) →
    ordinary.Sym ⊤ (s.send D b G - id) z 1 (gain D (z 0))

end Sail

/-- Off angular zero, inside the drum slopes with margins.
Used for comoving profile positions; also for relative positions
in the cove. -/
def Packed (D : Drum) (x : X 3) : Prop :=
  X.tail x ≠ 0 ∧
  x 0 ∈ Icc ((D.lower + 1) * rho D.b (X.tail x)) ((D.upper - 2) * rho D.b (X.tail x))

end Veil

namespace Focus.Job
variable {c : Source.Config}

/-- Combined corner and tail data. `T` is common diamond size. -/
structure Venue (j : Job c) where
  T : ℝ
  heart : j.Id → Heart
  sail : j.Id → Sail

variable {j : Job c}
namespace Venue
variable (v : Venue j)

/-- Fixed node data up to the limiting support parameter b. -/
def hub (i : j.Id) (b : ℝ) : Corner.Hub where
  g := j.base.pull
  s := j.base.ice
  o := (j.beam i).o
  ax := (j.beam i).a
  heart := v.heart i
  R := v.T
  b := b

/-- Echoes of the diamonds. -/
def cores : Set Pt := {x | ∃ i n, j.echo n x ∈ (j.beam i).core v.T}

def patch (i : j.Id) (w : ℝ) := (v.sail i).patch (j.beam i) w

local notation "W" => (32*j.w)

/-- Geometry for K. Use together with the station and deck hypotheses.
By design this only depends on the job and venue—not on the ordinary base frequency,
internal carrier or wave data. -/
structure Sound : Prop where
  pos : 0 < j.w
  small : v.T ≤ 1
  narrow : W < v.T / 1000
  beam (i) : (j.beam i).Good j.G j.arena W
  hi (i) : j.tv i + v.T < (j.beam i).hi
  heart (i) : (v.heart i).Good (j.beam i).a j.G (j.tv i) v.T
  /-- Angular part of polar decoder is near identity. -/
  close (i) : ∀ z ∈ Heart.patch (j.tv i) v.T,
    len (X.tail z.2 - X.tail ((v.heart i).back z).2) < 1 / 8
  core (i) : (j.beam i).core v.T ⊆ interior j.arena \ j.D.cove j.D.tail
  /-- Diamonds with echoes clear of FIR channels. -/
  channels : ∃ d > 0, j.base.par.Channels ⊤ (j.base.phi '' v.cores)ᶜ d
  avoids (i) : (j.beam i).tube j.G W ⊆ j.D.punct
  cove (i) : ∀ x ∈ (j.beam i).tube j.G W ∩ j.D.cove j.D.tail, Packed j.D (j.D.rel x)
  /-- Disjoint scenes even across echoes. -/
  isolated (i k n) : ∀ x ∈ (j.beam i).scene j.G v.T W,
    j.echo n x ∈ (j.beam k).scene j.G v.T W → i = k ∧ n = 0
  sail (i) : (v.sail i).Good j.D (j.beam i) j.G W
  patch (i) : v.patch i W ⊆ interior j.box
  compact : IsCompact j.box
  packed : ∀ x ∈ j.box, Packed j.D x

/-- Additional timing requirement for the stabilization jobs. -/
structure Seams : Prop where
  inside (i) : v.T < j.tv i
  end_hi (i) : (j.beam i).hi < j.root.L
  apart (i k) : i ≠ k → 2 * v.T < |j.tv i - j.tv k|

end Venue

/-- Availability of a sound venue (no seam timing requirement). -/
def Scene (j : Job c) : Prop := ∃ v : Venue j, v.Sound

end Focus.Job

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
