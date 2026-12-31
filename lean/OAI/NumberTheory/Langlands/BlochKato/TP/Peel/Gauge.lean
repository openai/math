module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Peel.Shore

/-!
# AV Peel: binary Pack interface

For P9 TP.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Peel

open scoped NNReal
open Studio Light

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

namespace Shore

/-- Critical pack destination for seam F, fee f. q is an auxiliary place. -/
structure Port (K : Type) [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [CompactSpace K] [MeasurableSpace K] [BorelSpace K] where
  t : ℕ →₀ Pole K
  f : ℝ
  F : Profile K
  ℓ : ℝ
  q : Place ℚ

variable (s : Shore K) (p : Port K)

structure Fit : Prop where
  place : s.Placed p.f 0 p.t
  high : s.High p.t
  fee : 0 ≤ p.f
  gentle : Gentle p.F
  x : s.width p.t s.x = p.ℓ
  y : s.width p.t s.y = p.F.moment
  length : 0 < p.ℓ
  moment : 0 < p.F.moment
  spare : p.q ≠ sky

/-- Left-triangle generator (literal rectangle). -/
def bay (ρ : ℝ) :=
  p.t - Finsupp.single s.x (coin K p.q ((1-ρ) * p.ℓ))
      - Finsupp.single s.y (coin K p.q (ρ * p.F.moment))

/-- Packing relation. Additivity is for processing many digits at once.
The two estimates produce a pack, low with a cost. -/
structure Service (C : ℝ) (P : s.A → s.A → Prop) : Prop where
  zero : P 0 0
  add {u v u' v'} : P u v → P u' v' → P (u+u') (v+v')
  output {u v} : P u v → v ∈ s.X p.t

  track {u v} (pack : P u v) (a b : ℝ≥0) (h : a+b < 1) :
    u - v ∈ s.J p.f (a * p.ℓ - p.f) (b • p.F)
  read {u v} (pack : P u v) (ρ : ℝ) (h : 0 ≤ ρ) (k : ρ ≤ 1) (w : s.A)
    (hw : w ∈ s.X (s.bay p ρ))
    (agree : u - w ∈ s.J p.f (ρ * p.ℓ - p.f) p.F) :
    v - w ∈ s.W (p.f - ρ * p.ℓ) 0
  plain {u} {r H : ℝ} : 1 ≤ r → 2 ≤ H → s.Cheap p.f r u →
    ∃ v, P u v ∧ s.D.E.Force (C * s.vol p.t / H) (fun z => z • v ∈ s.low p.t (H^C * r))
  bit {u x} {r H : ℝ} {A B}
    (hr : 1 ≤ r) (hH : 2 ≤ H) (hx : s.Cheap 0 r x)
    (he : p.F = A+B) (ticket : Coupon A B p.f)
    (left : u ∈ s.Z p.f 0 A) (right : u - x ∈ s.Z p.f 0 B) :
    ∃ v, P u v ∧ s.D.E.Force (C * s.vol p.t / H) (fun z => z • v ∈ s.low p.t (H^C * r))

/-- Service on all critical rectangles. -/
def Reliable (C : ℝ) : Prop :=
  s.Warm → ∀ p : Port K, s.Fit p → ∃ P, s.Service p C P

end Shore

/-- Triangle estimate capacity, uniformly for finite peeling.
To be proved for the gauge used here by the Sail (Pack) component. -/
def Tec (D : Cadre K) (dye : D.Pigment) : Prop :=
  ∃ C : ℝ, 2 ≤ C ∧
    ∀ (m : ℕ) [NeZero m] (x y : ℕ) (d : ℕ →₀ Pole K),
      Shore.Reliable { D, dye, m, x, y, d } C

end OAI.NumberTheory.Langlands.BlochKato.TP.Peel
