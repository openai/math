module

public import OAI.Geometry.PlaneColoring.Pipes.Basic

/-!
# Pipes in a score

As in "Pipes and simultaneous angular interpolation".
-/

@[expose] public section

noncomputable section

open Filter _root_.Topology
open scoped Classical

namespace OAI.Geometry.PlaneColoring.Cover

open Pipes

variable (H : Cover)

def Node (x : ℂ) : Prop := 3 ≤ (H.M x).card

/-- Regular readings of pair p accumulating at direction a.
The payer is at x + dir a; when x is a crown this criterion is
reserved for at most one direction from any one payer per pair. -/
def Pay (x : ℂ) (a : Ang) (p : Palette) : Prop :=
  p.card = 2 ∧
    ∃ t : ℝ, (t : Ang) = a ∧ ∃ᶠ u in 𝓝 t, H.Reading x u p

/-- Twofold multiplicity-four heat trigger. -/
def Ice (x y : ℂ) : Prop :=
  (H.M x).card = 4 ∧ (H.M y).card = 4 ∧
    ∃ c d, c ≠ d ∧ {c,d} ⊆ H.M x ∩ H.M y ∧ ¬ H.Edge x c d ∧ ¬ H.Edge y c d

def nearSet (x y : ℂ) : Palette :=
  Finset.univ.filter fun c => H.Crown x ∧ H.Near x y c

/-- The sole blocker in type S. -/
def mark (x : ℂ) : Palette :=
  Finset.univ.filter fun c => ¬ H.Crown x ∧ ∃ p, H.Blocker x p ∧ c ∈ p

end OAI.Geometry.PlaneColoring.Cover

namespace OAI.Geometry.PlaneColoring.Pipes.Score

variable {H : Cover} (s : Score H)

def next (x : ℂ) (c d : Color) : Prop :=
  ∃ (hx : H.Crown x) (i : ℤ), (s.sectors x hx).color i = c ∧
    (s.sectors x hx).color (i+1) = d

def sig (x : ℂ) : Sig :=
  ⟨H.M x, s.next x, H.mark x⟩

/-- First condition: crown end with change involving blocker.
Second condition: change whose union is blocker at far end
(necessarily change between singletons under our hypotheses). -/
def fires (x : ℂ) (a : Ang) : Prop :=
  H.Crown x ∧ s.letter x a false ≠ s.letter x a true ∧
    ((∃ b, H.Blocker x (s.letter x a b)) ∨
      H.Blocker (x+dir a) (s.letter x a false ∪ s.letter x a true))

def active (x : ℂ) (a : Ang) : Prop :=
  s.fires x a ∨ s.fires (x + dir a) (a+3)

def swap (x : ℂ) (a a' : Ang) : Prop :=
  (s.letter x a false ∩ s.letter x a' true).Nonempty ∧
  (s.letter x a' false ∩ s.letter x a true).Nonempty

def heat (x : ℂ) (a : Ang) (b : Bool) : Prop :=
  let y := x + dir a
  (H.Ice x y ∧ ∃ p, H.Pay x (a + (if b then 1 else -1)) p ∧ Disjoint p (H.M y)) ∨
  ((H.M x).card = 5 ∧ H.D y ∧
    (∀ b', (s.letter y (a+3) b').card = 1) ∧
    (s.swap x a (a+1) ∨ s.swap x a (a-1)))

def half (x : ℂ) (a : Ang) : Half where
  sig := s.sig x
  letter := s.letter x a
  recv p := s.active x a ∧ H.Crown x ∧ H.Pay x a p
  hot b := s.active x a ∧ s.heat x a b

def pipe (x : ℂ) (a : Ang) : Pipe where
  here := s.half x a
  near :=
    if s.active x a then H.nearSet x (x+dir a) ∪ H.nearSet (x+dir a) x
    else H.nearSet x (x+dir a) ∩ (s.letter x a false ∪ s.letter x a true)
  there :=
    if s.active x a then some (s.half (x+dir a) (a+3))
    else none

lemma pipe_on (x : ℂ) (a : Ang) : (s.pipe x a).On ↔ s.active x a := by
  simp [Pipe.On, pipe]

lemma active_opposite (x : ℂ) (a : Ang) : s.active (x+dir a) (a+3) ↔ s.active x a := by
  simp [active, add_three_add_three, or_comm]

lemma spin_pipe {x : ℂ} {a : Ang} (ha : s.active x a) :
    (s.pipe x a).spin = s.pipe (x+dir a) (a+3) := by
  simp [Pipe.spin, pipe, s.active_opposite, ha, add_three_add_three, Finset.union_comm]

end OAI.Geometry.PlaneColoring.Pipes.Score

namespace OAI.Geometry.PlaneColoring.Cover
/-!
## Crossings with complementary live triples

Suppose two distinct, non-antipodal points on a unit circle have palettes of size at
most four, each with a live triple. If the triples are complementary,
`CrossingCrown` requires the center to be a crown with an active direction.
-/

open Pipes

/-- Suppose two nodes of multiplicity at most 4 support complementary live
triples. At a crossing point of their unit circles (neither coincident nor
tangent), we have a crown, with active edge to the first node. -/
class CrossingCrown (H : Cover) : Prop where
  crossing_is_crowned (s : Score H) {x : ℂ} {a b : Ang} {p : Palette} :
    a ≠ b → a + 3 ≠ b → p.card = 3 →
    (H.M (x + dir a)).card ≤ 4 → (H.M (x + dir b)).card ≤ 4 →
    H.Live (x + dir a) p → H.Live (x + dir b) pᶜ →
    H.Crown x ∧ s.active x a

end OAI.Geometry.PlaneColoring.Cover
