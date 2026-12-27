module
public import Mathlib.Data.Finsupp.Basic

/-!
# Bar simplices and finite pieces

We use tuples modulo simultaneous right translation to index chains for
group homology. A tuple is a `Slat`; to represent its orbit we use the tuple
with head equal to 1. We keep degeneracies; no normalization of chains.

Face transitions, for tuples with head 1: a deletion face gives some tuple
t, thus a face with representative t.core and transition t.head. We think
of beginning at a frame at the first vertex and moving forward (from g to h
by h g⁻¹), with composite arrows multiplying right-to-left.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage

/-- Nonempty tuple. `add` prepends; `tip` has one entry. -/
inductive Slat (G : Type)
  | tip (v : G)
  | add (v : G) (s : Slat G)

namespace Slat

variable {G H : Type}

/-- Simplex dimension. -/
def len : Slat G → ℕ
  | tip _ => 0
  | add _ s => s.len + 1

def head : Slat G → G
  | tip v => v
  | add v _ => v

def map (f : G → H) : Slat G → Slat H
  | tip v => tip (f v)
  | add v s => add (f v) (s.map f)

/-- Augmentation (degree 0). -/
def aug : Slat G → ℤ
  | tip _ => 1
  | add _ _ => 0

/-- Ordinary tuple boundary, keeping entries as-is
(before passing to orbits). First deletion with +,
then negate for the recursion. Final term handles the
deletion of the second entry of a 1-simplex. -/
def bord : Slat G → (Slat G →₀ ℤ)
  | tip _ => 0
  | add v s =>
      Finsupp.single s 1 - s.bord.mapDomain (add v) - Finsupp.single (tip v) s.aug

/-- `Touches s t`: t obtained by deleting one entry of s. -/
inductive Touches : Slat G → Slat G → Prop
  | first (v s) : Touches (add v s) s
  | second (v w) : Touches (add v (tip w)) (tip v)
  | later (v) {s t} (h : Touches s t) : Touches (add v s) (add v t)

/-- Ambient chain space; one restricts to a given degree and to head 1. -/
abbrev Chain (G : Type) := Slat G →₀ ℚ

variable [Group G]

def tag (g : G) : Slat G → Slat G :=
  map (· * g)

def core (s : Slat G) : Slat G :=
  s.tag s.head⁻¹

/-- Boundary after passing to orbit representatives.
Here `mapDomain` takes the image sum (so coefficients can combine). -/
def delta (s : Slat G) : Slat G →₀ ℤ :=
  s.bord.mapDomain core

/-- A finite semisimplicial piece, given by a face-closed set of representatives.
No requirement of closure under degeneracies. We include closure for
`bord` explicitly for convenience. -/
structure Bank (G : Type) [Group G] where
  set : Set (Slat G)
  fin : set.Finite
  normal : ∀ s ∈ set, s.head = 1
  faces : ∀ s ∈ set, ∀ t, s.Touches t → t.core ∈ set
  base : tip 1 ∈ set
  closed : ∀ s ∈ set, ∀ t, s.bord t ≠ 0 → t.core ∈ set

namespace Bank

variable (B : Bank G)

abbrev Cell := { s // s ∈ B.set }

def root : B.Cell := ⟨tip 1, B.base⟩

def LE (d : ℕ) : Prop :=
  ∀ s ∈ B.set, s.len ≤ d

/-- A chain is given precisely by these integral coefficients on this piece. -/
def Presents (z : B.Cell → ℤ) (x : Chain G) : Prop :=
  (∀ s, x s ≠ 0 → s ∈ B.set) ∧ ∀ i : B.Cell, x i.val = (z i : ℚ)

end Bank
end Slat
end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
