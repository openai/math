module

public import OAI.NumberTheory.BSD.RADCOM.C07.A.Price
public import OAI.NumberTheory.BSD.RADCOM.C07.D.Formula
public import Mathlib.Data.Finset.Sum

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Cones

/-- Pair constraints for a cone. -/
@[ext] structure Test where
  s : Finset ℕ
  price : Price

/-- Atomic event. -/
inductive Atom
| cone (t : Test)
| box (b : Box)

abbrev Event := PosExpr Atom

/-- Vertical and horizontal axes with widths at a single evaluation. -/
@[ext] structure Shape where
  Y : Finset ℕ
  Z : Finset ℕ
  a : ℕ → ℝ
  c : ℕ → ℝ

def Shape.axes (s : Shape) : Finset (ℕ ⊕ ℕ) :=
  s.Y.disjSum s.Z

def Shape.width (s : Shape) : ℕ ⊕ ℕ → ℝ := Sum.elim s.a s.c

/-- Pairing and matching of labels. -/
@[ext] structure Pairing (Λ : Type*) where
  s : Finset ℕ
  j : ℕ → ℕ
  tag : ℕ → Λ → Λ

/-- Data for simultaneous generation by rectangles. Pair index = vertical. -/
@[ext] structure Grant (Λ : Type*) where
  b : Box
  g : ℕ → Λ
  y : ℕ → ℝ
  z : ℕ → ℝ

variable {Λ : Type*}

def Shape.cap (s : Shape) (p : Pairing Λ) (i : ℕ) : ℝ → ℝ :=
  Cones.cap (s.a i) (s.c (p.j i))

/-- Pairing allowed on axis sets. Further hypotheses on the `tag`s for
specific applications are separate (e.g. that they are signed translations). -/
structure Pairing.Valid (p : Pairing Λ) (Y Z : Finset ℕ) : Prop where
  left : p.s ⊆ Y
  right : ∀ i ∈ p.s, p.j i ∈ Z
  inj : Set.InjOn p.j p.s

structure Test.Valid (t : Test) (B : Box) (s : Finset ℕ) : Prop where
  sub : t.s ⊆ s
  price : t.price.Valid B.band

def Atom.Valid (e : Atom) (B : Box) (s : Finset ℕ) : Prop :=
  match e with
  | .cone t => t.Valid B s
  | .box b => b ≤ B

def Event.Valid (e : Event) (B : Box) (s : Finset ℕ) : Prop :=
  ∀ v ∈ e.vars, v.Valid B s

structure Grant.Valid (r : Grant Λ) (B : Box) (s : Finset ℕ) : Prop where
  sub : r.b ≤ B
  y : ∀ i ∈ s, 0 ≤ r.y i
  z : ∀ i ∈ s, 0 ≤ r.z i

def Grant.cost (r : Grant Λ) (s : Finset ℕ) (t : ℝ) : ℝ :=
  ∑ i ∈ s, (Real.exp t * r.y i + r.z i)

/-- Test granted throughout subbox. -/
def Test.Allows (t : Test) (r : Grant Λ) : Prop :=
  ∀ x ∈ r.b.cell.closed, r.cost t.s x.1 ≤ t.price.surplus x

def Atom.Allows (e : Atom) (r : Grant Λ) : Prop :=
  match e with
  | .cone t => t.Allows r
  | .box b => r.b ≤ b

/-- Event granted by simultaneous inequalities in some clause. -/
def Event.Allows (e : Event) (r : Grant Λ) : Prop :=
  e.interpret fun v => v.Allows r

/-- Allowed rectangle for event at the root. -/
def Event.Generator (e : Event) (B : Box) (s : Finset ℕ) (r : Grant Λ) : Prop :=
  r.Valid B s ∧ e.Allows r

def Test.Holds (t : Test) (x : ℝ × ℝ) (n : ℕ → ℝ) : Prop :=
  ∑ i ∈ t.s, n i ≤ t.price.surplus x

def Atom.Holds (e : Atom) (x : ℝ × ℝ) (n : ℕ → ℝ) : Prop :=
  match e with
  | .cone t => t.Holds x n
  | .box b => x ∈ b.cell.half

def Event.Holds (e : Event) (x : ℝ × ℝ) (n : ℕ → ℝ) : Prop :=
  e.interpret fun v => v.Holds x n

end OAI.NumberTheory.BSD.RADCOM.Cones
