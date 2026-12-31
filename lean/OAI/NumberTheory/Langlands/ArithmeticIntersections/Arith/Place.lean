module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithForm

/-!
# Places of an arithmetic category

Definition `amb:place`. A place is a monotone tensor-additive path of forms on
the generic unit, of positive weight. Using forms removes coherence data (maps of
bundles lifting generic arrows are unique if they exist).

* `v.line a` : the line of the path
* `v.window a b` : unit reduced on [a,b]
* `v.shift a`, `v.reduce a b` : tensor right by the line and window
* `v.trans`, `v.proj`, `v.slide` : associated arrows
* `v.len`, `v.Killed`, `v.IsLocal`, `v.Coprime`

All operations take arbitrary real endpoints; reversed windows count as length zero;
transition maps defined as zero outside the monotonicity range.

Also: `Specialization` (data only), `v.spRat` and `v.canSpec`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

structure Place (R : Arith) where
  path : ℝ → Form (tUnit R.G)
  weight : ℝ
  weight_pos : 0 < weight
  path_mono : Monotone path
  path_zero : path 0 = R.unit.form
  path_add : ∀ a b, path (a + b) = ((path a).tensor (path b)).reframe (tLUnit _)
  path_deg : ∀ a, (path a).deg = weight * a

variable {R : Arith}

/-- A width (zero if reversed). -/
def width (a b : ℝ) := max (b - a) 0

namespace Place

variable (v : Place R)

/-- The bundle line at v. -/
def line (a : ℝ) : R.C := (v.path a).rep.obj

instance (a : ℝ) : IsBundle (v.line a) := (v.path a).rep.isBundle

@[instance_reducible]
def lineBundle (a : ℝ) : R.Bundle :=
  ⟨v.line a, tUnit R.G, (v.path a).rep.iso, inferInstance⟩

/-- Transition arrow on lines if a ≤ b. -/
def step (a b : ℝ) : Mor (v.line a) (v.line b) :=
  open Classical in
  if a ≤ b then
    if h : (v.lineBundle a).Integral (v.lineBundle b) (aid _) then h.choose else 0
  else 0

/-- Relation defining a window quotient. -/
def relation (a b : ℝ) : Sb (v.line b) :=
  if a ≤ b then (v.step a b).range else ⊤

/-- Window between a and b. -/
def window (a b : ℝ) : R.C := (v.relation a b).quot

def windowProj (a b : ℝ) : Mor (v.line b) (v.window a b) := (v.relation a b).proj

def windowSlide (a b a' b' : ℝ) : Mor (v.window a b) (v.window a' b') :=
  open Classical in
  if a ≤ a' ∧ b ≤ b' then
    if h : ∃ f, v.windowProj a b ≫ₐ f = v.step b b' ≫ₐ v.windowProj a' b'
    then h.choose else 0
  else 0

/-- Tensor with line. -/
@[instance_reducible] def shift (a : ℝ) : AF R.C R.C := tRight (v.line a)

/-- Tensor with window. -/
@[instance_reducible] def reduce (a b : ℝ) : AF R.C R.C := tRight (v.window a b)

def trans (a b : ℝ) (X : R.C) : Mor (v.shift a X) (v.shift b X) := X ◁ₐ v.step a b

def proj (a b : ℝ) (X : R.C) : Mor (v.shift b X) (v.reduce a b X) := X ◁ₐ v.windowProj a b

def slide (a b a' b' : ℝ) (X : R.C) : Mor (v.reduce a b X) (v.reduce a' b' X) :=
  X ◁ₐ v.windowSlide a b a' b'

/-- On torsion objects: local length. -/
def len (X : R.C) := R.deg X / v.weight

def Killed (d : ℝ) (X : R.C) : Prop := 0 ≤ d ∧ v.trans 0 d X = 0

/-- Local (bounded torsion) object. -/
def IsLocal (X : R.C) : Prop := ∃ d, v.Killed d X

/-- Coprime iff windows at v killed by reduction at w (right exactness). -/
def Coprime (w : Place R) : Prop :=
  ∀ a b a' b', IsZeroA (v.window a b ⊗ₒ w.window a' b')

end Place

/-- Bundle version of `Place.shift`: by definition the same generic fiber. -/
@[instance_reducible]
def Bundle.shift (A : R.Bundle) (v : Place R) (a : ℝ) : R.Bundle :=
  (A.tensor (v.lineBundle a)).reframe (tRUnit A.gen)

/-- Data only of specialization; see `Specialization.Good`. -/
structure Specialization (v : Place R) where
  sp (a b : ℝ) (A : R.Bundle) (X : A.Cut) : Sb (v.reduce a b A.obj)

namespace Place

variable (v : Place R)

/-- Specialization on rational cuts, Def. `amb:specialize`. -/
def spRat (a b : ℝ) (A : R.Bundle) (X : A.Cut) : Sb (v.reduce a b A.obj) :=
  (v.reduce a b).sub (A.sat X)

/-- Distance constraint on specialization. -/
def NearSp (a b : ℝ) (A : R.Bundle) (X : A.Cut) (S : Sb (v.reduce a b A.obj)) : Prop :=
  ∀ Y : A.Cut, A.Rational Y →
    v.len (S ⊔ v.spRat a b A Y).obj - v.len (S ⊓ v.spRat a b A Y).obj ≤
      width a b * (R.rank (X ⊔ Y).obj - R.rank (X ⊓ Y).obj)

/-- Canonical specialization in the dense case. -/
def canSpec : Specialization v where
  sp a b A X :=
    open Classical in if h : ∃ S, v.NearSp a b A X S then h.choose else v.spRat a b A X

end Place

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
