module

public import OAI.NumberTheory.BSD.AG.Widths.Basic

/-!
# Expansion pattern for matrix lines

Internal API for the implementation in `Grade.Defs`.

Given a recipe `Q` assigning a value in an additive group to each row,
the pattern produces an element for each width, as an explicit integral
combination of `Q`'s. In the application `Q` pulls theta back to a stage.
Here we keep the recipe generic; this also lets us work directly in a
Picard group.

An off-diagonal cell (i,j) contributes the cross effect
`B(e_i,e_j)` for a real coefficient, and `B(e_i,Ie_j)` for an imaginary
one. This is in accordance with row pullback width `xᴴx`. For fractional
parts, we use division on the **first** argument (chosen to be divided
if the second is divided). On the diagonal we use `Q(e_i)` plus
`B((fraction/2)e_i, e_i)` for a fractional part.

By splitting fractional and integral parts, the recipe becomes literally
additive under shifting by integral widths; this works even before taking
rigidified isomorphism classes of lines.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.AG.Grade

open Finsupp (single)

/-- Weak order within each color; divided axis sorts first. -/
def Active (i j : Axis) : Prop :=
  i.color = j.color ∧ if i.div = j.div then i.tag ≤ j.tag else i.div = true

instance (i j : Axis) : Decidable (Active i j) :=
  Classical.propDecidable _

/-- Fractional part as rational (junk on irrational inputs). -/
def frac (r : ℝ) : ℚ :=
  Function.invFun (fun q : ℚ => (q : ℝ)) (Int.fract r)

def polar {G : Type*} [AddCommGroup G] (Q : MarkRow → G) (x y : MarkRow) : G :=
  Q (x + y) - Q x - Q y

variable {G : Type*} [AddCommGroup G] (Q : Color → MarkRow → G)

/-- Unit contribution in a cell (real if `w=1`, imaginary if `w=I`). -/
def tile (i j : Axis) (w : ℂ) : G :=
  if i = j then Q i.color (single i 1)
  else polar (Q i.color) (single i 1) (single j w)

/-- Fractional contribution. -/
def tail (i j : Axis) (w : ℂ) (q : ℚ) : G :=
  polar (Q i.color) (single i ((if i = j then q / 2 else q : ℚ) : ℂ)) (single j w)

/-- Contribution for the real or imaginary part. -/
def pixel (t : Bool) (i j : Axis) (w : ℂ) (r : ℝ) : G :=
  ⌊r⌋ • tile Q i j w +
    if i.isDiv t = true ∧ frac r ≠ 0 then tail Q i j w (frac r) else 0

def cell (t : Bool) (i j : Axis) (z : ℂ) : G :=
  if Active i j then
    pixel Q t i j 1 z.re +
      if i ≠ j ∧ i.color = .M then pixel Q t i j Complex.I z.im else 0
  else 0

def pattern (t : Bool) (J : Scope) (W : Width) : G :=
  ∑ i ∈ J, ∑ j ∈ J, cell Q t i j (W i j)

end OAI.NumberTheory.BSD.AG.Grade
