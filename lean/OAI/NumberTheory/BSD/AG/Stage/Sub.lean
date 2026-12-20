module
public import OAI.NumberTheory.BSD.AG.Stage.Defs
public import OAI.NumberTheory.BSD.AG.Widths.Basic
public import OAI.NumberTheory.BSD.AG.End.Turn

/-!
# Substitutions on stages

A row gives a map to a curve; a matrix gives a map to another stage. These
maps are always defined; see `AGRow` and `AGSubst` for admissibility.
On the auxiliary curve they support Gaussian coefficients relative to a
choice of square root of -1 in the base. The real-coefficient maps need no
such choice; they are independent of the dummy root argument.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.AG.stage

open RankCircuits.EC (Geo)

variable (E : Geo) {A : Type} [CommRing A]

/-- Real-coefficient coordinate entry (zero for wrong curve color). -/
def entryReal (A : Type) [CommRing A] (t : Bool) (J : Scope) (c : Color)
    (i : Axis) (q : ℚ) : Hom (stage E A t J) (Curve (c.geo E)) :=
  if h : i.color = c then h ▸ coordQ E A t J i q else 0

/-- Extract a rational coefficient. -/
def toRat : ℝ → ℚ := Function.invFun (fun q : ℚ => (q : ℝ))

@[simp] theorem toRat_ratCast (q : ℚ) : toRat (q:ℝ) = q :=
  Function.leftInverse_invFun Rat.cast_injective _

open Classical in
/-- Action of the auxiliary Gaussian unit; zero on the main curve or
without a root choice. -/
def rot (u : A) (t : Bool) (J : Scope) (c : Color) :
    Hom (stage E A t J) (Curve (c.geo E)) →+
      Hom (stage E A t J) (Curve (c.geo E)) :=
  match c with
  | .E => 0
  | .M =>
    if u^2 = -1 then Curve.rot (algebraMap A (O (stage E A t J)) u)
    else 0

/-- Act by a complex matrix entry on a single coordinate. In the
admissible range the real and imaginary part are rational; when
the source is ordinary they are integers. -/
def entry (u : A) (t : Bool) (J : Scope) (c : Color) (i : Axis) (z : ℂ) :
    Hom (stage E A t J) (Curve (c.geo E)) :=
  entryReal E A t J c i (toRat z.re) +
    rot E u t J c (entryReal E A t J c i (toRat z.im))

/-- Evaluate a row on a marked stage. -/
@[irreducible]
def row (u : A) (t : Bool) (J : Scope) (c : Color) (v : MarkRow) :
    Hom (stage E A t J) (Curve (c.geo E)) :=
  ∑ i ∈ J, entry E u t J c i (v i)

/-- Lift the output coordinates of a matrix to the target cells. -/
@[irreducible]
def subPower (u : A) (s : Bool) (I : Scope) (t : Bool) (J : Scope) (M : Width) :
    Hom (stage E A s I) (power E t J) :=
  Hom.pi fun i =>
    cell.lift _ (fun q => row E u s I i.val.color (q • M.rf i.val))

/-- Matrix substitution. Source stage uses columns, target uses rows.
Entries outside the target × source scopes are irrelevant. When only real
coefficients are used, `u` can be arbitrary. -/
def sub (u : A) (s : Bool) (I : Scope) (t : Bool) (J : Scope) (M : Width) :
    Hom (stage E A s I) (stage E A t J) :=
  (base E A s I).pair (subPower E u s I t J M)

end OAI.NumberTheory.BSD.AG.stage
