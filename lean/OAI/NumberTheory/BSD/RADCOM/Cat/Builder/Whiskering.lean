module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Builder.Wires
public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Defs

/-!
# Tensoring from cylinders

Minimal strict braided action axioms on wires. For the extension to a
tensor, require pure ranks.

-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Builder

open Sheet
variable {C : Sheet}

/-- Left tensoring and braid, generating right tensoring. -/
structure Whiskering (C : Sheet) where
  unit : C.Ob
  prod : C.Ob → C.Ob → C.Ob
  braid : C.Ob → C.Ob → C.Arr
  left : C.Ob → C.Arr → C.Arr
  /-- `cyl X Y V` tensors the cut `V` (on `Y`) by `X` on the left. -/
  cyl : C.Ob → C.Ob → C.Cut → C.Cut

namespace Whiskering
variable (t : Whiskering C)

def right (f : C.Arr) (Y : C.Ob) :=
  t.braid Y f.tgt ⊚ t.left Y f ⊚ t.braid f.src Y

def cylR (X Y) (U) :=
  (t.braid Y X).map (t.cyl Y X U)

def rect (X Y) (U V) :=
  t.cylR X Y U ⊓ t.cyl X Y V

/-- Braided action on generators/wires. -/
structure Laws (w : Wires C) : Prop where
  unit_prod (X) : t.prod t.unit X = X
  prod_unit (X) : t.prod X t.unit = X
  prod_assoc (X Y Z) : t.prod (t.prod X Y) Z = t.prod X (t.prod Y Z)
  act (X) : w.Laws (t.prod X) (t.left X) (t.cyl X)
  left_wire (X) {f} : w.Has f → w.Has (t.left X f)
  left_unit {f} : w.Has f → t.left t.unit f = f
  left_prod (X Y) {f} : w.Has f → t.left (t.prod X Y) f = t.left X (t.left Y f)
  cyl_unit {X : C.Ob} {U} : U ≤ X.full → t.cyl t.unit X U = U
  cyl_prod (X Y) {Z : C.Ob} {U} : U ≤ Z.full →
    t.cyl (t.prod X Y) Z U = t.cyl X (t.prod Y Z) (t.cyl Y Z U)
  braid_on (X Y) : t.braid X Y :ₒ t.prod X Y ⟶ t.prod Y X
  braid_wire (X Y) : w.Has (t.braid X Y)
  braid_braid (X Y) : t.braid Y X ⊚ t.braid X Y = (t.prod X Y).id
  braid_prod (X Y Z) :
    t.braid (t.prod X Y) Z = t.right (t.braid X Z) Y ⊚ t.left X (t.braid Y Z)
  interchange {f g} : w.Has f → w.Has g →
    t.left f.tgt g ⊚ t.right f g.src = t.right f g.tgt ⊚ t.left f.src g
  slide {f} {Y : C.Ob} {V} : w.Has f → V ≤ Y.full →
    (t.right f Y).map (t.cyl f.src Y V) ≤ t.cyl f.tgt Y V

def RankTest (len : C.Cut → ℝ) : Prop :=
  ∀ ⦃X Y : C.Ob⦄ ⦃U V⦄, U ≤ X.full → V ≤ Y.full →
    len (t.rect X Y U V) = len U * len V

/-- Output specification. -/
structure Extended (w : Wires C) [C.Tensor] [C.Rectangle] : Prop where
  one : 1 = t.unit
  mul (X Y) : X * Y = t.prod X Y
  swap (X Y : C.Ob) : X.swap Y = t.braid X Y
  left (X : C.Ob) {g} : w.Has g → X.id * g = t.left X g
  right {f} (Y : C.Ob) : w.Has f → f * Y.id = t.right f Y
  cyl (X : C.Ob) {Y : C.Ob} {V} : V ≤ Y.full → X.full * V = t.cyl X Y V
  cylR {X : C.Ob} {U} (Y : C.Ob) : U ≤ X.full → U * Y.full = t.cylR X Y U
  rect {X Y : C.Ob} {U V} : U ≤ X.full → V ≤ Y.full → U * V = t.rect X Y U V

def HasExtension (w : Wires C) : Prop :=
  ∃ (_ : C.Tensor) (_ : C.Rectangle), C.PureRects ∧ t.Extended w

end Whiskering

end OAI.NumberTheory.BSD.RADCOM.Builder
