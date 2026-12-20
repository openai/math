module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Length
public import OAI.NumberTheory.BSD.RADCOM.Cat.Structural.Defs
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.DegDefs

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM
open Sheet OAI.NumberTheory.HeckeWeil.AR

structure Shell (G : Sheet) where
  F : Type 1
  Ok : F → Prop
  η : F → G.Ob
  plus : F → F → F
  ok_plus {A B} : Ok A → Ok B → Ok (plus A B)
  eta_plus (A B) : η (plus A B) = η A ⊞ η B

attribute [simp] Shell.eta_plus

variable {G : Sheet}

namespace Shell

structure Shapes (S : Shell G) where
  sub : S.F → G.Cut → S.F
  quot : S.F → G.Cut → S.F
  move : S.F → G.Arr → S.F

structure Box [G.Tensor] (S T R : Shell G) where
  box : S.F → T.F → R.F
  ok {A B} : S.Ok A → T.Ok B → R.Ok (box A B)
  eta_box (A B) : R.η (box A B) = S.η A * T.η B

attribute [simp] Box.eta_box

end Shell

structure Chart (S : Shell G) (V : Type*) where
  D : S.F → Deg G.Cut V

namespace Chart

variable {S T R : Shell G}

section Values
variable {V : Type*} (c : Chart S V)

abbrev Reg (A : S.F) : G.Cut → Prop := (c.D A).Reg
abbrev deg (A : S.F) : G.Cut → V := (c.D A).deg

def d (A : S.F) : V := c.deg A (S.η A).full

def map {W : Type*} (f : V → W) : Chart S W where
  D A := (c.D A).map f

/-- Agreement, including regularity even off valid frames. -/
def Same (c' : Chart S V) : Prop :=
  ∀ A, (c.D A).Same (c'.D A)

end Values

variable (c : Chart S ℝ)

structure Corr (c' : Chart T ℝ) (A : S.F) (B : T.F) (f : G.Arr) : Prop where
  ok_src : S.Ok A
  ok_tgt : T.Ok B
  on : f :ₒ S.η A ⟶ T.η B
  iso : f.Iso
  iff {X} : X ≤ (S.η A).full → (c.Reg A X ↔ c'.Reg B (f.map X))
  eq {X} : c.Reg A X → c'.deg B (f.map X) = c.deg A X

/-- Carrier isomorphism matching regular cuts and their degrees.
Need not have regular graph. -/
abbrev Match (A B : S.F) (f : G.Arr) := c.Corr c A B f

structure Rational (A B : S.F) (f : G.Arr) : Prop where
  ok_src : S.Ok A
  ok_tgt : S.Ok B
  on : f :ₒ S.η A ⟶ S.η B
  reg : c.Reg (S.plus A B) f.graph

def pole (A B : S.F) (f : G.Arr) : ℝ :=
  c.d A - c.deg (S.plus A B) f.graph

structure Integral (A B : S.F) (f : G.Arr) : Prop extends c.Rational A B f where
  pole_eq : c.pole A B f = 0

/-- Integral with degree-additivity across kernel and image. -/
structure Tight (A B : S.F) (f : G.Arr) : Prop extends c.Integral A B f where
  deg_ker_im : c.deg A f.ker + c.deg B f.im = c.d A

/-- Isometry: equivalently iso integral with integral inverse. -/
structure Isom (A B : S.F) (f : G.Arr) : Prop extends c.Tight A B f where
  iso : f.Iso

/-- Basic axioms on direct sums, supermodularity and identities. -/
structure Law : Prop where
  ok {A X} : c.Reg A X → S.Ok A
  le {A X} : c.Reg A X → X ≤ (S.η A).full
  full {A} : S.Ok A → c.Reg A (S.η A).full
  law {A} : S.Ok A → (c.D A).Law
  reg_box_iff {A B X Y} : S.Ok A → S.Ok B → X ≤ (S.η A).full → Y ≤ (S.η B).full →
    (c.Reg (S.plus A B) ((S.η A).box (S.η B) X Y) ↔ c.Reg A X ∧ c.Reg B Y)
  deg_box {A B X Y} : c.Reg A X → c.Reg B Y →
    c.deg (S.plus A B) ((S.η A).box (S.η B) X Y) = c.deg A X + c.deg B Y
  match_swap {A B} : S.Ok A → S.Ok B →
    c.Match (S.plus A B) (S.plus B A) ((S.η A).plusSwap (S.η B))
  match_assoc {A B C} : S.Ok A → S.Ok B → S.Ok C →
    c.Match (S.plus (S.plus A B) C) (S.plus A (S.plus B C))
      ((S.η A).plusAssoc (S.η B) (S.η C))
  match_swap23 {A B C} : S.Ok A → S.Ok B → S.Ok C →
    c.Match (S.plus A (S.plus B C)) (S.plus A (S.plus C B))
      ((S.η A).id ⊞ (S.η B).plusSwap (S.η C))
  integral_id {A} : S.Ok A → c.Integral A A (S.η A).id

/-- Support for regular intervals and arbitrary carrier-isomorphic
reframing. Separate from (and used in conjunction with) `Law`.
All typings and validity of frames are part of the arrow properties. -/
structure Full [G.Ab] (q : S.Shapes) : Prop where
  incl {A X} : c.Reg A X → c.Tight (q.sub A X) A ((S.η A).incl X)
  proj {A X} : c.Reg A X → c.Tight A (q.quot A X) ((S.η A).proj X)
  move {A} {f : G.Arr} : S.Ok A → f.src = S.η A → f.Iso → c.Isom A (q.move A f) f

/-- Closedness for a lawful chart. -/
def Closed [G.Length] : Prop :=
  ∀ ⦃A⦄, S.Ok A → (c.D A).Good

def slope [G.Length] (A : S.F) : SLaw := (c.D A).slope

section Tensor

variable [G.Length] [G.Tensor] [G.Rectangle]

/-- Compatibility with a product. We call `X * Y` a
rectangle, and two rectangles of the form `X * Y'`, `X' * Y` strips within
it. (By contrast `Ob.box` on cuts denotes *direct sum*.) -/
structure Boxed (c' : Chart T ℝ) (e : Chart R ℝ) (P : S.Box T R) : Prop where
  reg_mul {A B X Y} : c.Reg A X → c'.Reg B Y → e.Reg (P.box A B) (X * Y)
  deg_mul {A B X Y} : c.Reg A X → c'.Reg B Y →
    e.deg (P.box A B) (X * Y) = c.deg A X * len Y + len X * c'.deg B Y
  strips {A B X X' Y Y'} : c.Reg A X' → c.Reg A X → X' ≤ X →
    c'.Reg B Y' → c'.Reg B Y → Y' ≤ Y →
    e.deg (P.box A B) (X' * Y') + e.deg (P.box A B) (X' * Y ⊔ X * Y') =
      e.deg (P.box A B) (X' * Y) + e.deg (P.box A B) (X * Y')
  plusMul {A B C} : S.Ok A → S.Ok B → T.Ok C →
    e.Match (P.box (S.plus A B) C) (R.plus (P.box A C) (P.box B C))
      ((S.η A).plusMul (S.η B) (T.η C))
  mulPlus {A B C} : S.Ok A → T.Ok B → T.Ok C →
    e.Match (P.box A (T.plus B C)) (R.plus (P.box A B) (P.box A C))
      ((S.η A).mulPlus (T.η B) (T.η C))

/-- Chart with coherent unit, symmetry, associativity. -/
structure Monoidal (P : S.Box S S) (I : S.F) : Prop extends c.Boxed c c P where
  ok : S.Ok I
  eta : S.η I = 1
  left {A} : S.Ok A → c.Isom (P.box I A) A (S.η A).id
  right {A} : S.Ok A → c.Isom (P.box A I) A (S.η A).id
  swap {A B} : S.Ok A → S.Ok B →
    c.Isom (P.box A B) (P.box B A) ((S.η A).swap (S.η B))
  assoc {A B C} : S.Ok A → S.Ok B → S.Ok C →
    c.Isom (P.box (P.box A B) C) (P.box A (P.box B C)) (S.η A * S.η B * S.η C).id

end Tensor
end Chart
end OAI.NumberTheory.BSD.RADCOM
