module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Defs
public import OAI.NumberTheory.BSD.RADCOM.Cat.Length

/-!
# Prices for a small quiver in a sheet

Arrows on sum trees, built syntactically from the edges of the quiver,
give numerical tests on representations: the rank of the arrow.
This is a convenient variant of PP prices. Wire ranks are unconditionally
superadditive on short exact sequences, and all cut-term ranks are linear
combinations of wire ranks (by projection-of-kernel normal form).

For generating the PP sheet, we assume a zero lane occurs among
the vertices. (No need to choose it coherently.)

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C06.PP

open OAI.NumberTheory.HeckeWeil.AR Sheet

set_option autoImplicit false

/-- A small quiver. -/
structure Shape where
  Lane : Type
  Edge : Lane → Lane → Type

/-- Representation (data). -/
@[ext] structure Rep (Q : Shape) (C : Sheet) where
  ob : Q.Lane → C.Ob
  arr {x y} : Q.Edge x y → C.Arr

variable {Q : Shape} {C D : Sheet}

/-- Well-typed. -/
def Rep.Valid (e : Rep Q C) : Prop :=
  ∀ ⦃x y⦄ (p : Q.Edge x y), e.arr p :ₒ e.ob x ⟶ e.ob y

/-- Morphism of representations; assumed well-typed separately. -/
structure Rep.Hom (e d : Rep Q C) (f : Q.Lane → C.Arr) : Prop where
  on (x) : f x :ₒ e.ob x ⟶ d.ob x
  nat ⦃x y⦄ (p : Q.Edge x y) : d.arr p ⊚ f x = f y ⊚ e.arr p

def Rep.map (e : Rep Q C) (F : C.Map D) : Rep Q D where
  ob x := F.ob (e.ob x)
  arr p := F.arr (e.arr p)

instance : HasPlus (Rep Q C) where
  plus e d := { ob x := e.ob x ⊞ d.ob x, arr p := e.arr p ⊞ d.arr p }

inductive Tree (Q : Shape) : Type
  | leaf (x : Q.Lane)
  | plus (X Y : Tree Q)

inductive Wire : Tree Q → Tree Q → Type
  | edge {x y} : Q.Edge x y → Wire (.leaf x) (.leaf y)
  | id (X) : Wire X X
  | fst (X Y) : Wire (.plus X Y) X
  | snd (X Y) : Wire (.plus X Y) Y
  | inl (X Y) : Wire X (.plus X Y)
  | inr (X Y) : Wire Y (.plus X Y)
  | zero (X Y) : Wire X Y
  | neg {X Y} : Wire X Y → Wire X Y
  | add {X Y} : Wire X Y → Wire X Y → Wire X Y
  | comp {X Y Z} : Wire Y Z → Wire X Y → Wire X Z

structure Test (Q : Shape) where
  src : Tree Q
  tgt : Tree Q
  wire : Wire src tgt

namespace Rep

variable (e : Rep Q C)

def obj : Tree Q → C.Ob
  | .leaf x => e.ob x
  | .plus X Y => obj X ⊞ obj Y

def eval : ∀ {X Y : Tree Q}, Wire X Y → C.Arr
  | _, _, .edge p => e.arr p
  | _, _, .id X => (e.obj X).id
  | _, _, .fst X Y => (e.obj X).fst (e.obj Y)
  | _, _, .snd X Y => (e.obj X).snd (e.obj Y)
  | _, _, .inl X Y => (e.obj X).inl (e.obj Y)
  | _, _, .inr X Y => (e.obj X).inr (e.obj Y)
  | _, _, .zero X Y => (e.obj X).zero (e.obj Y)
  | _, _, .neg f => - eval f
  | _, _, .add f g => eval f + eval g
  | _, _, .comp f g => eval f ⊚ eval g

/-- A numerical test. -/
def cost [C.Length] (t : Test Q) : ℝ := len (e.eval t.wire)

end Rep

structure Free {R B : Sheet} [R.Length] [B.Length]
    (e : Rep Q R) (b : Rep Q B) : Prop where
  valid : b.Valid
  cost (t) : b.cost t = e.cost t
  spans (S : B.Ob) : ∃ X P i p,
    (i :ₒ P ⟶ b.obj X) ∧ i.Mono ∧ (p :ₒ P ⟶ S) ∧ p.Epi
  extend {D : Sheet} [D.Ab] [D.Length] [D.Ranked] {d : Rep Q D}
      (valid : d.Valid) (k : ℝ) (costs : ∀ t, d.cost t = k * e.cost t) :
    ∃ (F : B.Map D) (_ : F.Total) (_ : F.PP), b.map F = d ∧
      ∀ S, (F.ob S).rk = k * S.rk
  trans {D : Sheet} [D.Ab] (F G : B.Map D)
      [F.Total] [F.PP] [G.Total] [G.PP]
      {m} (hm : (b.map F).Hom (b.map G) m) :
    ∃ η : F.Trans G, ∀ x, η.app (b.ob x) = m x
  trans_ext {D : Sheet} {F G : B.Map D}
      [F.Total] [F.PP] [G.Total] [G.PP]
      {η θ : F.Trans G}
      (agree : ∀ x, η.app (b.ob x) = θ.app (b.ob x)) : η = θ

end OAI.NumberTheory.BSD.RADCOM.C06.PP
