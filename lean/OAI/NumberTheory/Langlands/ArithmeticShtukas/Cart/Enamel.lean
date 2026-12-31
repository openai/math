module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Machine

/-!
# Enamel

An `Enamel` specifies compatibility across an expansion from one machine year to
a family of years. It relates pairs of cars, with closure under the operations used
in forming grid arrows. It also applies to a year:year comparison (`I=Unit`).

Similar to `LatticeModifications.Lens.Grade` from this library, but **doesn't** ask that the
carriers of
the coefficient rings themselves cross a lens. Only auxiliary factors must match.
Indeed we want to allow coefficient change by **multiplicative maps**, not just by
multiplicative isomorphisms. Moreover it can happen that matching is only available
in a subgroup of degrees (e.g. those supported on a specific slate of tokens);
then relate only zero cars outside the subgroup.

On top of car-level matching we automatically get entry-level and matrix-level
matching with good closure properties, just as for lenses.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart
open LatticeModifications PIT
open scoped Ac

variable {I : Type} {B : Bench} {B' : I → Bench}
variable {R : Graded B.N Grade} {R' : ∀ i, Graded (B' i).N Grade}

structure Enamel (R : Graded B.N Grade) (R' : ∀ i, Graded (B' i).N Grade) where
  Cross : B.N → (∀ i, (B' i).N) → Prop
  unit : Cross (tUnit _) (fun _ => tUnit _)
  tensor {X X' Y Y'} : Cross X X' → Cross Y Y' →
    Cross (X ⊗ₒ Y) (fun i => X' i ⊗ₒ Y' i)
  Mate {g X X' Y Y'} : Cross X X' → Cross Y Y' →
    Car R B.A g X Y → (∀ i, Car (R' i) (B' i).A g (X' i) (Y' i)) → Prop
  id {X X'} (x : Cross X X') :
    Mate x x (Car.pure _ _ (aid _)) (fun _ => Car.pure _ _ (aid _))
  zero {X X' Y Y'} (x : Cross X X') (y : Cross Y Y') (g) :
    Mate (g := g) x y 0 (fun _ => 0)
  add {g X X' Y Y'} {x : Cross X X'} {y : Cross Y Y'} {f f' h h'} :
    Mate (g := g) x y f f' → Mate x y h h' → Mate x y (f + h) (fun i => f' i + h' i)
  smul {g X X' Y Y'} {x : Cross X X'} {y : Cross Y Y'} {f f'} (q : ℚ) :
    Mate (g := g) x y f f' → Mate x y (q • f) (fun i => q • f' i)
  thenTo {a b c X X' Y Y' Z Z'} {x : Cross X X'} {y : Cross Y Y'} {z : Cross Z Z'}
    {f f' h h'} (e : a + b = c) :
    Mate x y f f' → Mate y z h h' → Mate x z (f.thenTo h e)
      (fun i => (f' i).thenTo (h' i) e)
  whiskL {g X X' Y Y' Z Z'} {x : Cross X X'} {y : Cross Y Y'} (z : Cross Z Z') {f f'} :
    Mate (g := g) x y f f' → Mate (tensor z x) (tensor z y)
      (f.whiskL Z) (fun i => (f' i).whiskL (Z' i))
  whiskR {g X X' Y Y' Z Z'} {x : Cross X X'} {y : Cross Y Y'} (z : Cross Z Z') {f f'} :
    Mate (g := g) x y f f' → Mate (tensor x z) (tensor y z)
      (f.whiskR Z) (fun i => (f' i).whiskR (Z' i))

namespace Enamel

open CategoryTheory.Langlands

variable (E : Enamel R R')

-- Following the pattern in LatticeModifications.Lens.LensGrade.
/-- A paired atom. -/
structure Atom where
  g : Grade
  aux : B.N
  aux' : ∀ i, (B' i).N
  cross : E.Cross aux aux'

/-- A paired packet. -/
structure Pkt where
  idx : Fidx
  term : idx → E.Atom

namespace Atom

variable {E} (x y : E.Atom)

@[instance_reducible]
def left : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Atom B.N Grade := ⟨x.g, x.aux⟩

@[instance_reducible]
def right (i : I) : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Atom (B' i).N Grade := ⟨x.g, x.aux' i⟩

@[instance_reducible]
def mul : E.Atom where
  g := x.g + y.g
  aux := x.aux ⊗ₒ y.aux
  aux' i := x.aux' i ⊗ₒ y.aux' i
  cross := E.tensor x.cross y.cross

end Atom

namespace Pkt

variable {E} (p q : E.Pkt)

@[instance_reducible]
def left : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Pkt B.N Grade := ⟨p.idx, fun k => (p.term k).left⟩

@[instance_reducible]
def right (i : I) : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Pkt (B' i).N Grade := ⟨p.idx, fun k => (p.term k).right i⟩

@[instance_reducible]
def single (x : E.Atom) : E.Pkt := ⟨.one, fun _ => x⟩

@[instance_reducible]
def mul : E.Pkt :=
  ⟨.prod p.idx q.idx, fun ij => (p.term ij.1).mul (q.term ij.2)⟩

end Pkt

@[instance_reducible]
def Atom.unit (E : Enamel R R') : E.Atom := ⟨0, _, _, E.unit⟩

@[instance_reducible]
def Pkt.unit (E : Enamel R R') : E.Pkt := .single (.unit E)

def EntMate (x y : E.Atom)
    (f : Ent R B.A x.left y.left) (f' : ∀ i, Ent (R' i) (B' i).A (x.right i) (y.right i)) :
    Prop :=
  E.Mate x.cross y.cross f f'

def MatMate (p q : E.Pkt)
    (f : Mat R B.A p.left q.left) (f' : ∀ i, Mat (R' i) (B' i).A (p.right i) (q.right i)) :
    Prop :=
  ∀ j k, E.EntMate (p.term j) (q.term k) (f.at j k) (fun i => (f' i).at j k)

/-- The packets pair (including the precise indexing sets and grade labels). -/
inductive Wrapped : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Pkt B.N Grade → (∀ i, _root_.OAI.NumberTheory.Langlands.LatticeModifications.Pkt (B' i).N Grade) → Prop
  | mk (p : E.Pkt) : Wrapped p.left p.right

/-- The matrices pair. -/
inductive Matched : {p q : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Pkt B.N Grade} → {p' q' : ∀ i, _root_.OAI.NumberTheory.Langlands.LatticeModifications.Pkt (B' i).N Grade} →
    Mat R B.A p q → (∀ i, Mat (R' i) (B' i).A (p' i) (q' i)) → Prop
  | mk {p q : E.Pkt} {f f'} : E.MatMate p q f f' → Matched f f'

variable {E}

/-- Paired atoms are determined by both sides. -/
theorem Atom.ext {x y : E.Atom} (h : x.left = y.left) (h' : x.right = y.right) :
    x = y := by
  have hg : x.g = y.g := congrArg _root_.OAI.NumberTheory.Langlands.LatticeModifications.Atom.g h
  have ha : x.aux = y.aux := congrArg _root_.OAI.NumberTheory.Langlands.LatticeModifications.Atom.aux h
  have hb : x.aux' = y.aux' := congrArg (fun f => fun i => (f i).aux) h'
  rcases x; rcases y
  cases hg; cases ha; cases hb; rfl

/-- Paired packets are determined by both sides. -/
theorem Pkt.ext {p q : E.Pkt} (h : p.left = q.left) (h' : p.right = q.right) :
    p = q := by
  rcases p with ⟨idx, ps⟩
  rcases q with ⟨jdx, qs⟩
  have : idx = jdx := congrArg _root_.OAI.NumberTheory.Langlands.LatticeModifications.Pkt.idx h
  subst jdx
  congr 1
  funext j
  apply Atom.ext
  · exact congrFun (eq_of_heq (_root_.OAI.NumberTheory.Langlands.LatticeModifications.Pkt.mk.inj h).2) j
  · funext i
    exact congrFun (eq_of_heq (_root_.OAI.NumberTheory.Langlands.LatticeModifications.Pkt.mk.inj (congrFun h' i)).2) j

variable {p q : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Pkt B.N Grade} {p' q' : ∀ i, _root_.OAI.NumberTheory.Langlands.LatticeModifications.Pkt (B' i).N Grade}
variable {f : Mat R B.A p q} {f' : ∀ i, Mat (R' i) (B' i).A (p' i) (q' i)}

theorem Matched.src (h : E.Matched f f') : E.Wrapped p p' := by
  cases h; exact .mk _

theorem Matched.dst (h : E.Matched f f') : E.Wrapped q q' := by
  cases h; exact .mk _

private theorem expressed (h : E.Matched f f')
    (a b : E.Pkt) (hp : p = a.left) (hq : q = b.left)
    (hp' : p' = a.right) (hq' : q' = b.right) :
    E.MatMate a b (hp ▸ hq ▸ f) (hp' ▸ hq' ▸ f') := by
  cases h
  have ha := Pkt.ext hp hp'
  have hb := Pkt.ext hq hq'
  subst a b
  assumption

/-- When paired packets are manifested explicitly, matching can be read entrywise. -/
theorem matched_iff (a b : E.Pkt) {f : Mat R B.A a.left b.left}
    {f' : ∀ i, Mat (R' i) (B' i).A (a.right i) (b.right i)} :
    E.Matched f f' ↔ E.MatMate a b f f' :=
  ⟨fun h => expressed h a b rfl rfl rfl rfl, .mk⟩

end Enamel

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart
