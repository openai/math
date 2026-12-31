module

public import OAI.Tactic.FiniteModel.Basic

/-!
# The two Ribbon tests

One test classifies the local configuration. A second proves the base case and induction step
for widening the ribbon. Each test records coincidences between two windows, including when
they overlap or wrap around.

This file gives the pure logical specification of both tests. Downstream
the proof has independent parts: (1) deriving rules for any actual geometry,
using the conclusions to do induction along a chain; (2) proving the required
implications by checked computation.
-/

open OAI.Tactic

@[expose] public section

namespace OAI.Geometry.PlaneColoring.Cover.Ribbon.Grid

open FiniteModel

abbrev I := BitVec 5 -- two windows [0,16) and [16,32), centers 8 and 24
abbrev C := BitVec 3 -- colors [0,6)
abbrev Tag := BitVec 2 -- pair label: 0 narrow P, 1 wide R, 2 outside J

/-- `k` steps forward won't leave the window (used for small `k`). -/
def safe (k i : I) : Prop := i < 16 - k ∨ (16 ≤ i ∧ i < 0 - k)

def inner (i : I) : Prop := safe 2 (i-1)

def nbr (i u : I) : Prop := (u = i+1 ∧ safe 1 i) ∨ (i = u+1 ∧ safe 1 u)

def lo (i j : I) := if i ≤ j then i else j
def hi (i j : I) := if i ≤ j then j else i

structure Sig (s : Stage) where
  inPair : s.Slot → I → Tag → C → Prop
  meet : s.Slot → I → I → Tag → Tag → Prop
  dbl : s.Slot → I → Prop
  pos : s.Slot → I → Prop
  gray : s.Slot → I → Prop
  alt : s.Slot → Prop
  prev : s.Slot → Prop
  shaft : s.Slot → I → I → Prop
  front : s.Slot → I → I → Prop
  -- symmetric atoms used through sorted wrappers
  lt' : s.Slot → I → I → Prop
  gt' : s.Slot → I → I → Prop
  plus' : s.Slot → I → I → Prop
  same' : s.Slot → I → I → Prop
  eqK' : s.Slot → I → I → Prop
  n' : s.Slot → I → I → Prop
  w' : s.Slot → I → I → Prop
  large' : s.Slot → I → I → Prop

namespace Sig

variable {s : Stage} (x : Sig s) (a : s.Slot)

def lt (i j : I) := x.lt' a (lo i j) (hi i j)
def gt (i j : I) := x.gt' a (lo i j) (hi i j)
def plus (i j : I) := x.plus' a (lo i j) (hi i j)
def same (i j : I) := x.same' a (lo i j) (hi i j)
def eqK (i j : I) := x.eqK' a (lo i j) (hi i j)
def n (i j : I) := x.n' a (lo i j) (hi i j)
def w (i j : I) := x.w' a (lo i j) (hi i j)
def large (i j : I) := x.large' a (lo i j) (hi i j)

def P (i : I) := x.inPair a i 0
def R (i : I) := x.inPair a i 1
def J (i : I) := x.inPair a i 2

def pp (i j : I) := x.meet a (lo i j) (hi i j) 0 0
def rr (i j : I) := x.meet a (lo i j) (hi i j) 1 1
def pr (i j : I) := x.meet a i j 0 1
def pj (i j : I) := x.meet a i j 0 2
def rj (i j : I) := x.meet a i j 1 2
def pm (i j : I) := x.pp a i j ∨ x.pr a i j

def bend (i : I) := ¬(x.pos a (i-1) ↔ x.pos a i)

def ordinary (i j : I) :=
  ¬x.n a i j ∧ ¬x.shaft a i j ∧ ¬x.shaft a j i

def visible (i j : I) :=
  x.dbl a i → ¬x.gt a (i-1) j ∧ ¬x.gt a (i+1) j

def bracket (i j : I) :=
  (¬x.lt a (i-1) j ∨ ¬x.lt a (i+1) j) ∧
  (¬x.gt a (i-1) j ∨ ¬x.gt a (i+1) j)

def stripe (u p q v : I) :=
  x.pr a q u ∧ x.pj a q u ∧
    (x.dbl a u → ¬x.dbl a v ∧
      (∃ c, c < 6 ∧ x.P a q c ∧ x.R a u c ∧ ¬x.J a v c) ∧
      (∃ c, c < 6 ∧ x.P a u c ∧ ¬x.P a p c ∧ ¬x.J a v c))

/-- Ribbon induction claim for a pair. -/
def good (i j : I) :=
  x.plus a i j ↔ ¬(x.gray a i ∧ ¬x.gray a j)

end Sig

structure Rules {s : Stage} (x : Sig s) : Prop where
  /- Palette -/
  partition (i : I) (c : C) : s.All fun a =>
    ¬x.J a i c ↔ x.P a i c ∨ x.R a i c
  exclusive (i : I) (c : C) : s.All fun a => ¬(x.P a i c ∧ x.R a i c)
  lower (i : I) (t : Tag) (c : C) : s.All fun a =>
    ∃ d, d < 6 ∧ d ≠ c ∧ x.inPair a i t d
  upper (i : I) (t : Tag) (c d e : C) : c < d → d < e → e < 6 → s.All fun a =>
    ¬(x.inPair a i t c ∧ x.inPair a i t d ∧ x.inPair a i t e)
  meet (i j : I) (t u : Tag) : s.All fun a =>
    x.meet a i j t u ↔ ∃ c, c < 6 ∧ x.inPair a i t c ∧ x.inPair a j u c
  normalize : s.All fun a =>
    x.P a 8 0 ∧ x.P a 8 1 ∧ x.R a 8 2 ∧ x.R a 8 3 ∧
    x.P a 9 0 ∧ x.P a 9 2 ∧ x.J a 9 5 ∧ x.J a 8 5

  /- Single-window steps -/
  edge (i : I) : safe 1 i → s.All fun a =>
    x.n a i (i+1) ∧ ((x.dbl a i ∨ x.dbl a (i+1)) → x.pos a i)
  skip (i : I) : safe 2 i → s.All fun a =>
    x.lt a i (i+2) ∧ ¬x.same a i (i+2)
  triple (i : I) : safe 3 i → s.All fun a =>
    ¬x.same a i (i+3) ∧
    (x.pos a (i+1) → x.lt a i (i+3)) ∧ (¬x.pos a (i+1) → x.gt a i (i+3))
  starP (i : I) (c : C) : inner i → s.All fun a =>
    x.P a i c → ((x.P a (i-1) c ↔ x.P a (i+1) c) ↔ ¬x.bend a i)
  starR (i : I) (c : C) : inner i → s.All fun a =>
    x.R a i c → ((x.P a (i-1) c ↔ x.P a (i+1) c) ↔ x.bend a i)
  gray (i : I) : inner i → s.All fun a =>
    (x.gray a i ↔ x.pos a i) ↔ x.bend a i ∨ x.bend a (i+1)
  stripe (u : I) : safe 4 u → s.All fun a =>
    x.bend a (u+2) → ¬x.same a u (u+4) →
      x.stripe a u (u+1) (u+3) (u+4) → ¬x.stripe a (u+4) (u+3) (u+1) u

  /- Aliasing -/
  refl (i : I) : s.All fun a => x.eqK a i i
  shift (i j : I) : safe 1 i → safe 1 j → s.All fun a =>
    x.eqK a i j ↔ x.eqK a (i+1) (j+1)
  six (i : I) : safe 6 i → s.All fun a => ¬x.eqK a i (i+6)
  coarser (i j : I) : s.All fun a => x.eqK a i j → x.same a i j
  single (i j : I) : s.All fun a => x.same a i j → ¬x.dbl a i → x.eqK a i j
  zero (i j : I) : s.All fun a => x.same a i j → x.lt a i j
  congr (i j k : I) : s.All fun a => x.same a i j → x.plus a i k → x.plus a j k

  /- Distances, ties -/
  near (i j : I) : s.All fun a => x.lt a i j → x.plus a i j
  far (i j : I) : s.All fun a => x.gt a i j → ¬x.plus a i j
  narrow (i j : I) : s.All fun a => x.n a i j →
    ¬x.gt a i j ∧ ¬x.plus a i j ∧ x.pp a i j ∧ x.pr a i j
  crystal (i j : I) : s.All fun a => x.shaft a i j →
    ¬x.gt a i j ∧ ¬x.plus a i j ∧ ¬x.pp a i j ∧ ¬x.pj a i j ∧ ¬x.pr a j i
  wide (i j : I) : s.All fun a => x.w a i j →
    ¬x.lt a i j ∧ ¬x.gt a i j ∧ x.rr a i j ∧ x.pr a i j ∧ x.pj a i j
  quiet (i j : I) : s.All fun a =>
    ¬x.lt a i j → ¬x.gt a i j → x.ordinary a i j → ¬x.w a i j →
      x.pj a i j ∧ x.rj a i j
  backside (i j : I) : inner i → s.All fun a =>
    x.n a i j → ¬x.same a (i-1) j → ¬x.same a (i+1) j →
      x.dbl a i ∧ x.gt a (i-1) j ∧ x.gt a (i+1) j
  shaft_one (i j u : I) : s.All fun a =>
    x.shaft a i j → x.n a i u → x.gt a u j
  shaft_two (i j u v : I) : s.All fun a =>
    x.shaft a i j → x.n a i u → x.n a j v → x.gt a u v
  front (i j u : I) : nbr i u → s.All fun a =>
    ¬x.same a i j → x.pm a i j → x.ordinary a u j →
      ((x.front a i j ↔ x.plus a u j) ↔ ¬x.w a u j ∨ x.pp a i j) ∧
      (x.w a u j → ¬x.pp a i j → x.pj a i j)

  /- Crossings -/
  crossed (i j : I) : s.All fun a =>
    x.pr a i j → x.pj a i j → x.rj a i j →
    x.pr a j i → x.pj a j i → x.rj a j i →
      x.large a i j
  triangle (i j k : I) : s.All fun a =>
    x.large a i j → x.lt a i k → x.gt a j k
  pin (i j : I) : inner i → inner j → s.All fun a =>
    ¬x.gt a i j → x.visible a i j → x.visible a j i →
      ¬x.pm a i j → x.rr a i j →
        x.bracket a i j ∧ x.bracket a j i

  /- Hypotheses available during induction -/
  alt (i : I) : safe 1 i → s.All fun a =>
    x.alt a → ¬(x.gray a i ↔ x.gray a (i+1))
  prev (i j : I) : i < 16 → 16 ≤ j → j = i+15 ∨ j = i+14 → s.All fun a =>
    x.prev a → x.good a i j

def Query {s : Stage} (x : Sig s) : Prop :=
  s.Check 2 (fun _ => 0) (fun _ => 0) (fun _ => True) fun r a =>
    if r = 0 then (x.gray a 7 ↔ x.gray a 9)
    else
      x.alt a →
      (x.eqK a 11 22 ∨ x.eqK a 11 21 ∨ x.prev a) →
      x.good a 8 24

/-- The exact finite check required. -/
def Valid : Prop := ∀ {s : Stage} (x : Sig s), Rules x → Query x

end OAI.Geometry.PlaneColoring.Cover.Ribbon.Grid
