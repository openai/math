module

public import OAI.Geometry.PlaneColoring.Fan.Schema

/-!
# Clauses for the parity classification

An extension of Fan, in layers. We prove nine exclusions. The families of
clauses are scoped to contiguous ranges of them. Each targets a particular
geometrically impossible configuration (see also Scene). Here are indices of
exclusions and number of phases.

* 0 (1): a flip under no blockers, at four
* 1 (1): blocker graph of a five-counterexample not of required shape
* 2 (1): a word with neither uniform parity nor a crossing pattern
* 3 (1), 4 (3): pattern crossing, Case X
* 5 (1), 6 (2): isolated flip, Case U
* 7 (2), 8 (2): anchor with mate, Case U

For both kinds of Case U (changes of parity), we have divided into an easy
and a hard test according to the two samples at the anchor. The hard tests
(6 and 8) use the extra phase machinery: the second phase can move depending
on the monadic slot.
-/

open OAI.Tactic

@[expose] public section

namespace OAI.Geometry.PlaneColoring.Parity.Circuit

open FiniteModel Fan Fan.Schema

def one : Lot := 41
def two : Lot := 42
def three : Lot := 43
def hard : Lot := 0x8000012a  -- two phases, second can move, monadic

def lot (r : Row) : Lot :=
  if r = 4 then three
  else if r = 6 ∨ r = 8 then hard
  else if r = 7 then two
  else one

def extra (l : Lot) : Bool := l.msb
def last (l : Lot) : J := h l - 1

/-! ### Common formulas

Colors 0–5 for A through F. Positions k index/cycle modulo six. Phase
indices j also 0-based. Senses false (left), true (right).
-/

def up (k : J) : J := if k = 5 then 0 else k+1
def down (k : J) : J := if k = 0 then 5 else k-1
def opp (k : J) : J := if k < 3 then k+3 else k-3
def odd (k : J) : Bool := k.getLsbD 0
def adj (k : J) (rev : Bool) : J := if rev then down k else up k

def IsFive (a b c d e : C) : Prop :=
  a < 6 ∧ b < 6 ∧ c < 6 ∧ d < 6 ∧ e < 6 ∧
    single a ||| single b ||| single c ||| single d ||| single e = 31

/-- Pairs form part of a path or triangle-plus-edge. -/
def Layout (g : C → C → Prop) (a b c d e : C) : Prop :=
  ¬ g a d ∧ ¬ g b d ∧ ¬ g a e ∧ ¬ g b e ∧ ¬ g c e ∧ ¬ (g a c ∧ g c d)

/-- f = positions reading F; force at least two, all of parity b. -/
def Uniform (f : J → Prop) (b : Bool) : Prop :=
  ∀ k, k < 6 ∧ odd k ≠ b → ¬ f k ∧ (f (down k) ∨ f (up k))

def Full (f : J → Prop) (b : Bool) : Prop :=
  ∀ k, k < 6 ∧ odd k = b → f k

/-- Patterns of the form F D · F D · -/
def Pattern (a : J → C → Prop) (k : J) (rev : Bool) : Prop :=
  a k 5 ∧ a (opp k) 5 ∧ a (adj k rev) 3 ∧ a (opp (adj k rev)) 3

def Agree (f g : C → Prop) : Prop :=
  ∀ c, c < 6 → (f c ↔ g c)

/-! ### The static cases -/

structure Static (s : Stage) extends Fan.Sig s

structure StaticRules {s : Stage} (x : Static s) : Prop where
  prev : Fan.Rules x.toSig

  four_center : s.In 0 0 →
    s.All fun i => Exactly 15 (x.M i rootV)
  four_empty (p : Mask) : s.In 0 0 → 2 ≤ p.card →
    s.All fun i => ¬ x.G i rootV p
  four_flip : s.In 0 0 →
    s.All fun i => AnyColor fun c =>
      x.railH i rootV (dir 0 0) false c ∧ ¬ x.A i rootV (dir 0 0) true c

  -- Common to all five cases. At the center assert M = ABCDE and failure of
  -- the main path/pentagon conclusion; elsewhere require a blocker from four.
  four_blocker (v : V) : s.In 1 8 →
    s.All fun i => x.m i v 4 → ∃ p, multi s.lot p ∧ x.G i v p
  five_center : s.In 1 8 →
    s.All fun i => Exactly 31 (x.M i rootV)
  five_path (a b c d e : C) : s.In 1 8 → IsFive a b c d e →
    s.All fun i =>
      x.G i rootV (pair a b) → x.G i rootV (pair b c) →
      x.G i rootV (pair c d) → x.G i rootV (pair d e) →
      ¬ x.G i rootV (pair a e) ∧ (Contains 31 (x.solid i rootV) → x.E i rootV (pair a e))

  no_layout (a b c d e : C) : s.In 1 1 → IsFive a b c d e →
    s.All fun i => ¬ Layout (fun u v => x.G i rootV (pair u v)) a b c d e

  laid_out : s.In 2 4 →
    s.All fun i => Layout (fun u v => x.G i rootV (pair u v)) 0 1 2 3 4

  no_uniform (b : Bool) : s.In 2 2 →
    s.All fun i => ¬ Uniform (fun k => x.A i rootV (dir k 0) false 5) b
  no_pattern (k : J) (rev : Bool) : s.In 2 2 → k < 6 →
    s.All fun i => ¬ Pattern (fun l => x.A i rootV (dir l 0) false) k rev

  -- First and last phases of pattern crossing (possibly the same).
  cross_first : s.In 3 4 →
    s.All fun i =>
      Pattern (fun k => x.railH i rootV (dir k 0) false) 0 false ∧
      ¬ Pattern (fun k => x.A i rootV (dir k 0) true) 0 false
  cross_last : s.In 3 4 →
    s.All fun i =>
      Pattern (fun k => x.railH i rootV (dir k (last s.lot)) true) 5 false ∧
      ¬ Pattern (fun k => x.A i rootV (dir k (last s.lot)) false) 5 false
  cross_rotate : s.In 3 4 →
    s.All fun i => x.A i rootV (dir 3 0) true 5 → x.A i rootV (dir 0 0) true 5

  -- Three phases. If the samples between endpoint phases differ at position
  -- three, the middle phase firmly sees the earlier letter on the left,
  -- and has a sample changing it on the right.
  cross_middle : s.In 4 4 →
    s.All fun i =>
      let f := x.A i rootV (dir 3 0) true
      ¬ Agree f (x.A i rootV (dir 3 2) false) →
      (∀ c, c < 6 →
        (f c → x.railH i rootV (dir 3 1) false c) ∧
        (¬ f c → ¬ x.railY i rootV (dir 3 1) false c)) ∧
      ¬ Agree f (x.A i rootV (dir 3 1) true)

/-! ### At an anchor -/

/-- Table of selected pairs (λ,μ) that go to the hard tests. Bytes, low first,
encode masks for the letters; pad each word to eight positions with zero.
Completeness doesn't require interpreting this table: it only drives case
division. Obtained experimentally. -/
def selected (r : J) : BitVec 128 :=
  if r = 0 then 0x20120512200300000c2005200c03 else
  if r = 1 then 0x05122003201200000c2005200c03 else
  if r = 2 then 0x20032012051200000c2005200c03 else
  if r = 3 then 0x200520030c0300000c2005200c03 else
  if r = 4 then 0x200c20030c0300000c2003200c03 else
  if r = 5 then 0x201420030c030000142003200c03 else
  if r = 6 then 0x200c2014200c0000142003200c03 else
  0x200c20110c0300000c2011200c03

def tableBit (r : J) (t : Bool) (k : J) (c : C) : Bool :=
  (selected r).getLsbD (BitVec.ofBool t ++ k ++ c).toNat

def Difficult (f : Bool → J → C → Prop) : Prop :=
  ∃ r, ∀ u : Bool × J × C, u.2.1 < 6 ∧ u.2.2 < 6 →
    if tableBit r u.1 u.2.1 u.2.2 then f u.1 u.2.1 u.2.2 else ¬ f u.1 u.2.1 u.2.2

/-- Earlier in a column of presence bits. -/
def Before (t : Bool) (k : J) (u : Bool) (l : J) : Prop :=
  (t = false ∧ u = true) ∨ (t = u ∧ k < l)

/-- The eight F-mask tags z. If z < 6: parity of z, missing z. Else full. -/
def Hit (z k : J) : Prop := odd z = odd k ∧ z ≠ k

def Tagged (l : Lot) (z k : J) (p : Mask) : Prop :=
  (Hit z k ∧ p = single 5) ∨ (¬ Hit z k ∧ multi l p ∧ ¬ p.has 5)

def rim (k j : J) : V := rootV.step (dir k j)

structure AtFlip (s : Stage) extends Static s where
  /-- Group cluster words by F-mask; mark letters appearing (at each position)
  in words of that group. Indices j t z k p. -/
  mark : s.Slot → J → Bool → J → J → Mask → Prop
  /-- A firm side, indices j t b. All words on this side have parity b;
  we also require the sample to be minimizing (if full then all full). -/
  firm : s.Slot → J → Bool → Bool → Prop

structure AtFlipRules {s : Stage} (x : AtFlip s) : Prop where
  prev : StaticRules x.toStatic

  -- Samples generally, special anchor samples
  sample_unif (j : J) (t : Bool) : s.In 5 8 → j < h s.lot →
    s.All fun i => ∃ b, Uniform (fun k => x.A i rootV (dir k j) t 5) b
  anchor_unif (t : Bool) : s.In 5 8 →
    s.All fun i => Uniform (fun k => x.A i rootV (dir k 0) t 5) t
  anchor_rot : s.In 5 8 →
    s.All fun i =>
      x.A i rootV (dir 2 0) false 5 ∧
      x.A i rootV (dir 4 0) false 5
  anchor_full : s.In 5 8 →
    s.All fun i =>
      Full (fun k => x.A i rootV (dir k 0) false 5) false →
      Full (fun k => x.A i rootV (dir k 0) true 5) true

  -- Color sorting
  columns (a b : C) (t : Bool) (k : J) : s.In 5 8 → a < b ∧ b < 5 ∧ k < 6 →
    s.All fun i =>
      x.A i rootV (dir k 0) t b → ¬ x.A i rootV (dir k 0) t a →
      ∃ z : Bool × J, (z.2 < 6 ∧ Before z.1 z.2 t k) ∧
        x.A i rootV (dir z.2 0) z.1 a ∧ ¬ x.A i rootV (dir z.2 0) z.1 b

  -- Choosing the test
  test_split : s.In 5 8 →
    s.All fun i => if extra s.lot then
        Difficult (fun t k => x.A i rootV (dir k 0) t)
      else
        ¬ Difficult (fun t k => x.A i rootV (dir k 0) t)

  -- Mark support, using neighbors and opposites
  mark_cover (j : J) (t : Bool) (k : J) (p : Mask) : s.In 5 8 → j < h s.lot ∧ k < 6 →
    s.All fun i =>
      x.B i rootV (dir k j) t p ↔ ∃ z, Tagged s.lot z k p ∧ x.mark i j t z k p
  mark_adj (j : J) (t : Bool) (z k : J) (p : Mask) (w : Bool) :
    s.In 5 8 → j < h s.lot ∧ k < 6 → Tagged s.lot z k p →
    s.All fun i =>
      x.mark i j t z k p →
      ∃ q, (Tagged s.lot z (adj k w) q ∧ p.disj q) ∧ x.mark i j t z (adj k w) q
  mark_opp (j : J) (t : Bool) (z k : J) (p : Mask) :
    s.In 5 8 → j < h s.lot ∧ k < 6 → Tagged s.lot z k p →
    s.All fun i =>
      x.mark i j t z k p →
      ∃ q, (Tagged s.lot z (opp k) q ∧ ((p ||| q) &&& 31).card ≤ 3) ∧
        x.mark i j t z (opp k) q

  -- Firm sides
  firm_anchor : s.In 5 8 → s.All fun i => x.firm i 0 false false
  firm_isolated : s.In 5 6 → s.All fun i => x.firm i 0 true true
  firm_off (j : J) (t b : Bool) (k : J) : s.In 5 8 → j < h s.lot ∧ k < 6 ∧ odd k ≠ b →
    s.All fun i => x.firm i j t b → ¬ x.railY i rootV (dir k j) t 5
  firm_on (j : J) (t b : Bool) (k : J) : s.In 5 8 → j < h s.lot ∧ k < 6 ∧ odd k = b →
    s.All fun i =>
      x.firm i j t b → Full (fun l => x.A i rootV (dir l j) t 5) b →
        x.railH i rootV (dir k j) t 5
  firm_storm (j : J) (t b : Bool) (m k : J) (p : Mask) :
    s.In 5 8 → j < h s.lot ∧ m < 6 ∧ k < 6 ∧ odd k ≠ b →
    s.All fun i =>
      x.firm i j t b → x.B i (rim m j) (dir k j) t p →
      ∃ z : Bool × Mask, (pal s.lot z.2 ∧ ¬ z.2.has 5 ∧ p.disj z.2) ∧
        x.B i (rim m j) (dir (adj k z.1) j) t z.2

/-! ### The mate and its recurring observations -/

structure WithMate (s : Stage) extends AtFlip s where
  mate : s.Slot → Prop
  recurring : s.Slot → J → Prop

structure WithMateRules {s : Stage} (x : WithMate s) : Prop where
  prev : AtFlipRules x.toAtFlip

  mate_easy : s.In 7 8 → ¬ extra s.lot → s.All fun i => x.mate i
  mate_extra : s.In 7 8 → extra s.lot → s.Want (fun _ => True) x.mate
  recurring_anchor : s.In 7 8 → s.All fun i => x.recurring i 0
  recurring_mate : s.In 7 8 → s.All fun i => x.mate i → x.recurring i 1
  firm_mate : s.In 7 8 → s.All fun i => x.mate i → x.firm i 1 false true

  mate_A (k : J) (t : Bool) (c : C) : s.In 7 8 → k < 6 →
    s.All fun i => x.mate i →
      (x.A i rootV (dir k 0) t c ↔ x.A i rootV (dir k 1) (!t) c)
  mate_B (k : J) (p : Mask) : s.In 7 8 → k < 6 →
    s.All fun i => x.mate i →
      (x.B i rootV (dir k 0) true p ↔ x.B i rootV (dir k 1) true p)
  mate_M (k : J) (c : C) : s.In 7 8 → k < 6 →
    s.All fun i => x.mate i → (x.M i (rim k 0) c ↔ x.M i (rim k 1) c)
  mate_E (k : J) (p : Mask) : s.In 7 8 → k < 6 →
    s.All fun i => x.mate i → (x.E i (rim k 0) p ↔ x.E i (rim k 1) p)
  mate_G (k : J) (p : Mask) : s.In 7 8 → k < 6 → p.card = 2 →
    s.All fun i => x.mate i → (x.G i (rim k 0) p ↔ x.G i (rim k 1) p)

  recB (j k : J) (p : Mask) : s.In 7 8 → j < h s.lot ∧ k < 6 →
    s.All fun i => x.recurring i j →
      x.B i rootV (dir k j) false p → x.B i rootV (dir k j) true p
  rec_rim (j k : J) (c : C) : s.In 7 8 → j < h s.lot ∧ k < 6 →
    s.All fun i => x.recurring i j →
      x.M i (rim k j) c → x.Y i (rim k j) (dir k j).even c

  ordProbe (d : D) (p : Mask) : s.In 7 8 → d.ok s.lot →
    s.All fun i => x.recurring i d.j →
      x.E i rootV p → ¬ x.R i (rootV.step d) p
  ordY (d : D) (u : Bool) (c : C) : s.In 7 8 → d.ok s.lot →
    s.All fun i => x.recurring i d.j →
      x.Y i rootV d.even c → x.innerY i rootV (d.flip u).even c
  ordH (d : D) (u : Bool) (c : C) : s.In 7 8 → d.ok s.lot →
    s.All fun i => x.recurring i d.j →
      x.H i rootV d.even c → x.innerH i rootV (d.flip u).even c

/-! ### More moving-phase goals -/

/-- Index at zoom phase matching k after shifting by one (left) or not (right). -/
def aligned (t : Bool) (k : J) : J := if t then k else down k

structure Sensors (s : Stage) extends WithMate s where
  zoom : s.Slot → Bool → Prop

structure Rules {s : Stage} (x : Sensors s) : Prop where
  prev : WithMateRules x.toWithMate

  -- Bridge from the anchor to anchor + 1: any bit changing implies a phase
  -- with that bit firm on the left, changed for one sample on the right.
  bridge_out (k : J) (c : C) : s.In 5 8 → extra s.lot → k < 6 →
    s.Want
      (fun i => x.A i rootV (dir k 0) true c ∧ ¬ x.A i rootV (dir (up k) 0) false c)
      (fun i => x.railH i rootV (dir k 1) false c ∧ ¬ x.A i rootV (dir k 1) true c)
  bridge_in (k : J) (c : C) : s.In 5 8 → extra s.lot → k < 6 →
    s.Want
      (fun i => ¬ x.A i rootV (dir k 0) true c ∧ x.A i rootV (dir (up k) 0) false c)
      (fun i => ¬ x.railY i rootV (dir k 1) false c ∧ x.A i rootV (dir k 1) true c)

  -- Zoom. Look at the positions outside the parity of F (odd k ≠ t).
  zoom_goal (t : Bool) (k : J) (c : C) :
    s.In 5 8 → extra s.lot → k < 6 ∧ odd k ≠ t →
    s.Want
      (fun i => x.A i rootV (dir k 0) t c ∧ ¬ x.railH i rootV (dir k 0) t c)
      (fun i => x.zoom i t)
  zoom_left (t : Bool) (k : J) (c : C) : s.In 5 8 → extra s.lot → k < 6 ∧ odd k ≠ t →
    s.All fun i => x.zoom i t →
      x.A i rootV (dir k 0) t c → x.railH i rootV (dir (aligned t k) 1) false c
  zoom_right (t : Bool) : s.In 5 8 → extra s.lot →
    s.All fun i => x.zoom i t →
      ∃ z : J × C, (z.1 < 6 ∧ odd z.1 ≠ t ∧ z.2 < 6) ∧
        x.A i rootV (dir z.1 0) t z.2 ∧ ¬ x.A i rootV (dir (aligned t z.1) 1) true z.2

  zoom_B (t u : Bool) (k : J) (p : Mask) : s.In 5 8 → extra s.lot → k < 6 →
    s.All fun i => x.zoom i t →
      x.B i rootV (dir (aligned t k) 1) u p → x.B i rootV (dir k 0) t p
  zoom_M (t : Bool) (k : J) (c : C) : s.In 5 8 → extra s.lot → k < 6 →
    s.All fun i => x.zoom i t →
      x.M i (rim (aligned t k) 1) c → x.M i (rim k 0) c
  zoom_E (t : Bool) (k : J) (p : Mask) : s.In 5 8 → extra s.lot → k < 6 →
    s.All fun i => x.zoom i t →
      x.E i (rim (aligned t k) 1) p → x.E i (rim k 0) p
  zoom_G (t : Bool) (k : J) (p : Mask) : s.In 5 8 → extra s.lot → k < 6 → p.card = 2 →
    s.All fun i => x.zoom i t →
      x.G i (rim k 0) p → Contains p (x.M i (rim (aligned t k) 1)) →
      x.G i (rim (aligned t k) 1) p

def Query {s : Stage} (_ : Sensors s) : Prop :=
  s.Check 9 lot (fun r => r.setWidth 24) (fun _ => True) (fun _ _ => False)

end OAI.Geometry.PlaneColoring.Parity.Circuit
