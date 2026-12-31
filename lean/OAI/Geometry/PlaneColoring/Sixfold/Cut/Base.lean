module

public import OAI.Geometry.PlaneColoring.Sixfold.Cut.Bits
public import OAI.Tactic.SIMD.Basic

/-!
# Shared vocabulary of the cut proof

The argument is phrased as forward reasoning with predicates. They will
have *bounded bit strings* as arguments (word sets, stages etc referenced by
index, using a dictionary). Crucially these are not new axioms: each
predicate is defined, with ordinary mathematical semantics, quantifying
over any sixfold World where appropriate. We then prove the rules of
inference. Our finite derivation is checked in batches.

This file also acts as the interface with
* the root enumeration (S, K),
* application of the wheel atlas (S, K, G).
-/

open OAI.Tactic

@[expose] public section
noncomputable section
namespace OAI.Geometry.PlaneColoring.Sixfold.Cut

open Words SIMD

/-! ### Dictionary and finite types -/

/-- Set of words -/
abbrev S := BitVec 19
/-- Context: marker literals assumed -/
abbrev K := BitVec 13
/-- Guide: context, mode and anchors -/
abbrev G := BitVec 12
/-- Reference to a supply mask -/
abbrev U := BitVec 17
/-- Frame for grid peeling -/
abbrev F := BitVec 15

/-- Set required to be hit, and upper bound -/
abbrev Side := S × S
/-- Constraints on the left and right clusters at a phase -/
abbrev Tie := Side × Side
/-- Context, (ordinary and regular flags applying to *current* phase),
number of anchors before it, and their constraints in order -/
abbrev Guide := K × (Bool × Bool) × BitVec 2 × Tie × Tie

/-- A node of the word set trie. -/
abbrev Node := Bool × BitVec 38

def tip (w : Raw) : Node := (true, w.setWidth _)
def fork (x y : S) : Node := (false, y ++ x)

structure Db where
  tree : Table Node
  ctxts : Table (Mark × Mark)
  supplies : Table Supply
  guides : Table Guide
  frameGuide : Table G
  frameSets : Table (S × S × S)

namespace Db
variable (d : Db)

/-! ### Word sets -/

def node (s : S) : Node := d.tree.row s.toNat

/-- Recursive semantics. Makes sense even for a cyclic dictionary! -/
inductive Reads (d : Db) (w : Word) : S → Prop where
| leaf {s} : s ≠ 0 → d.node s = tip (raw w) → Reads d w s
| left {s x y} : s ≠ 0 → d.node s = fork x y → Reads d w x → Reads d w s
| right {s x y} : s ≠ 0 → d.node s = fork x y → Reads d w y → Reads d w s

def words (s : S) : Set Word := {w | d.Reads w s}

theorem words_zero : d.words 0 = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro w h
  cases (show d.Reads w 0 from h) with
  | leaf h | left h | right h => exact h rfl

def hit (X : Set Word) (s : S) : Prop := ∃ w ∈ X, w ∈ d.words s

def Included (x y : S) : Prop := d.words x ⊆ d.words y
def One (s : S) (w : Raw) : Prop := d.words s = {raw.symm w}
def Split (s l r : S) : Prop :=
  d.words s = d.words l ∪ d.words r ∧ Disjoint (d.words l) (d.words r)

/-! ### Contexts -/

def pos (k : K) : Mark := (d.ctxts.row k.toNat).1
def neg (k : K) : Mark := (d.ctxts.row k.toNat).2

def Context (k : K) (p n : Mark) : Prop := d.pos k = p ∧ d.neg k = n

def fits (k : K) (W : World) : Prop :=
  sub (d.pos k) (worldMark W) ∧ disj (d.neg k) (worldMark W)

def Top (k : K) (s : S) : Prop := ∀ W, d.fits k W → W.actual ⊆ d.words s
def Lost (k : K) : Prop := ∀ W, ¬ d.fits k W
def Implies (k k' : K) : Prop := ∀ W, d.fits k W → d.fits k' W

/-! ### Supplies and guides -/

def mask (i : U) : Supply := d.supplies.row i.toNat

def Upper (s : S) (i : U) : Prop :=
  ∀ w ∈ d.words s, sub (supply (raw w)) (d.mask i)

def guide (g : G) : Guide := d.guides.row g.toNat

def tether (X : Set Word) (s : Side) : Prop := d.hit X s.1 ∧ X ⊆ d.words s.2

def tied (W : World) (θ : ℝ) (t : Tie) : Prop :=
  d.tether (W.plot.cl θ false) t.1 ∧ d.tether (W.plot.cl θ true) t.2

def past (W : World) (θ : ℝ) (n : BitVec 2) (a b : Tie) : Prop :=
  if n = 0 then True
  else if n = 1 then ∃ α, α < θ ∧ θ < α+1 ∧ d.tied W α a
  else ∃ α β, α < β ∧ β < θ ∧ θ < α+1 ∧ d.tied W α a ∧ d.tied W β b

structure Follows (g : G) (W : World) (θ : ℝ) : Prop where
  fits : d.fits (d.guide g).1 W
  ord : (d.guide g).2.1.1 = true → W.ord θ
  reg : (d.guide g).2.1.2 = true → ∃ w, W.plot θ w
  past : d.past W θ (d.guide g).2.2.1 (d.guide g).2.2.2.1 (d.guide g).2.2.2.2

def Single (g : G) (k : K) (o r : Bool) : Prop :=
  d.guide g = (k, (o,r), 0, 0, 0)

def Double (g : G) (k : K) (a : Tie) : Prop :=
  d.guide g = (k, (false,false), 1, a, 0)

def Triple (g : G) (k : K) (a b : Tie) : Prop :=
  d.guide g = (k, (false,false), 2, a, b)

def Never (g : G) (t : Tie) : Prop :=
  ∀ W θ, d.Follows g W θ → ¬ d.tied W θ t
