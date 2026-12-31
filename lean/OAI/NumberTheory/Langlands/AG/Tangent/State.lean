module

public import Mathlib.Algebra.Algebra.Rat
public import OAI.NumberTheory.Langlands.AG.Tangent.Homogeneous

/-!
# Ranked extensions over a test state

Abstraction for the tangent monic proof. A state carries a coefficient
ring and ranked vector classes. We can form extensions in either
orientation; this is a multivalued associative operation on classes.
Only lines (vectors of rank one) need have a meaningful charge. A
Frobenius-type operator scales charge.

The geometric input on a **collection** of states is limited to two
principles: detect nonvanishing on refinements admitting a partial
comparison diagram, and a section-annihilator principle on two
extensions of the same vector.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.AG.Tangent

universe u v

-- R and Vec need not be the same universe in applications.
set_option linter.checkUnivs false in
structure State where
  R : Type u
  [ring : CommRing R]
  [rat : Algebra ℚ R]
  Vec : Type v
  rank : Vec → ℕ
  charge : Vec → R
  /-- `Seq false A B E`: there is an extension A → E → B.
  `true` reverses A and B. -/
  Seq : Bool → Vec → Vec → Vec → Prop
  swap {b A B E} : Seq b A B E → Seq (!b) B A E
  assoc {b A B C D E} : Seq b A B D → Seq b D C E → ∃ F, Seq b B C F ∧ Seq b A F E
  seq_zero (b A) : ∃ O, rank O = 0 ∧ Seq b A O A
  eq_of_zero {b A B E} : Seq b A B E → rank B = 0 → A = E
  ranks {b A B E} : Seq b A B E → rank A + rank B = rank E
  det {b A B E C D} : Seq b A B E → Seq b C D E →
    rank A = 1 → rank B = 1 → rank C = 1 →
    charge A + charge B = charge C + charge D
  q : ℕ
  lt_q : 1 < q
  fr : Vec → Vec
  fr_rank (A) : rank (fr A) = rank A
  fr_seq {b A B E} : Seq b A B E → Seq b (fr A) (fr B) (fr E)
  fr_charge (A) : charge (fr A) = q * charge A

attribute [instance] State.ring State.rat

namespace State

variable {X Y Z : State.{u,v}}

/-- A step of a filtration. -/
def First (X : State) (b : Bool) (L A : X.Vec) : Prop :=
  ∃ B, X.Seq b L B A

structure Map (X Y : State.{u,v}) where
  v : X.Vec → Y.Vec
  r : X.R →+* Y.R
  rank (A) : Y.rank (v A) = X.rank A
  seq {b A B E} : X.Seq b A B E → Y.Seq b (v A) (v B) (v E)
  charge (A) : r (X.charge A) = Y.charge (v A)
  fr (A) : v (X.fr A) = Y.fr (v A)

def identity (X : State) : Map X X where
  v := id
  r := .id _
  rank _ := rfl
  seq h := h
  charge _ := rfl
  fr _ := rfl

def Map.more (i : X.Map Y) (j : Y.Map Z) : X.Map Z where
  v A := j.v (i.v A)
  r := j.r.comp i.r
  rank _ := (j.rank _).trans (i.rank _)
  seq h := j.seq (i.seq h)
  charge _ := (congrArg j.r (i.charge _)).trans (j.charge _)
  fr _ := (congrArg j.v (i.fr _)).trans (j.fr _)

/-- Given `Seq A T V`, `Seq L Q V`, a comparison either exhibits A/L
directly, or exhibits a line S in T such that L embeds in the preimage M
of S. Quotients agree. Reverse all arrows in the other orientation.
-/
def Comparison (X : State) (b : Bool) (A T V L Q : X.Vec) : Prop :=
  (∃ B, X.Seq b L B A ∧ X.Seq b B T Q) ∨
  ∃ S T' M B, X.rank S = 1 ∧ X.Seq b S T' T ∧ X.Seq b M T' V ∧
    X.Seq b A S M ∧ X.Seq b L B M ∧ X.Seq b B T' Q

end State

structure Detects (P : State.{u,v} → Prop) : Prop where
  compare {X} : P X → ∀ {b A T V L Q} {z : X.R},
    X.Seq b A T V → X.Seq b L Q V → X.rank L = 1 → z ≠ 0 →
    ∃ Y, P Y ∧ ∃ i : X.Map Y, i.r z ≠ 0 ∧
      Y.Comparison b (i.v A) (i.v T) (i.v V) (i.v L) (i.v Q)
  append {X} : P X → ∀ {b A S M L} {z : X.R},
    X.Seq b A S M → X.First b L M → X.rank L = 1 → X.rank S = 1 →
    (∀ Y, P Y → ∀ i : X.Map Y, Y.First b (i.v L) (i.v A) → i.r z = 0) →
    (X.charge S - X.charge L) * z = 0

namespace State

/-- Change extension with the same two pieces, one a line. -/
def Step (X : State) (V V' : X.Vec) : Prop :=
  ∃ b b' L Q, X.rank L = 1 ∧ X.Seq b L Q V ∧ X.Seq b' L Q V'

/-- Travel via steps. -/
abbrev Route (X : State) : X.Vec → X.Vec → Prop :=
  Relation.ReflTransGen X.Step

/-- List of line charges read off by peeling a vector from either end. -/
inductive Peel (X : State) : X.Vec → Multiset X.R → Prop where
  | nil (V) : Peel X V 0
  | cons {b L Q V F} : X.rank L = 1 → X.Seq b L Q V → Peel X Q F →
      Peel X V (X.charge L ::ₘ F)

/-- High complete homogeneous relations on all vectors linked by a route
to their Frobenius transform. -/
def Relations (X : State) : Prop :=
  ∀ {V F} (k : ℕ), X.Route V (X.fr V) → X.Peel V F → X.rank V < k + F.card → ch k F = 0

end State

end OAI.NumberTheory.Langlands.AG.Tangent
