module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithForm
public import OAI.NumberTheory.Langlands.Sq.Sq
public import Mathlib.Data.EReal.Operations

/-!
# Segments (rational intervals) between forms

Basic language for the arithmetic envelope.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form

variable {R : Arith} {X Y : R.G}

/-- M is the saturated interval induced from L along the generic partial
surjection q. We express the condition by degrees only (as in `ProtoAdd.Sat`).

Intuitively, the subbundle under the relation is isomorphic to the saturated
bundle on q's domain (`left`) and projects onto M with kernel the saturated
bundle on q's kernel (`right`).
-/
structure Segment (L : Form X) (M : Form Y) (q : Sq X Y) : Prop where
  rat : (L.bip M).d q.rel ≠ ⊥
  left : (L.bip M).d q.rel = L.d q.hi
  right : (L.bip M).d q.rel = L.d q.lo + M.d ⊤

/-- M is a saturated interval of L. -/
def Interval (L : Form X) (M : Form Y) : Prop :=
  ∃ q, L.Segment M q

/-- All forms are saturated intervals of forms satisfying `p`. -/
def Spans (p : ∀ X : R.G, Form X → Prop) : Prop :=
  ∀ {Y} (M : Form Y), ∃ (X : R.G) (L : Form X), p X L ∧ L.Interval M

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form
