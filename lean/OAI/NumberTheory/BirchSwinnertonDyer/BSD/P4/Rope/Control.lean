module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rope.Core

/-! # Control on recentered words -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rope
open P3.Stars

variable {P : Config} {a b : Test P}

/-- All leaf windows in a set. -/
def Test.Windows (a : Test P) (S : Set Window) : Prop :=
  ∀ i, a.Leaf i → a.wind i ∈ S

namespace Step

/-- Only rectangular cuts. -/
def Simple : Step P a b → Prop
  | .arr _ => True
  | .cut s _ => RectSector a.face s
  | .inv s _ => RectSector a.face s
  | .direct .. => True
  | .branch .. => True

/-- Possible advances (center-time of source minus center-time of target),
with no sector conditions imposed on either star. We use these on words
to bound the sum of **independently varied** advances.
An empty set is allowed, with min/max 0. -/
def advances (_e : Step P a b) : Set ℝ :=
  if a.center = b.center then {0}
  else Function.support (b.wind a.center)

def lo (e : Step P a b) : ℝ := sInf e.advances

def hi (e : Step P a b) : ℝ := sSup e.advances

def changes (_e : Step P a b) : ℕ :=
  if a.center = b.center then 0 else 1

/-- Exception to the change cost bound: only the final return
to the root may change center with advance below 4. -/
def slow (e : Step P a b) : ℕ :=
  if a.center = b.center ∨ 4 ≤ e.lo then 0 else 1

end Step


/-- Estimates for one word. Parameters:
* `S` list of windows;
* `l` complexity budget;
* `N` number of vertices;
* `k` bound on number of slow changes;
* `d,D` total advance interval. -/
structure GoodWord (S : Set Window) (l N k : ℕ) (d D : ℝ)
    (w : Word (Step P) a b) : Prop where
  windows : w.On (fun t => t.Windows S)
  length : w.length ≤ l
  vertices : w.On (fun t => t.face ⊆ Finset.range N)
  simple : w.All Step.Simple
  stable : w.All (fun e => -0.1 ≤ e.lo ∧ e.hi ≤ e.lo + 0.1)
  slow : w.weight Step.slow ≤ k
  lo : d ≤ w.weight Step.lo
  hi : w.weight Step.hi ≤ D

/-- Estimates for programs on tests. -/
structure GoodExpr (S : Set Window) (l N k : ℕ) (d D : ℝ)
    (p : Expr (Step P) a b) : Prop where
  all : p.All (GoodWord S l N k d D)
  card : p.card ≤ 2 ^ l

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rope
