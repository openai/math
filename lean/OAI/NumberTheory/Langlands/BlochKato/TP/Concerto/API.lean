module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Concerto.Defs
public import OAI.NumberTheory.Langlands.BlochKato.TP.ACloud.Rank

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

namespace Concerto

open Set Filter
open scoped NNReal ENNReal Pointwise Topology

variable {E : Point} {w : ℕ → ℝ≥0} (C : Concerto E w)
variable {x y : ℕ}

/-- Summable budget. -/
def debit (k : ℕ) : ℝ≥0∞ := (2^k)⁻¹

/-- The Gear test on bounded inputs is compact.
Large levels suffice; cutoff uniform in the bounds. -/
def Framed (e : C.Edge x y) : Prop :=
  ∀ᶠ k in atTop, ∀ r s,
    E.Compact (C.gear e k ∩
      ((C.voice x k).ball r ×ˢ (C.voice y (C.lag e k)).ball s))

def DeclineAt (e : C.Edge x y) (r : ℝ≥0) (k : ℕ) : Prop :=
  ∀ u ∈ (C.tune x).ball r, ∀ v ∈ (C.tune y).ball r,
    (u (k+1), v (C.lag e (k+1))) ∈ C.gear e (k+1) →
      C.costGear e u v k ≤ debit k

def Decline (e : C.Edge x y) : Prop :=
  ∀ r, ∀ᶠ k in atTop, C.DeclineAt e r k

def Admissible (S : Finset ℕ) (t : C.Test) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ e ∈ t x y, C.Framed e ∧ C.Decline e

structure Regular (S : Finset ℕ) (t : C.Test) : Prop where
  zero : C.Plays S t 0
  sub {r s u v} : u ∈ C.Ball S t r → v ∈ C.Ball S t s → C.Plays S t (u-v)
  desmul {r u} {n : ℕ} : 0 < n → u ∈ C.stage.ball r →
    C.Plays S t (n • u) → C.Plays S t u

def Compressed (S : Finset ℕ) (t : C.Test) : Prop :=
  ∀ x ∈ S, ∀ᶠ k in atTop, ∀ z ∈ C.Ball S t 2,
    (C.voice x k).fee (z x k) (w k) ≤ debit k

structure LowerOK (x : ℕ) : Prop where
  tame {j k} (h : j ≤ k) {a} : a ∈ (C.voice x k).tame →
    C.lower x h a ∈ (C.voice x j).tame
  refl {k a} : a ∈ (C.voice x k).tame → C.lower x le_rfl a = a
  trans {i j k} (f : i ≤ j) (g : j ≤ k) {a} : a ∈ (C.voice x k).tame →
    C.lower x f (C.lower x g a) = C.lower x (le_trans f g) a

/-- Good pair at booster edge: **one new prefix only** needed. -/
def Kick (e : C.Edge x y) (k : ℕ) (z : C.Score) (a : C.X x k) : Prop :=
  a ∈ (C.voice x k).ball (w k) ∧ (a, z y (C.lag e k)) ∈ C.gear e k

/-- Laws for extending from S to `insert x S` via a single booster edge
to a vertex y (typically in S). -/
structure Boost (e : C.Edge x y) (S : Finset ℕ) (t : C.Test) : Prop where
  fresh : x ∉ S
  lower : C.LowerOK x
  framed : C.Framed e
  start (r) : ∀ᶠ k in atTop, ∀ z ∈ C.Ball S t r,
    E.cost {m | ∃ a, C.Kick e k (m • z) a} ≤ debit k
  step (r) : ∀ᶠ k in atTop, ∀ z ∈ C.Ball S t r,
    ∀ a, C.Kick e (k+1) z a →
      E.cost {m | C.Kick e k (m • z) (m • (C.lower x (Nat.le_succ k) a))} ≤ debit k
  extend {r s z u} : z ∈ C.Ball S t r → u ∈ (C.tune x).ball s →
    C.Horizontal e u (z y) → C.Plays (insert x S) t (Function.update z x u)
  unique {r z} : z ∈ C.Ball (insert x S) t r → C.keep S z = 0 → z = 0

/-- Interface; no hypotheses about lower maps except for recovery. -/
structure API : Prop where
  decay {x y : ℕ} {e : C.Edge x y} {r k} (h : ∀ j ≥ k, C.DeclineAt e r j)
    {u v} : u ∈ (C.tune x).ball r → v ∈ (C.tune y).ball r →
      C.Horizontal e u v → C.costGear e u v k ≤ debit k * 2
  reflect {x y : ℕ} {e : C.Edge x y} (h : C.Decline e)
    {u v} : u ∈ (C.tune x).tame → v ∈ (C.tune y).tame →
      E.cost {m | C.Horizontal e (m • u) (m • v)} = 0 →
      C.Horizontal e u v
  ready {S t} : C.Admissible S t → C.Regular S t → C.Ready S t
  finite {S t} : C.Ready S t → C.Compressed S t →
    (∀ x ∈ S, ∀ k, (C.voice x k).rank ≠ ∞) → (C.hall S t).rank ≠ ∞
  insertVertex {x y : ℕ} {e : C.Edge x y} {S t} :
    C.Boost e S t → C.Ready S t → C.Ready (insert x S) t →
    C.Recovers (insert x S) S t

def APICall : Prop :=
  ∀ {E : Point} {w : ℕ → ℝ≥0} (C : Concerto E w), C.API

end Concerto

end OAI.NumberTheory.Langlands.BlochKato.TP
