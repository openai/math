module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PrimaryTransport
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RoomLink.Link
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Clone.Desk
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Loc

/-!
# Arithmetic realization: interface

The second ambient of restriction, with its rank lattice and the
transported scores. This file gives the link that we require to
an arithmetic category:

* finite-place flag identification test (technically on transport alone,
  before realization);
* rank-compatible matching;
* clones covering all matched cuts;
* matching, rationality and costs on transported supports;
* local tests for independence and containment.

The formulation is **primal**, i.e., at a negative level of a score,
or weak support at level zero for a nonpositive score (corresponding
to the strict positive cut in dual).
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Primary
open H SharedCat Filter

namespace Transport

variable {u : Ultrafilter ℕ}
variable {X : ℕ → Type*}
    [∀ n, CompleteLattice (X n)] [∀ n, MetricSpace (X n)]
    [∀ n, LengthLattice (X n)] [∀ n, CompleteSpace (X n)]
variable {Y : Type*} [CompleteLattice Y] [MetricSpace Y]
    [LengthLattice Y] [CompleteSpace Y]
variable (tr : Transport u X Y)

/-- The zero level of a recovered nonpositive score, lifted
componentwise **even at the endpoint**. -/
def Pair (x : ∀ n, X n) (y : Y) :=
  ∃ f, tr.Rec f ∧
    (∀ᶠ n in u, f n ≤ 0 ∧ (f n).level 0 = x n) ∧
    (tr.bar f).level 0 = tr.cut x ∧
    (tr.send f).level 0 = y

variable (L : ∀ n, LocTests (X n))

/-- Corresponding cut, with uniform height bound on the primary side. -/
structure Priced (x : ∀ n, X n) (y : Y) : Prop where
  pair : tr.Pair x y
  cost : ∃ c, ∀ᶠ n in u, (L n).costLe (x n) c

structure TwinTest {Z : Type*} [CompleteLattice Z] [MetricSpace Z] [LengthLattice Z]
    (L : LocTests Z) (v : Sector) (f z : Score Z) : Prop where
  bounds : Score.const (-1) ≤ f ∧ f ≤ 0 ∧ Score.const (-1) ≤ z ∧ z ≤ 0
  sizes (r) : size (f.level r) = size (z.level r)
  split : f.Split
  cost (r) : L.costLe (f.level r) 0
  le {r s} (hr : 0 ≤ r) (hrs : r < s) (hs : s ≤ 1) :
    L.le v (s-r) (f.level (-r)) (z.level (-s))

def Receives :=
  ∀ (v) {f z}, tr.Rec z → (∀ᶠ n in u, TwinTest (L n) v (f n) (z n)) → tr.Rec f

variable {A : Arith} [Shifts A]

structure Realized (T : A.C) where
  neutral : Neutral T
  R : Y → Cut T → Prop
  pick : Y → Cut T
  clone : ∃ d : Clone.Desk (Gauss.TensorCat.of A.G),
    d.Covers (A.η.obj T) (fun U => ∃ y, R y U)
  rank : RoomLink R
  top : R ⊤ ⊤
  picked {x y} : tr.Priced L x y → R y (pick y)
  cost {x y c}
    (h : tr.Pair x y)
    (hc : ∀ᶠ n in u, (L n).costLe (x n) c) :
    (cutTests T).costLe (pick y) c
  /-- Local spanning. -/
  span (v) {k a b K S B}
    (hk : tr.Priced L k K) (ha : tr.Priced L a S) (hb : tr.Priced L b B)
    (h : ∀ᶠ n in u, a n ≤ k n ∧ b n ≤ k n ∧ (L n).span v (k n) (a n) (b n)) :
    (cutTests T).span v (pick K) (pick S) (pick B)
  /-- Local inequality, under a curve condition all along
  a recovered flag, on a prior. -/
  le (v) {x y} (hx : tr.Priced L x y)
    {k K} (hk : tr.Priced L k K)
    {z} (hr : tr.Rec z)
    (h : ∀ᶠ n in u, x n ≤ k n ∧ z n ≤ 0 ∧
      ∀ t : ℝ, 0 < t → (L n).le v t (x n) ((z n).level (-t) ⊓ k n))
    {d} (hd : 0 < d)
    {b} (hb : tr.Priced L b ((tr.send z).level (-d) ⊓ K)) :
    (cutTests T).le v d (pick y) (pick ((tr.send z).level (-d) ⊓ K))

end Transport
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Primary
