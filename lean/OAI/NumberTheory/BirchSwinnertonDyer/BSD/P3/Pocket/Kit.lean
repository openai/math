module
public import Mathlib.Data.ENat.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Pocket

/-- Dial settings `p : P` and states `a : I`. A legal stage is an OK
setting with specified marker set (a face must contain these vertices).
Two types of move to a higher setting: easy (cell enlargement, depth),
hard (overlap threshold). We use both kinds of moves in recovery; to
charge costs we use a subclass of paid stages. -/
structure Kit (I P : Type*) where
  ok : Finset ℝ → P → Prop
  easy : I → P → P → Prop
  hard : I → P → P → Prop
  /-- Stage with prices (finite lengths). -/
  paid : Finset ℝ → P → Prop
  /-- Trivial stage. -/
  asleep : Finset ℝ → P → Prop
  /-- Depth tower (unmarked). -/
  depth : ℕ∞ → P
  /-- Cell growth tower (unmarked). -/
  narrow : ℕ → P
  /-- Enlarged cells, for the collar argument (unmarked). -/
  wide : ℕ → P

variable {I P : Type*} [Preorder P] (k : Kit I P)

namespace Kit

/-- Successful trips in the unmarked kit. -/
def Route : P → P → Prop :=
  Relation.ReflTransGen fun p q =>
    k.ok ∅ p ∧ k.ok ∅ q ∧ p ≤ q ∧ ∃ a, k.easy a p q ∨ k.hard a p q

/-- Paid easy moves priced by state. -/
inductive Travel (k : Kit I P) (m : Finset ℝ) (price : P → I → ℝ) : P → P → ℝ → Prop where
  | nil {p} (ok : k.ok m p) (pay : k.paid m p) : Travel k m price p p 0
  | step {p q a} (hp : k.ok m p) (hq : k.ok m q) (pp : k.paid m p) (pq : k.paid m q)
      (le : p ≤ q) (easy : k.easy a p q) : Travel k m price p q (price p a + price q a)
  | trans {p q r x y} : Travel k m price p q x → Travel k m price q r y → Travel k m price p r (x+y)
  | mono {p q x y} : Travel k m price p q x → x ≤ y → Travel k m price p q y

/-- Well-formed towers. -/
structure Legal : Prop where
  depth_ok : ∀ i, k.ok ∅ (k.depth i)
  depth_mono : Monotone k.depth
  narrow_ok : ∀ n, k.ok ∅ (k.narrow n)
  wide_ok : ∀ n, k.ok ∅ (k.wide n)
  narrow_mono : Monotone k.narrow
  wide_mono : Monotone k.wide
  widen : ∀ n, k.narrow n ≤ k.wide n

/-- Available routes and price bound, for recovery and deletion. -/
structure Course [Fintype I] (V : Finset ℝ) (price : Finset ℝ → P → I → ℝ) (budget : ℝ) : Prop
    extends k.Legal where
  many : 6 ≤ V.card
  narrow_zero : k.narrow 0 = k.depth ⊤
  depth_trip (n : ℕ) : k.Route (k.depth n) (k.depth ((n+1 : ℕ) : ℕ∞))
  narrow_trip (n) : k.Route (k.narrow n) (k.narrow (n+1))
  widen_trip (n) : k.Route (k.narrow n) (k.wide n)
  base : k.paid ∅ (k.depth 0)
  price_sum : ∑ a, price ∅ (k.depth 0) a ≤ budget
  deletion (v) : v ∈ V → ∃ p,
    k.asleep {v} p ∧ k.Travel {v} (price {v}) p (k.depth 0) (budget + budget)

end Kit

/-- Keys for row filtrations. Each is supported on faces containing its
(core) vertices. Its weight covers the length of the piece at each face. -/
structure Rack (I P κ : Type*) where
  keys : Finset ℝ → P → I → Finset κ
  core : Finset ℝ → I → κ → Finset ℝ
  weight : Finset ℝ → P → I → κ → ℝ

variable {κ : Type*}

/-- Nominal expense; only keys with few free vertices need be priced. -/
def Rack.cost (r : Rack I P κ) (V m : Finset ℝ) (p : P) (a : I) (z : κ) : ℝ :=
  if V.card ≤ (r.core m a z).card + 6 then r.weight m p a z else 0

/-- Total price of the high keys. -/
def Rack.price (r : Rack I P κ) (V m : Finset ℝ) (p : P) (a : I) : ℝ :=
  ∑ z ∈ r.keys m p a, r.cost V m p a z

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Pocket
