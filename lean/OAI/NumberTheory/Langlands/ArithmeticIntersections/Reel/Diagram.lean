module

public import OAI.NumberTheory.Langlands.Ac
public import OAI.NumberTheory.Langlands.OC.Small
public import OAI.NumberTheory.Langlands.PosReal

/-!
# Literal diagrams

Paper 1 §64. Literal matrices here have output coordinates as rows, as in
the rest of the project. A diagram of the relevant sort is a kind of
additive functor (actions unconstrained on some inputs). This core
definition is independent of varying curve domains.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel

open scoped Ac Topology
open Filter

/-- Finite shape, allowing sums of coordinate spaces on short and long
windows. -/
inductive Strip where
  | width (n : ℕ)
  | pair (X Y : Strip)
  | copies (n : ℕ) (X : Strip)

@[instance_reducible]
def Strip.idx : Strip → Type
  | .width n => Fin n
  | .pair X Y => X.idx ⊕ Y.idx
  | .copies n X => Fin n × X.idx

instance Strip.decEq : (X : Strip) → DecidableEq X.idx
  | .width n => inferInstanceAs (DecidableEq (Fin n))
  | .pair X Y =>
    let := decEq X
    let := decEq Y
    inferInstanceAs (DecidableEq (X.idx ⊕ Y.idx))
  | .copies n X =>
    let := decEq X
    inferInstanceAs (DecidableEq (Fin n × X.idx))

instance Strip.ft : (X : Strip) → Fintype X.idx
  | .width n => inferInstanceAs (Fintype (Fin n))
  | .pair X Y =>
    let := ft X
    let := ft Y
    inferInstanceAs (Fintype (X.idx ⊕ Y.idx))
  | .copies n X =>
    let := ft X
    inferInstanceAs (Fintype (Fin n × X.idx))

/-- Varying finite set of linear-growth cardinality and limiting rank.
We allow rank zero; to serve as a row for Jensen, take positive rank. -/
structure Block where
  strip : ℕ → Strip
  rank : ℝ
  tends : Tendsto (fun l => (Fintype.card (strip l).idx : ℝ) / l) atTop (𝓝 rank)

abbrev Block.idx (X : Block) (l : ℕ) := (X.strip l).idx

lemma Block.rank_nonneg (X : Block) : 0 ≤ X.rank :=
  ge_of_tendsto' X.tends fun _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

@[instance_reducible]
def Block.short : Block where
  strip := .width
  rank := 1
  tends := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop 0] with l hl
    change 1 = (Fintype.card (Fin l) : ℝ) / l
    rw [Fintype.card_fin, div_self (by positivity)]

@[instance_reducible]
def Block.pair (X Y : Block) : Block where
  strip l := .pair (X.strip l) (Y.strip l)
  rank := X.rank + Y.rank
  tends := by
    apply (X.tends.add Y.tends).congr
    intro l
    change _ = (Fintype.card (X.idx l ⊕ Y.idx l) : ℝ) / l
    rw [Fintype.card_sum, Nat.cast_add, add_div]

@[instance_reducible]
def Block.copies (X : Block) (n : ℕ) : Block where
  strip l := .copies n (X.strip l)
  rank := n * X.rank
  tends := by
    apply (X.tends.const_mul _).congr
    intro l
    change _ = (Fintype.card (Fin n × X.idx l) : ℝ) / l
    rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, mul_div_assoc]

/-- A matrix between blocks. -/
abbrev Ink (X Y : Block) (S : Type) :=
  (l : ℕ) → Matrix (Y.idx l) (X.idx l) S

namespace Ink

variable {X Y Z : Block} {S : Type}

def seq [Semiring S] (M : Ink X Y S) (N : Ink Y Z S) : Ink X Z S :=
  fun l => N l * M l

def id [Semiring S] (X : Block) : Ink X X S := fun _ => 1

def transpose (M : Ink X Y S) : Ink Y X S := fun l => (M l).transpose

/-- A simultaneous log-cost bound (unscaled). -/
def Bound [Norm S] (M : Ink X Y S) (c : ℝ) : Prop :=
  ∀ d > c, ∀ᶠ l in atTop, ∀ y x, ‖M l y x‖ ≤ Real.exp (d * l)

variable {p : ℕ} [Fact p.Prime]

/-- All entries eventually live in one finite extension. -/
def Fixed (M : Ink X Y (QpBar p)) : Prop :=
  ∀ᶠ E in OC.stages p, ∀ᶠ l in atTop, ∀ y x, M l y x ∈ E

/-- Validity for diagram laws. -/
structure Small (M : Ink X Y (QpBar p)) : Prop where
  fixed : M.Fixed
  bound : ∃ c, M.Bound c

end Ink

structure Diagram (p : ℕ) [Fact p.Prime] (C : Ac.{0}) where
  obj : Block → C
  map {X Y} : Ink X Y (QpBar p) → Mor (obj X) (obj Y)

variable {p : ℕ} [Fact p.Prime] {C : Ac.{0}}

structure Diagram.Law (d : Diagram p C) : Prop where
  id (X) : d.map (.id X) = aid _
  add {X Y} {M N : Ink X Y (QpBar p)} : M.Small → N.Small → d.map (M + N) = d.map M + d.map N
  seq {X Y Z} {M : Ink X Y (QpBar p)} {N : Ink Y Z (QpBar p)} :
    M.Small → N.Small → d.map (M.seq N) = d.map M ≫ₐ d.map N
  congr {X Y} {M N : Ink X Y (QpBar p)} :
    M.Small → (∀ᶠ l in atTop, M l = N l) → d.map M = d.map N

/-- All scales. -/
abbrev Shelf (p : ℕ) [Fact p.Prime] (C : Ac.{0}) :=
  PosReal → Diagram p C

/-- Common law for a shelf over local categories (prescribe rank and cost predicates). -/
structure Shelf.Law (d : Shelf p C) (rank : C → ℝ) (cost : ∀ {X Y : C}, Mor X Y → ℝ → Prop) :
    Prop where
  law (a) : (d a).Law
  rank_eq (a X) : rank ((d a).obj X) = X.rank
  cost_bound (a : PosReal) {X Y} {M : Ink X Y (QpBar p)} {c : ℝ} (h : M.Small)
    (b : M.Bound c) : cost ((d a).map M) (a * c : ℝ)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel

