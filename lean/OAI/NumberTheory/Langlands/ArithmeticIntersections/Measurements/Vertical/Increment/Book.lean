module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Finite.Prod

public import OAI.NumberTheory.Langlands.Tensor.Format.LocalSum.LocalPi
public import Mathlib.Algebra.Ring.Subring.Basic

/-!
# The finite increment calculus

Standalone abstraction for the small-leg operation in Y:increment and P:pen. We will prove a finite comparison by ordinary
integer restrictions and a single face projection, **instead** of taking a
large tensor power to extract sectors. Thus this part does not incur losses or
require limits.

Tables are over a commutative ring (of polynomial sequences). Only entries in
a specified multiplicative monoid are used. This detail matters: intermediate
coefficients during translation/restoration should be kept legal even if sums
of arbitrary legal expressions are unavailable.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Increment

open Tensor

variable {X R α β γ : Type} [CommRing R]

/-- Slots at sites with total score. -/
structure Slots (X α : Type) where
  fmt : Format X α
  score : α → ℝ
  good : fmt.LocalSum score

namespace Slots

def single (x : X) (s : α → ℝ) : Slots X α :=
  ⟨.single x, s, .single ..⟩

def prod (A : Slots X α) (B : Slots X β) : Slots X (α × β) :=
  ⟨A.fmt.prod B.fmt, fun i => A.score i.1 + B.score i.2, A.good.prod B.good⟩

def pi {ι : Type} [Fintype ι] {τ : ι → Type} (A : ∀ i, Slots X (τ i)) :
    Slots X (∀ i, τ i) :=
  ⟨.pi (fun i => (A i).fmt), fun j => ∑ i, (A i).score (j i),
    (.congr (.pi (fun i => (A i).good)) (fun _ => finsum_eq_sum_of_fintype _))⟩

/-- Product splitting around a single leg, specifying the rest of the slots. -/
structure Cut (A : Slots X α) (x : X) (s : γ → ℝ) (B : Slots X β) where
  eqv : γ × β ≃ α
  layout (y i j) :
    A.fmt.eqAt y (eqv i) (eqv j) ↔
      (y = x → i.1 = j.1) ∧ B.fmt.eqAt y i.2 j.2
  score (i) : A.score (eqv i) = s i.1 + B.score i.2

end Slots

/-- Legal-entry table. -/
structure Table (X : Type) (M : Submonoid R) (α : Type) extends Slots X α where
  val : α → R
  legal (i) : val i ∈ M

variable {M : Submonoid R}

def Table.prod (A : Table X M α) (B : Table X M β) : Table X M (α × β) :=
  ⟨A.toSlots.prod B.toSlots, fun i => A.val i.1 * B.val i.2,
    fun _ => M.mul_mem (A.legal _) (B.legal _)⟩

/-- Order laws used at fixed price scene/kit. `le` can test against all
legal contexts; hence the tensor factor rule `prod`. -/
structure Market (X : Type) (M : Submonoid R) where
  le {α β : Type} [Finite α] [Finite β] : Table X M α → Table X M β → Prop
  trans {α β γ : Type} [Finite α] [Finite β] [Finite γ]
    {A : Table X M α} {B : Table X M β} {C : Table X M γ} :
    le A B → le B C → le A C
  prod {α β γ : Type} [Finite α] [Finite β] [Finite γ]
    {A : Table X M α} {B : Table X M β} :
    le A B → (C : Table X M γ) → le (A.prod C) (B.prod C)
  pull {α β : Type} [Finite α] [Finite β]
    {A : Table X M α} {B : Table X M β}
    (f : α → β) :
    A.fmt.IsFull →
    (∀ x i j, A.fmt.eqAt x i j → B.fmt.eqAt x (f i) (f j)) →
    (∀ i, A.score i = B.score (f i)) →
    (∀ i, A.val i = B.val (f i)) → le A B
  matrix {α β γ I J : Type} [Finite α] [Finite β] [Finite γ] [Finite I] [Fintype J]
    {A : Table X M α} {B : Table X M β}
    {x : X} {s : I → ℝ} {t : J → ℝ} {S : Slots X γ}
    (a : A.toSlots.Cut x s S) (b : B.toSlots.Cut x t S)
    (k : I → J → ℤ) :
    (∀ i j, k i j ≠ 0 → s i ≤ t j) →
    (∀ i v, A.val (a.eqv (i,v)) =
      ∑ j, ↑(k i j) * B.val (b.eqv (j,v))) → le A B
  face {α : Type} [Finite α]
    {A B : Table X M α}
    (g : α → ℝ) :
    A.toSlots = B.toSlots →
    B.fmt.LocalSum g →
    (∀ i, B.val i ≠ 0 → 0 ≤ g i) →
    (∀ i, A.val i = if g i = 0 then B.val i else 0) → le A B

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Increment

/-!
## Finite scalar models and request tables
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Increment

variable {X R α : Type} [CommRing R] {M : Submonoid R}

/-- Requesting powers of `u` at a site through the indicated cap, with a
possibly nonlinear score. -/
def req (u : M) (x : X) (s : ℕ → ℝ) (n : ℕ) : Table X M (Fin (n+1)) where
  toSlots := .single x (fun j => s j)
  val j := (u:R) ^ (j:ℕ)
  legal _ := M.pow_mem u.property _

def Absorbs (m : Market X M) (u : M) (x : X) (s : ℕ → ℝ) : Prop :=
  ∀ (n : ℕ) {α : Type} [Finite α] (t : Table X M α),
    m.le (t.prod (req u x s n)) t

/-- Scalar increment data. A score is specified by a slope with an optional
penalty; monotonicity needed is on the penalty. -/
structure Plan (X ι : Type) where
  row : X
  root : ℝ
  site : ι → X
  slope : ι → ℝ
  bid : ι → ℕ → ℝ
  last : ι

namespace Plan

abbrev Degree {ι : Type} (c : ι → ℕ) := ∀ i, Fin (c i + 1)

def total {ι : Type} [Fintype ι] {c : ι → ℕ} (z : Degree c) : ℕ :=
  ∑ i, (z i : ℕ)

variable {ι : Type} (p : Plan X ι)

def up (n : ℕ) := n * p.root
def ask (i : ι) (n : ℕ) := n * p.slope i

/-- The monotonicity hypothesis. -/
def Valid : Prop :=
  ∀ i j q, p.bid i (j+q) ≤ p.ask i j + p.bid i q

def Available (m : Market X M) (u : M) : Prop :=
  Absorbs m u p.row p.up ∧
    ∀ i, i ≠ p.last → Absorbs m u (p.site i) (p.bid i)

def rowScore (n : ℕ) (i : Fin (n+1)) := -(p.up i)

variable [Fintype ι]

def columns (v : ι → ℕ → ℝ) (c : ι → ℕ) : Slots X (Degree c) :=
  .pi fun i => .single (p.site i) (fun j => v i j)

def slots (v : ι → ℕ → ℝ) (n : ℕ) (c : ι → ℕ) :
    Slots X (Fin (n+1) × Degree c) :=
  .prod (.single p.row (p.rowScore n)) (p.columns v c)

variable (hz : ∀ z : ℤ, (z:R) ∈ M)
include hz

def model (v : ι → ℕ → ℝ) (n : ℕ) (c : ι → ℕ) :
    Table X M (Fin (n+1) × Degree c) where
  toSlots := p.slots v n c
  val b := if (b.1:ℕ) = total b.2 then 1 else 0
  legal _ := by split; exact M.one_mem; simpa using hz 0

end Plan
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Increment
