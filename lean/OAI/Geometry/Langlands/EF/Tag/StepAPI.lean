module

public import OAI.Geometry.Langlands.EF.Tag.API
public import OAI.Geometry.Langlands.EF.Obar

/-!
# Iteration format and the one-step theorem

A plan has a **cell tensor** that it replicates many times. More precisely,
we sum over a small parameter space. Each term is a power of two times the
product of cell tensors, with the following data allowed to depend on the term:

* which workers the different cells get their pins from;
* a short descriptor at each cell (extra pins).

We need a simple trivalent realization of how the parameter controls these.

In general the cell tensor is not yet trivalent at small volume: we still have
a stock of tagged permutations plugged in. The external iteration strategy
is to reduce the address lengths of the tags repeatedly, at the cost of a
bounded multiplicative increase in total tensor volume per step (our gauge
of volume roughly counts all the payload bits of the tags). At each step we
fuse cells into bigger cells *adaptively*. This lets us pool the stock, so that
we don't have to pay a worst-case cost *per old cell*.

The one-step theorem is the iteration core: suppose we have a lemma just
about *one* cell, giving an expansion and the pooling property (see `Expands`).
Then, under some bookkeeping assumptions, we get the next plan with one pool
per new cell. This implication is `StepTheorem`.
-/

@[expose] public section

noncomputable section

namespace OAI.Geometry.Langlands.EF.Tag

open Filter

/-- A stock of tensors (grouped as one tensor). -/
structure Stock where
  Port : Type
  [bits : Bits Port]
  value : Port → ℤ

attribute [instance] Stock.bits

/-- Trivalent realization at given volume *apart from* the stock. We also
track a height bound for the entries with stock unplugged. -/
def Stock.Makes (S : Stock) (tv h : ℕ) {α : Type} [Bits α] (T : α → ℤ) : Prop :=
  ∃ F : α × S.Port → ℤ,
    TV tv F ∧ (∀ x, |F x| ≤ 2 ^ h) ∧
      ∀ x, T x = ∑ᶠ p, F (x, p) * S.value p

/-- We work internally with bit-vector names for the workers. No need for
an invariant of assignment without repetition. -/
abbrev Addr (s : Scale) := BitVec (s.n ^ 10)

structure Plan (s : Scale) (k : ℕ) (β : Type) (m b : ℕ) where
  D : Type
  [bitsD : Bits D]
  S : Type
  [bitsS : Bits S]
  cell : D × (Fin b → Pin s k β) → ℤ
  /-- Validity of the term, exponent, and for each cell the cell descriptor
  and the worker names. -/
  desc : S → Bool × s.Cost × (Fin m → D × (Fin b → Addr s))

attribute [instance] Plan.bitsD Plan.bitsS

section Plan

variable {s : Scale} {k : ℕ} {β : Type} {m b : ℕ}

def Plan.eval (p : Plan s k β m b) (x : Addr s → Pin s k β) : ℚ :=
  ∑ᶠ w, if (p.desc w).1 then
      2 ^ s.exp (p.desc w).2.1 *
        ∏ᶠ i, (p.cell (((p.desc w).2.2 i).1, fun j => x (((p.desc w).2.2 i).2 j)) : ℚ)
    else 0

structure Plan.Good (p : Plan s k β m b) (q H : ℕ) : Prop where
  widthD : width p.D ≤ b * q * s.T
  widthS : width p.S ≤ q * s.T ^ 2
  tc : TC (q * s.T ^ 10) p.desc
  range w : (p.desc w).1 = true → (s.exp (p.desc w).2.1).natAbs ≤ H * (q * s.e)

end Plan

/-- Volume gauge per cell with `b` workers' pins. -/
def vol (s : Scale) (q b : ℕ) := q * (b * s.r)

/-- Capacity per axis for catalysts at that cell. -/
def cap (s : Scale) (q b : ℕ) := (q - 1) * (b * s.r)

abbrev Digit (s : Scale) := BitVec (8 * s.h)

/-- Summary at a cell: positive, negative, positive, negative shifts, then
a load score. -/
abbrev Mark (s : Scale) :=
  ((Digit s × Digit s) × (Digit s × Digit s)) × Digit s

def wt (s : Scale) (z : Mark s) : Obar.Weight :=
  ((z.1.1.1.toNat, z.1.1.2.toNat), (z.1.2.1.toNat, z.1.2.2.toNat))

def score (s : Scale) (maxScore : ℕ) (z : Mark s) : ℕ :=
  min z.2.toNat maxScore

def catalyst {A : Type} {k : ℕ} (x : Axis k → A) : ℤ :=
  iv (∀ i, x (i, false) = x (i, true))

/-- Single-cell expansion tensor conditions. -/
structure Expansion (s : Scale) (k q b f H : ℕ) (d : ℝ)
    {α A : Type} [Bits α] [Bits A]
    (T : α → ℤ)
    (newStock : Stock)
    (leaf : Mark s → (Axis k → A) → α → ℤ) : Prop where
  /-- Dyadic expansion of the cell tensor times catalyst wires.
  No errors, but conditions for trimming global shifts later. -/
  four a x : Obar.Four (2 * H * vol s q b) (wt s) (T x * catalyst a) (fun z => leaf z a x)
  /-- With cell pins at center, and catalysts at their axes. The larger
  the load score, the cheaper the tensor. Large shifts may offset this. -/
  cheap z : CheapCtx
    (2 * (k : ℝ) * cap s q b +
      d * (8 * (vol s q b : ℝ) - score s (f * vol s q b) z +
        Obar.mass (wt s z) / (128 * (H : ℝ))))
    (fun a x => (leaf z a x : ℚ))
  /-- Implementation via the new stock, with cell summaries as additional
  pins. Only required correct for pools with low total score. -/
  pool (I : Type) [Finite I] (hI : Nat.card I = f * q ^ k) :
    ∃ P : (I → Mark s × (Axis k → A) × α) → ℤ,
      newStock.Makes (Nat.card I * (2 * s.t * vol s q b)) (Nat.card I * (2 * H * vol s q b)) P ∧
      ∀ x : I → Mark s × (Axis k → A) × α,
        (∑ᶠ i, score s (f * vol s q b) (x i).1) ≤ Nat.card I * (64 * vol s q b) →
        P x = ∏ᶠ i, leaf (x i).1 (x i).2.1 (x i).2.2

def Expands (s : Scale) (k q b f H : ℕ) (d : ℝ)
    {α : Type} [Bits α] (T : α → ℤ) (newStock : Stock) : Prop :=
  ∀ (A : Type) [Bits A], width A = cap s q b →
    ∃ leaf : Mark s → (Axis k → A) → α → ℤ, Expansion s k q b f H d T newStock leaf

/-- Volume-normalized trivalent realization at one cell. -/
def Ready (s : Scale) (q b H : ℕ) (S : Stock) {α : Type} [Bits α] (T : α → ℤ) : Prop :=
  S.Makes (s.t * vol s q b) (H * vol s q b) T

/-- Factor of volume growth per step. -/
def ratio : ℕ := 2 ^ 23

/-- Iteration one-step statement at a scale. -/
def StepAt (s : Scale) (k f H : ℕ) (d η : ℝ) : Prop :=
  ∀ (q m b m' b' : ℕ),
    s.t ^ 4 ≤ q → q ≤ s.t ^ 7 →
    m * b = s.T → m = m' * (f * q ^ k) → b' = f * q ^ k * b →
  ∀ (β : Type) [Bits β] (p : Plan s k β m b) (newStock : Stock),
    p.Good q H → Expands s k q b f H d p.cell newStock →
      ∃ p' : Plan s k β m' b',
        p'.Good (ratio * q) H ∧ Ready s (ratio * q) b' H newStock p'.cell ∧
        Err s k ((2 * (k : ℝ) - 2 * η) * s.e) ((s.e : ℤ) * s.t ^ 9) ((s.e : ℤ) * s.t)
          (fun x => p.eval x - p'.eval x)

def StepTheorem : Prop :=
  ∀ L k f H : ℕ, 100 ≤ L → 1 ≤ k → 0 < f → 100 * k ≤ H →
  ∀ d : ℝ, 0 < d → ∃ η : ℝ, 0 < η ∧ ∀ᶠ n in atTop, StepAt ⟨L, n⟩ k f H d η

/-!
## Iteration interface

The following two lemmas will suffice to get tag removal
from the one-step theorem.

* The **local reductions** should yield a complete schedule
  (entire ladder of steps, each with its single-cell expansion).
* At the end, we should be able to render the plan as a trivalent
  tensor with XOR symmetry.
-/

structure Schedule (s : Scale) (k f H : ℕ) (d : ℝ) where
  J : ℕ
  m : ℕ → ℕ
  b : ℕ → ℕ
  q : ℕ → ℕ
  stock : ℕ → Stock
  short : J ≤ s.n
  size i : i ≤ J → m i * b i = s.T
  lo i : i ≤ J → s.t ^ 4 ≤ q i
  hi i : i ≤ J → q i ≤ s.t ^ 7
  b₀ : b 0 = 1
  replicas : s.H ∣ m J
  q_succ i : i < J → q (i + 1) = ratio * q i
  b_succ i : i < J → b (i + 1) = f * q i ^ k * b i
  m_succ i : i < J → m i = m (i + 1) * (f * q i ^ k)
  start {α : Type} [Bits α] (R : α → ℤ) :
    HasTag s.h s.h (s.r * s.t ^ 4) (s.r * s.t ^ 4) R →
    Ready s (q 0) (b 0) H (stock 0) R
  expand (i) (hi : i < J) {α : Type} [Bits α] (R : α → ℤ) :
    Ready s (q i) (b i) H (stock i) R →
    Expands s k (q i) (b i) f H d R (stock (i + 1))
  finish {α : Type} [Bits α] (R : α → ℤ) :
    Ready s (q J) (b J) H (stock J) R →
    TV (b J * s.r * s.t ^ 12) R

def Schedules (k : ℕ) : Prop :=
  ∀ L : ℕ, 100 ≤ L → ∃ (f H : ℕ) (d : ℝ),
    0 < f ∧ 100 * k ≤ H ∧ 0 < d ∧ ∀ᶠ n in atTop, Nonempty (Schedule ⟨L, n⟩ k f H d)

def RenderAt (s : Scale) (k H : ℕ) : Prop :=
  ∀ (β : Type) [Bits β], width β ≤ s.r * s.t →
  ∀ m b q : ℕ, m * b = s.T → s.H ∣ m → q ≤ s.t ^ 7 →
  ∀ p : Plan s k β m b, p.Good q H → TV (b * s.r * s.t ^ 12) p.cell →
  ∀ e : Addr s ≃ Workers s,
    ∃ o : Output s k β, o.Good ∧ ∀ x, o.eval x = p.eval (x ∘ e)

def Renders : Prop :=
  ∀ L k H : ℕ, 100 ≤ L → ∀ᶠ n in atTop, RenderAt ⟨L, n⟩ k H

end OAI.Geometry.Langlands.EF.Tag
