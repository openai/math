module

public import OAI.NumberTheory.BSD.C04.G.P.Grid

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.BSD.C04.G.Round

variable {b : GRW} (r : Round b) {i : Fin b.D}

/-- A request: one cell, with its label. -/
abbrev Req (i : Fin b.D) := r.Label i × r.Cell i

/-- Stock of requests, specifying the prefixes consumed before a step. -/
abbrev Stock (i : Fin b.D) := Finset (r.Req i)

/-- A step. Its interval grade is at the indicated cell. -/
@[ext]
structure Step (i : Fin b.D) where
  cell : r.Cell i
  /-- Some (prior stock, label) for a forward step; none for a reverse step. -/
  prior : Option (r.Stock i × r.Label i)

/-- Address, read starting at the root at depth 0 (depth = number of steps read). -/
abbrev Addr := (i : Fin b.D) → r.Step i

variable {r}

/-- Mass of stock; relative to its parent. -/
def Stock.mass (s : r.Stock i) : ℝ := ∑ a ∈ s, r.mass i a.2

/-- Valid stocks: respecting the prefix order in each column at each label. -/
def Stock.Valid (s : r.Stock i) : Prop :=
  s.mass ≤ 1 ∧
  ∀ (l : r.Label i) (c c' : r.Cell i),
    c.col = c'.col → c.age ≤ c'.age → (l, c') ∈ s → (l, c) ∈ s

/-- Forward steps genuinely add a cell, to and from a valid stock.
Reverse steps are used only on the point axes. -/
def Step.Valid (p : r.Step i) : Prop :=
  match p.prior with
  | none => i ≠ 0
  | some (s, l) => s.Valid ∧ (l, p.cell) ∉ s ∧ Stock.Valid (insert (l, p.cell) s)

/-- Sufficient condition for the step intervals to occur (disjointly) in order. -/
def Step.Before (p p' : r.Step i) : Prop :=
  match p.prior, p'.prior with
  | some (s, l), some (s', _) => insert (l, p.cell) s ⊆ s'
  | none, none => p'.cell.age < p.cell.age
  | _, _ => False

def Addr.cells (a : r.Addr) : r.Cells := fun i => (a i).cell

def Addr.Valid (a : r.Addr) : Prop := ∀ i, (a i).Valid

/-- Valid to given depth. -/
def Addr.Sound (a : r.Addr) (t : ℕ) : Prop := ∀ i : Fin b.D, i.val < t → (a i).Valid

def Addr.Agree (a a' : r.Addr) (t : ℕ) : Prop := ∀ i : Fin b.D, i.val < t → a i = a' i

def Addr.Before (a a' : r.Addr) : Prop :=
  ∃ i : Fin b.D, a.Agree a' i.val ∧ (a i).Before (a' i)

/-- Forward steps respect the target labels (annotating exactly those steps
where they are needed). -/
def Addr.Tracks (a : r.Addr) (l : (i : Fin b.D) → r.Label i) : Prop :=
  ∀ i s l', (a i).prior = some (s, l') → l' = l i

variable (r)

/-- Normalized credit.
`rate` is the J increment across the given node interval, divided by that
interval's rank. `bill` uses the same denominator but only for the J
increment going up to the indicated cut within the interval.
`rate` bounds include reverse steps; only forward steps need `bill`.
-/
structure Credit where
  root : ℝ
  rate : r.Addr → ℕ → ℝ
  bill : r.Addr → (i : Fin b.D) → r.Stock i → ℝ

  root_mem : root ∈ Set.Icc (0 : ℝ) 1
  rate_zero (a : r.Addr) : rate a 0 = root
  /-- Agreement along prefixes. -/
  rate_congr {a a' : r.Addr} {t} : a.Agree a' t → rate a t = rate a' t

  bill_congr {a a' : r.Addr} {i : Fin b.D} :
    a.Agree a' i.val → bill a i = bill a' i

  rate_mem {a : r.Addr} {t} : t ≤ b.D → a.Sound t → rate a t ∈ Set.Icc (0 : ℝ) 1
  bill_mem {a : r.Addr} {i : Fin b.D} {s : r.Stock i} :
    a.Sound i.val → s.Valid → bill a i s ∈ Set.Icc 0 (rate a i.val)
  bill_step {a : r.Addr} {i : Fin b.D} {s l} :
    a.Sound (i.val + 1) → (a i).prior = some (s, l) →
    bill a i (insert (l, (a i).cell) s) - bill a i s =
      r.mass i (a i).cell * rate a (i.val + 1)
  bill_mono {a : r.Addr} {i : Fin b.D} {s t : r.Stock i} :
    a.Sound i.val → s.Valid → t.Valid → s ⊆ t →
    bill a i s ≤ bill a i t
  bill_supermod {a : r.Addr} {i : Fin b.D} {s t : r.Stock i} :
    a.Sound i.val → s.Valid → t.Valid → Stock.Valid (s ∩ t) → Stock.Valid (s ∪ t) →
    bill a i s + bill a i t ≤ bill a i (s ∩ t) + bill a i (s ∪ t)

end OAI.NumberTheory.BSD.C04.G.Round
