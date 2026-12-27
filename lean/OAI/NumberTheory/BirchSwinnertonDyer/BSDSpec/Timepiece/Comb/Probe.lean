module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.CombSlot
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.Data.Nat.Prime.Defs

/-!
# Probes to read phase
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb

open scoped Classical

/-- Width phases; parameterized by **negative** log mod log p. -/
abbrev Phase (p : Nat.Primes) := AddCircle (Real.log (p : ℝ))

def phase (p : Nat.Primes) (r : ℝ) : Phase p :=
  (-Real.log r : ℝ)

/-- Probe recipe on an ordered pair, measured in units of the cell length
on the first (leaf) axis.
Work at a single cell pair. Split the leaf cell into intervals.
For each piece, rewrite out (leaf interval starting at `go`),
project to a target interval `[left,right)`,
rewrite back (leaf interval starting at `back`),
project to original cell piece.
Two open sets of offsets: translations place each piece in the outgoing
interval, hitting / missing the target. -/
structure Probe where
  cell : Bool → ℤ
  r : ℝ
  pos : 0 < r
  n : ℕ
  lo : Fin n → ℝ
  hi : Fin n → ℝ
  cover : (⋃ i, Set.Ico (lo i) (hi i)) = Set.Ico (cell false : ℝ) ((cell false : ℝ) + 1)
  disjoint {i j} : i ≠ j → Disjoint (Set.Ico (lo i) (hi i)) (Set.Ico (lo j) (hi j))
  go : Fin n → ℝ
  back : Fin n → ℝ
  left : Fin n → ℝ
  right : Fin n → ℝ
  fits (i) : Set.Ico (lo i) (hi i) ⊆ Set.Ico (back i) (back i + r)
  offset : Bool → Set ℝ
  open_offset (b) : IsOpen (offset b)

  hit (b i) : ∀ x ∈ Set.Ico (lo i) (hi i), ∀ d ∈ offset b,
    x + d ∈ Set.Ico (go i) (go i + r) ∧ (x + d ∈ Set.Ico (left i) (right i) ↔ b = true)
  /-- Textbook recipe: the two offsets are proper open intervals.
  On each piece the two destinations have joint span less than r;
  target is the second destination (written half-open).
  Thus `hit` says the destinations are disjoint and in the band. -/
  textbook : ∃ l r' : Bool → ℝ,
    (∀ b, l b < r' b ∧ offset b = Set.Ioo (l b) (r' b)) ∧
    (∀ i b c, hi i + r' b < lo i + l c + r) ∧
    (∀ i, lo i < hi i ∧ left i = lo i + l true ∧ right i = hi i + r' true)

/-- Open prediction sets, in dimensionless coordinates. -/
def Probe.region (Z : Probe) (p : Nat.Primes) (b : Bool) : Set (Phase p) :=
  {q | ∃ h > Z.r, phase p h = q ∧ ∃ k : ℤ, (k : ℝ) * h ∈ Z.offset b}

variable {A : Type*} [Ring A] {G : Grid A}

/-- Phases predicting b on this pair. -/
def Probe.predict (Z : Probe) (p : Nat.Primes) (P : G.Pair) (b : Bool) : Set (Phase p) :=
  {q | q - phase p (P.track false).scale ∈ Z.region p b}

/-- Probe operator. -/
def Probe.run [Calculus A] (Z : Probe) (W : Weft G) (P : G.Pair) : A :=
  let c := (P.track false).scale
  let S := P.strip false
  let write := (W.slot P (c * Z.r)).write false
  let M := ∑ i,
    let piece := S (c * Z.lo i) (c * Z.hi i)
    let target := S (c * Z.left i) (c * Z.right i)
    piece * write (c * Z.back i) * target * write (c * Z.go i) * piece
  M.entry Z.cell Z.cell

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb
