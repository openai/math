module
public import OAI.NumberTheory.BSD.C04.G.I.Round
public import Mathlib.Data.Prod.Lex
public import Mathlib.Data.Fintype.Order

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.C04.G.Round

structure Partition where
  n : ℕ
  x : Fin (n + 1) → ℝ
  strictMono : StrictMono x

namespace Partition

variable (p : Partition)

abbrev Idx := Fin p.n

def lo (i : p.Idx) := p.x i.castSucc

def hi (i : p.Idx) := p.x i.succ

def len (i : p.Idx) := p.hi i - p.lo i

def mark (a : ℝ) : Prop := ∃ i, p.x i = a

def first := p.x 0

def last := p.x (Fin.last _)

def cells (a b : ℝ) : Finset p.Idx :=
  {i | a ≤ p.lo i ∧ p.hi i ≤ b}

def unit : Partition where
  n := 1
  x i := (i:ℕ)
  strictMono := fun _ _ h ↦ Nat.cast_lt.mpr h

instance : Inhabited Partition := ⟨unit⟩

end Partition

variable {b : GRW} (r : Round b)

abbrev Pos := Fin r.k ×ₗ Fin (r.N^6)
abbrev Label (i : Fin b.D) := Fin (r.count i)

def radius : ℝ := (r.N:ℝ)^(-0.5:ℝ)

abbrev H (j : r.J) (i : Fin b.D) := r.aperture i (j i)

structure AgeSpec (i : Fin b.D) (p : Partition) : Prop where
  first : p.first = 0
  last : p.last = r.radius
  H (j : r.J) : p.mark (r.H j i)
  eps (j : r.J) : p.mark (r.eps * r.H j i)
  length (a : p.Idx) : p.len a ≤ Real.exp (-(r.T:ℝ)^3)

structure ColSpec (p : Partition) : Prop where
  first : p.first = -r.radius
  last : p.last = r.radius
  zero : p.mark 0
  neg (j : r.J) : p.mark (-r.ell j)
  pos (j : r.J) : p.mark (r.ell j)
  eps_neg (j : r.J) : p.mark (-(r.eps * r.ell j))
  eps_pos (j : r.J) : p.mark (r.eps * r.ell j)
  band_lo (j bin g) : p.mark (r.ell j * r.offset bin g)
  band_hi (j bin g) : p.mark (r.ell j * (r.offset bin g + 1))
  start_lo (j bin) {x : ℝ} (hx : x = 0 ∨ x = 1) : p.mark (r.ell j * r.start bin x)
  start_hi (j bin) {x : ℝ} (hx : x = 0 ∨ x = 1) : p.mark (r.ell j * (r.start bin x + 1))

def col (i : Fin b.D) : Partition :=
  if i = 0 then Classical.epsilon r.ColSpec else .unit

def age (i : Fin b.D) : Partition :=
  Classical.epsilon (r.AgeSpec i)

/-- Column × age cell. The order is lexicographic with **age** primary. -/
@[ext]
structure Cell (i : Fin b.D) where
  col : (r.col i).Idx
  age : (r.age i).Idx

def cellEquiv (i : Fin b.D) : r.Cell i ≃ (r.col i).Idx × (r.age i).Idx where
  toFun c := (c.col, c.age)
  invFun c := ⟨c.1, c.2⟩

instance (i : Fin b.D) : Fintype (r.Cell i) := .ofEquiv _ (r.cellEquiv i).symm

instance (i : Fin b.D) : LinearOrder (r.Cell i) :=
  LinearOrder.lift' _ (((r.cellEquiv i).trans (.prodComm _ _)).trans toLex).injective

lemma Cell.le_iff {r : Round b} {i : Fin b.D} {c d : r.Cell i} :
    c ≤ d ↔ c.age < d.age ∨ c.age = d.age ∧ c.col ≤ d.col :=
  Prod.Lex.toLex_le_toLex (x := (c.age, c.col)) (y := (d.age, d.col))

lemma Cell.lt_iff {r : Round b} {i : Fin b.D} {c d : r.Cell i} :
    c < d ↔ c.age < d.age ∨ c.age = d.age ∧ c.col < d.col :=
  Prod.Lex.toLex_lt_toLex (x := (c.age, c.col)) (y := (d.age, d.col))

abbrev Cells := (i : Fin b.D) → r.Cell i

def denom (i : Fin b.D) : ℝ := if i = 0 then b.W * (r.d:ℝ) else (b.R:ℝ)

def mass (i : Fin b.D) (c : r.Cell i) : ℝ :=
  (r.col i).len c.col * (r.age i).len c.age / r.denom i

def vol (m : r.Cells) : ℝ := ∏ i, r.mass i (m i)

/-- Rectangle on one axis: whole cells between columns, age up to h. -/
def rect (i : Fin b.D) (l u h : ℝ) : Finset (r.Cell i) :=
  {c | c.col ∈ (r.col i).cells l u ∧ (r.age i).hi c.age ≤ h}

variable (j : r.J)

def fullLo (i : Fin b.D) : ℝ := if i = 0 then -r.ell j else 0
def fullHi (i : Fin b.D) : ℝ := if i = 0 then r.ell j else 1

def full (i : Fin b.D) : Finset (r.Cell i) :=
  r.rect i (r.fullLo j i) (r.fullHi j i) (r.H j i)

def initial (i : Fin b.D) : Finset (r.Cell i) :=
  r.rect i (r.fullLo j i) (r.fullHi j i) (r.eps * r.H j i)

def bandLo (bin : Fin r.n) (g : r.Grid) (i : Fin b.D) : ℝ :=
  if i = 0 then r.ell j * r.offset bin g else 0

def bandHi (bin : Fin r.n) (g : r.Grid) (i : Fin b.D) : ℝ :=
  if i = 0 then r.ell j * (r.offset bin g + 1) else 1

def band (bin : Fin r.n) (g : r.Grid) (i : Fin b.D) : Finset (r.Cell i) :=
  r.rect i (r.bandLo j bin g i) (r.bandHi j bin g i) (r.H j i)

def raw (m : r.Cells) : ℝ :=
  max (1 - ∑ i, (r.age i).hi (m i).age / r.H j i) 0

def score (bin : Fin r.n) (g : r.Grid) (m : r.Cells) : ℝ :=
  if m 0 ∈ r.band j bin g 0 then r.raw j m else 0

/-- Mean sampled score in one band. Expressed via the unmasked score
by column-independence (so syntactically band-independent). -/
def mean : ℝ :=
  (r.ell j / (2 * r.radius)) * ∑ m, r.raw j m * r.vol m

/-- SD of Gaussian test. -/
def sd : ℝ :=
  Real.sqrt ((r.ell j / (2 * r.radius)) * ∑ m, (r.raw j m)^2 * r.vol m)

/-- Moment control for the discrete sampled profiles. -/
def Moments : Prop :=
  |r.mean j - r.m j| ≤ (r.T:ℝ)⁻¹ ∧ |r.sd j - r.sigma j| ≤ (r.T:ℝ)⁻¹

end OAI.NumberTheory.BSD.C04.G.Round
