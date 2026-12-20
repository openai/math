module

public import OAI.NumberTheory.BSD.RADCOM.C11.Cal.Dummy
public import OAI.NumberTheory.BSD.RADCOM.C11.World.Guard
public import OAI.NumberTheory.BSD.RADCOM.C11.Cal.Market.Defs
public import OAI.NumberTheory.BSD.RADCOM.C11.Sec.Degree.Defs

/-!
# Tickets for calibration

`Desk`: primary Raw plus WordGrid, with a spare coordinate (dummy).
For section degree we ignore the dummy.

`Ticket`: two planes on a desk, an atlas and a chain; hence two
families of scalar degrees (`h`, `d`) parametrized by `Axis`, and
Euler numbers `e` from the primary degree.
Its `lot` reports the means on grades.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C11.CAL
open Sheet Filter
open scoped Topology

structure Desk (C : Sheet) [C.Tensor] [C.Linear KB] where
  W : C.Ob
  σ : Type
  J : Type
  I : Type
  Λ : Type
  [finiteσ : Fintype σ]
  [decσ : DecidableEq σ]
  [finiteI : Fintype I]
  [decI : DecidableEq I]
  [finiteΛ : Fintype Λ]
  [decΛ : DecidableEq Λ]
  [finiteJ : Fintype J]
  [decJ : DecidableEq J]
  r : Raw W σ
  grid : WordGrid W J Λ
  sel : Grid.Selection I J
  spare : J

variable {C : Sheet} [C.Tensor] [C.Linear KB]

namespace Desk
attribute [instance] finiteσ decσ finiteI decI finiteΛ decΛ finiteJ decJ

variable (D : Desk C)

def g := D.grid.letter.select D.sel

variable [C.Rectangle] [C.Length] [C.Complete]

structure Valid (β : Beta) (G : Guard C) : Prop where
  raw : D.r.Valid β
  guard : G.Holds D.r
  grid : D.grid.Valid
  spare : D.sel.Spare D.spare
  integral : D.grid.Integral D.r.words

end Desk

structure Ticket (D : Desk C) where
  atlas : Atlas D.I D.Λ
  X : Axis →ₗ[ℝ] QCol D.σ
  Y : Axis →ₗ[ℝ] (D.I → ℝ)
  c : FChain D.W.Lat

def Whole (y : Axis) : Prop := ∀ j, ∃ z : ℤ, y j = z

variable {D : Desk C} [C.Length] [C.Complete]

namespace Ticket
variable (p : Ticket D)

def h (x) := (D.r.words.letter (p.X x)).single

abbrev sec := D.g.dLat p.atlas

def test (y) := (1 : Beta).sq (p.Y y)

def d (y) := p.sec.test (p.test y)

def e (x y) := D.r.e (p.X x).cov (p.X y).cov

def lot : Lot where
  ι := p.c.ι
  w := p.c.mass
  g i x := (cond i (p.d x) (p.h x)).means p.c

def vh (x) := (p.h x).withinV p.c

def vd (y) := (p.d y).withinV p.c

structure Valid : Prop where
  strict : p.c.Strict
  h (x) : (p.h x).ChainReg p.c
  d : p.sec.ChainReg p.c
  flat (y l) : (p.test y).dot (p.atlas.cost l) = 0
  rational (y) (hy : Whole y) (i) : ∃ z : ℚ, p.Y y i = z

def Stable (f : D.W.End) : Prop :=
  ∀ a, f.arr.map (p.c.lo a) ≤ p.c.lo a ∧ f.arr.map (p.c.hi a) ≤ p.c.hi a

structure Ready : Prop where
  touch (f) : p.Stable (D.grid.letter.touch D.spare f)
  move (t) : p.Stable (D.grid.letter.move D.spare t)

end Ticket

/-- Squared polarization of a two-point moment. -/
def polar {X : Type*} [Add X] [Sub X] (f : X → X → ℝ) (x y : X) : ℝ :=
  (f (x+y) (x+y) - f (x+y) (x-y) - f (x-y) (x+y) + f (x-y) (x-y)) / 16

def Lot.corr (l : Lot) (k : ℝ) (i) (x y : Axis) :=
  l.gram i i x y - k * polar (l.gram i i) x y

def Ticket.defect (p : Ticket D) (β : Beta) (i : Bool) (x y : Axis) : ℝ :=
  cond i (-(p.lot.corr 1 true x y)) (p.e x y - p.lot.corr β false x y)

/-- Target right after stopping. -/
structure Calibrated [C.Rectangle] (β : Beta) (G : Guard C) (f : Filter ℕ) (K : ℕ)
    (D : ℕ → Desk C) (p : ∀ n, Ticket (D n)) : Prop where
  desk (n) : (D n).Valid β G
  valid (n) : (p n).Valid
  lot (n) : (p n).lot.Valid
  ready (n) : (p n).Ready
  defect (i x y) : Tendsto (fun n => (p n).defect β i x y) f (𝓝 0)
  mix (x y) :
    Tendsto (fun n => (p n).lot.gram false true x y) f (𝓝 (β.val⁻¹ * (x ⬝ᵥ y)^2))
  finite (n x) : (p n).vh x ≠ ⊤
  vh (x) : Tendsto (fun n => (p n).vh x) f (𝓝 0)
  vd (y) : Whole y → Tendsto (fun n => (p n).vd y) f (𝓝 0)
  fourth (r) : ∃ C, ∀ᶠ n in f, (p n).lot.fourth (test r) ≤ C
  cube (n r i) : |(p n).lot.c r i| ≤ K
  corners (r) : Tendsto (fun n => (p n).lot.avg fun i => (K - |(p n).lot.c r i|)^2) f (𝓝 0)

end OAI.NumberTheory.BSD.RADCOM.C11.CAL
