module

public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Set.Basic

/-!
# Positive spectrum and additive budgets

TP packet calculus (Paper 9 §SE/WALL/RAD).
This file is foundational. No entropy assumptions.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

/-- An interval for spectral slices. We think "(lo,hi]", but if `lo = 0` we keep
zero as well. Hence `hi > 0`. For estimates we use the closed interval
`Band.range`. Positive bands are those with `0 < lo`. -/
@[ext] structure Band where
  lo : ℝ
  hi : ℝ
  lo_nonneg : 0 ≤ lo
  lo_le_hi : lo ≤ hi
  hi_pos : 0 < hi

namespace Band

def Pos (I : Band) : Prop := 0 < I.lo

def range (I : Band) := Set.Icc I.lo I.hi

instance : PartialOrder Band where
  le I J := J.lo ≤ I.lo ∧ I.hi ≤ J.hi
  le_refl _ := ⟨le_rfl, le_rfl⟩
  le_trans _ _ _ h k := ⟨k.1.trans h.1, h.2.trans k.2⟩
  le_antisymm _ _ h k := Band.ext (le_antisymm k.1 h.1) (le_antisymm h.2 k.2)

/-- From zero to t. -/
@[simps!] def upto (t : ℝ) (ht : 0 < t) : Band := ⟨0, t, le_rfl, ht.le, ht⟩

@[simps!] def unit : Band := upto 1 one_pos

@[simps!] def high : Band := ⟨1 / 2, 1, one_half_pos.le, (half_lt_self one_pos).le, one_pos⟩

instance : Add Band := ⟨fun I J => ⟨I.lo + J.lo, I.hi + J.hi,
  add_nonneg I.lo_nonneg J.lo_nonneg, add_le_add I.lo_le_hi J.lo_le_hi, add_pos I.hi_pos J.hi_pos⟩⟩

@[simp] theorem lo_add (I J : Band) : (I + J).lo = I.lo + J.lo := rfl
@[simp] theorem hi_add (I J : Band) : (I + J).hi = I.hi + J.hi := rfl

/-- Dilation by a strictly positive real number. -/
@[simps!] def scale (I : Band) (a : ℝ) (ha : 0 < a) : Band where
  lo := a * I.lo
  hi := a * I.hi
  lo_nonneg := mul_nonneg ha.le I.lo_nonneg
  lo_le_hi := mul_le_mul_of_nonneg_left I.lo_le_hi ha.le
  hi_pos := mul_pos ha I.hi_pos

/-- Adjacent split: I breaks into L then H. -/
structure Split (I L H : Band) : Prop where
  lo : L.lo = I.lo
  mid : L.hi = H.lo
  hi : H.hi = I.hi

end Band

/-- Spectral packet projections: `cut a` keeps frequencies through a.
The term at zero, if any, is counted below *every* positive cut.
We specify only finite splitting rules (not convergence at boundaries).
No exhaustion/separation required. -/
structure Spectrum (R : Type) [CommRing R] where
  cut : ℝ → R →+ R
  cut_nonpos {a : ℝ} (ha : a ≤ 0) (x : R) : cut a x = 0
  cut_cut (a b : ℝ) (x : R) : cut a (cut b x) = cut (min a b) x
  cut_one {a : ℝ} (ha : 0 < a) : cut a 1 = 1
  mul_below_pos {a b : ℝ} {x y : R} (ha : 0 < a) (hb : 0 < b)
    (hx : cut a x = x) (hy : cut b y = y) : cut (a + b) (x * y) = x * y
  mul_above_nonneg {a b : ℝ} {x y : R} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : cut a x = 0) (hy : cut b y = 0) : cut (a + b) (x * y) = 0

variable {R : Type} [CommRing R]

namespace Spectrum

variable (A : Spectrum R)

def Below (a : ℝ) (x : R) : Prop := A.cut a x = x

def Above (a : ℝ) (x : R) : Prop := A.cut a x = 0

def slice (I : Band) : R →+ R := A.cut I.hi - A.cut I.lo

/-- The additive subgroup spectrally supported in I, i.e. slice equals identity. -/
def part (I : Band) : AddSubgroup R where
  carrier := {x | A.slice I x = x}
  zero_mem' := map_zero _
  add_mem' := by
    intro x y hx hy
    show A.slice I _ = _
    rw [map_add, show A.slice I x = x from hx, show A.slice I y = y from hy]
  neg_mem' := by
    intro x hx
    show A.slice I _ = _
    rw [map_neg, show A.slice I x = x from hx]

/-- Multiplication by an element respects all spectral projections. -/
def Static (x : R) : Prop := ∀ (a : ℝ) (y : R), A.cut a (x * y) = x * A.cut a y

end Spectrum

/-- Spectral packet projections with a lattice of additive pole budgets (boxes). -/
structure Budget (R U : Type) [CommRing R] [AddCommGroup U] [Lattice U]
    extends Spectrum R where
  box : U → AddSubgroup R
  box_inf (p q : U) : box (p ⊓ q) = box p ⊓ box q
  one_mem : (1 : R) ∈ box 0
  cut_mem {p : U} {x : R} (a : ℝ) (hx : x ∈ box p) : cut a x ∈ box p
  mul_mem {p q : U} {x y : R} (hx : x ∈ box p) (hy : y ∈ box q) :
    x * y ∈ box (p + q)

/-- A box on a spectral interval. -/
def Budget.wire {U : Type} [AddCommGroup U] [Lattice U]
    (B : Budget R U) (I : Band) (p : U) : AddSubgroup R :=
  B.part I ⊓ B.box p

end OAI.NumberTheory.Langlands.BlochKato.TP
