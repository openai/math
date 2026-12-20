module

public import Mathlib.Order.ModularLattice
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.UnitInterval

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.HeckeWeil.AR

/-- Length/longitude, in the current units. -/
class Len (L : Type*) where
  len : L → ℝ
export Len (len)

/-- A lattice with non-decreasing length. -/
class ValLat (L : Type*) extends Lattice L, Len L where
  len_mono : Monotone (len : L → ℝ)
  len_val (x y : L) : len (x ⊓ y) + len (x ⊔ y) = len x + len y
export ValLat (len_mono len_val)

/-- Extra hypothesis making length detect equality along monotone paths. -/
class Strict (L : Type*) [ValLat L] : Prop where
  strictMono_len : StrictMono (len : L → ℝ)
export Strict (strictMono_len)

/-- An additional weak valuation (for multiple simultaneous evaluations). -/
@[ext] structure Val (L : Type*) [Lattice L] where
  eval : L → ℝ
  mono : Monotone eval
  add (x y : L) : eval (x ⊓ y) + eval (x ⊔ y) = eval x + eval y

instance (L : Type*) [Lattice L] : CoeFun (Val L) (fun _ => L → ℝ) := ⟨Val.eval⟩

def lenVal (L : Type*) [ValLat L] : Val L := ⟨len, len_mono, len_val⟩

def gap {L : Type*} [ValLat L] (x y : L) : ℝ := len x - len (x ⊓ y)
def d1 {L : Type*} [ValLat L] (x y : L) : ℝ := gap x y + gap y x
def Val.gap {L : Type*} [Lattice L] (v : Val L) (x y : L) : ℝ := v x - v (x ⊓ y)

/-- Complete lattice of finite total rank; metric always d1. -/
class RankLat (L : Type*) extends CompleteLattice L, ValLat L, MetricSpace L where
  len_bot : len (⊥ : L) = 0
  dist_eq_d1 (x y : L) : dist x y = d1 x y
  strict : Strict L
  complete : CompleteSpace L
attribute [instance] RankLat.strict RankLat.complete
export RankLat (len_bot dist_eq_d1)

def total (L : Type*) [RankLat L] : ℝ := len (⊤ : L)

/-- Scalar translations and their rate (square speed). -/
class Shift (X : Type*) where
  shift : X → ℝ → X
  rate : ℝ
export Shift (shift rate)

/-- Real translations, and a length increasing at a specified rate under them. -/
class Axis (X : Type*) extends Len X, Zero X, Shift X where
  rate_nonneg : 0 ≤ rate
  shift_zero (x) : shift x 0 = x
  shift_shift (x) (s t : ℝ) : shift (shift x s) t = shift x (s + t)
  len_zero : len (0 : X) = 0
  len_shift (x) (s : ℝ) : len (shift x s) = len x + rate * s
namespace Axis
export Shift (shift rate)
end Axis
export Axis (rate_nonneg shift_zero shift_shift len_zero len_shift)

/-- Anchor/constant at scalar coordinate t. -/
def anchor {X : Type*} [Axis X] (t : ℝ) : X := shift 0 t

/-- Valuation compatibility: also translations are monotone in both arguments. -/
class ShiftLat (X : Type*) extends ValLat X, Axis X where
  shift_mono (s : ℝ) : Monotone (fun x : X => shift x s)
  monotone_shift (x : X) : Monotone (shift x)
export ShiftLat (shift_mono monotone_shift)

section
variable {X : Type*} [ShiftLat X]

/-- Bounded between anchors. -/
def Capped (x : X) : Prop := ∃ a b, anchor a ≤ x ∧ x ≤ anchor b

/-- Clipping to scalar bounds. -/
def clip (x : X) (a b : ℝ) : X := x ⊓ anchor b ⊔ anchor a

def InCap (a b : ℝ) (x : X) : Prop := anchor a ≤ x ∧ x ≤ anchor b

def call (x y : X) (s : ℝ) : ℝ := gap y (shift x s)

end

end OAI.NumberTheory.HeckeWeil.AR
