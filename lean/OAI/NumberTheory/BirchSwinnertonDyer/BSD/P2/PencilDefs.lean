module
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.PowerSeries.Order
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open scoped PowerSeries

namespace BSD.P2

local notation "𝕂" => AlgebraicClosure ℚ

structure PencilMon (G : Type) where
  gen : G
  x : ℕ
  y : ℕ

structure PencilData where
  Gen : Type
  [fin : Fintype Gen]
  unit : Gen
  start : Gen → ℕ
  table : Gen → Gen → PencilMon Gen →₀ 𝕂
  Point : Type
  tGen : Point → Gen → 𝕂⟦X⟧
  tX : Point → 𝕂⟦X⟧
  tY : Point → 𝕂⟦X⟧
  [hasPoint : Nonempty Point]

attribute [instance] PencilData.fin PencilData.hasPoint

namespace PencilData

variable (P : PencilData)

def deg : ℕ := Fintype.card P.Gen
abbrev Mon := PencilMon P.Gen

def weight (m : P.Mon) : ℕ := P.start m.gen + m.x + m.y


def term (p : P.Point) (m : P.Mon) : 𝕂⟦X⟧ :=
  P.tGen p m.gen * P.tX p ^ m.x * P.tY p ^ m.y

def expansion (p : P.Point) : (P.Mon →₀ 𝕂) →ₗ[𝕂] 𝕂⟦X⟧ :=
  Finsupp.linearCombination _ (P.term p)

def Pure (s : P.Mon →₀ 𝕂) (d : ℕ) : Prop :=
  ∀ m, s m ≠ 0 → P.weight m = d

structure Good : Prop where
  start_eq_zero (g : P.Gen) : P.start g = 0 ↔ g = P.unit
  table_weight (g h : P.Gen) : P.Pure (P.table g h) (P.start g + P.start h)
  table_integral (g h : P.Gen) (m) : IsIntegral ℤ (P.table g h m)
  expansion_table (p g h) : P.expansion p (P.table g h) = P.tGen p g * P.tGen p h
  gen_unit (p) : P.tGen p P.unit = 1
  frame (p) : P.tY p = 1 ∨ (P.tX p = 1 ∧ (P.tY p).constantCoeff = 0)
  divisor (s d) (hs : P.Pure s d) (h : s ≠ 0) :
    ∃ D : P.Point →₀ ℕ, (∀ p, (P.expansion p s).order = (D p : ℕ∞)) ∧
      D.sum (fun _ n => n) = d * P.deg
  divisible_X (s d) (hs : P.Pure s d)
      (h : ∀ p, (P.tX p).order ≤ (P.expansion p s).order) :
    ∀ m, s m ≠ 0 → 1 ≤ m.x

  divisible_Y (s d) (hs : P.Pure s d)
      (h : ∀ p, (P.tY p).order ≤ (P.expansion p s).order) :
    ∀ m, s m ≠ 0 → 1 ≤ m.y

end PencilData

structure Pencil extends PencilData where
  good : toPencilData.Good

end BSD.P2

end OAI.NumberTheory.BirchSwinnertonDyer
