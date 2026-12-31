module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.MkRoster
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.OrdinaryAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.OrdinaryClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveGroupingKit
import OAI.NumberTheory.Langlands.PlaceTowerComp
import OAI.NumberTheory.Langlands.OC.BaseClosure
import OAI.NumberTheory.Langlands.OC.PrimeActClosure

/-!
# The podium: arithmetic equipment for comparison results

Use for price systems on all rational places.
In the all-rational version of the price theory
(book system on those places), use `mkRoster` to put together such a system, tower,
frame and ordinary-coordinate realization for application
of the sensor and packet arithmetic comparisons.
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Podium

open Arith _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed

theorem equipment (B : Base) [Full B.R] (ho : B.Ordinary) :
    SlopeTensor B.R ∧ Nonempty (∀ v : placesOf B ⊥, v.val.Central) ∧ B.Regular ∧
    B.R.Grouping ∧ B.R.GroupingEval ∧ OC.HavePrimeAct ∧ Nonempty PlaceTower := by
  have := ordinaryPricesAPI
  have := haveGroupingKit
  have := OC.baseAPI
  obtain ⟨st, _, c⟩ := OrdinaryPricesAPI.equipment ho ⊥
  exact ⟨st,c,OC.BaseAPI.regular ho,inferInstance,inferInstance,OC.havePrimeAct,inferInstance⟩

theorem prices (B : Base) [Full B.R] [SlopeTensor B.R]
    [∀ v : placesOf B ⊥, v.val.Central]
    (ho : B.Ordinary) (sep : ∃ _ : LengthComplete B.R.N, Separating B.R.N)
    (N : Type) [Finite N] [Nontrivial N] :
    HasPrices (placesOf B ⊥) N := by
  have := ordinaryPricesAPI
  exact OrdinaryPricesAPI.prices ho sep _ N

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Podium
