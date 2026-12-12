module

public import OAI.AlgebraicGeometry.ZilberPink.Availability.ScalarCost

/-! Dyadic integral matrices have limited cost. -/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.ZilberPink.Availability

open OAI.NumberTheory.Transcendence Groups
open Nonstandard

variable [M : World] [Arith M] [TwoAdic M]

variable {i j l : Type}
open Matrix

abbrev dyMap := algebraMap (★ℤ_[2]) (★ℚ_[2])
abbrev dyGL [Fintype i] [DecidableEq i] : GL i (★ℤ_[2]) →* GL i (★ℚ_[2]) :=
  GeneralLinearGroup.map dyMap

lemma dy_hold (x : ★ℤ_[2]) : Holds Limited (dyMap x) := by
  refine Holds.of_le Limited.one ?_
  rw [abv_qtNorm,dyMap,← coeAP, ← TwoAdic.coer]
  exact TwoAdic.bound x

lemma dy_max (f : Matrix j i (★ℤ_[2])) : MaxEntry Limited (f.map dyMap) := fun _ _ => dy_hold _

lemma dy_both [Fintype i] [DecidableEq i] (g : GL i (★ℤ_[2])) :
    Both Limited (dyGL g) := ⟨dy_max _,by rw [← map_inv]; exact dy_max _⟩

end OAI.AlgebraicGeometry.ZilberPink.Availability
