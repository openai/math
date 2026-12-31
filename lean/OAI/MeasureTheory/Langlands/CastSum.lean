module

public import Mathlib.Data.EReal.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs

@[expose] public section

open scoped ENNReal

namespace OAI.MeasureTheory.Langlands

variable {ι : Type*}

theorem ereal_sum (s : Finset ι) (f : ι → ℝ) :
    (↑(∑ i ∈ s, f i) : EReal) = ∑ i ∈ s, (f i : EReal) :=
  map_sum (⟨⟨(↑), EReal.coe_zero⟩, EReal.coe_add⟩ : ℝ →+ EReal) f s

theorem ereal_sum_enn (s : Finset ι) (f : ι → ℝ≥0∞) :
    (↑(∑ i ∈ s, f i) : EReal) = ∑ i ∈ s, (f i : EReal) :=
  map_sum (⟨⟨(↑), EReal.coe_ennreal_zero⟩, EReal.coe_ennreal_add⟩ : ℝ≥0∞ →+ EReal) f s

end OAI.MeasureTheory.Langlands
