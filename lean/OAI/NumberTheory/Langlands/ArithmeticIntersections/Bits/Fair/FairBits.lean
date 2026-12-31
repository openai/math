module

public import Mathlib.MeasureTheory.Function.L2Space

/-!
# Independent fair bits
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Bits
open Filter MeasureTheory
open scoped Topology ENNReal

variable {Ω I : Type} [MeasurableSpace Ω]

/-- Fair independent generating bits, using probabilities of finite cylinders. -/
structure Fair (μ : Measure Ω) (b : I → Set Ω) : Prop where
  meas (i) : MeasurableSet (b i)
  prob (s : Finset I) (v : I → Bool) :
    μ.real (⋂ i ∈ s, if v i then b i else (b i)ᶜ) = (1 / 2) ^ s.card
  generates (A) (ha : MeasurableSet A) :
    ∃ A', MeasurableSet[MeasurableSpace.generateFrom (Set.range b)] A' ∧ A =ᵐ[μ] A'

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Bits
