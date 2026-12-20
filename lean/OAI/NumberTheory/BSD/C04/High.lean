module
public import OAI.NumberTheory.BSD.C02.Base

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C04
open BSD.C02 Filter

variable {I : Type}

/-- Each fixed number field is eventually available. -/
def Exhausts (u : Ultrafilter I) (K : I → NF) : Prop :=
  ∀ (F : IntermediateField ℚ ℂ) [NumberField F], ∀ᶠ i in u, F ≤ (K i).field

/-- The stronger exhaustion along a second parameter tending to infinity.
The field may depend arbitrarily on this parameter. -/
structure High (u : Ultrafilter I) (K : I → NF) (n : I → ℕ) : Prop where
  tendsto : Tendsto n u atTop
  contains (F : ℕ → IntermediateField ℚ ℂ) [∀ m, NumberField (F m)] :
    ∀ᶠ i in u, F (n i) ≤ (K i).field

theorem High.exhausts {u : Ultrafilter I} {K : I → NF} {n : I → ℕ}
    (h : High u K n) : Exhausts u K :=
  fun F _ => h.contains fun _ => F

end OAI.NumberTheory.BSD.C04
