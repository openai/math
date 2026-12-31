module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Rights
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Task.Rate

/-!
# Bid from a regular list of quotations
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain

set_option autoImplicit false
open LatticeModifications Supply PIT Emission Cache Cuisine
open scoped Ac

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
  {I : Type} {U : UFrame I} {A : Theme I}
  {x : Years K A} {m : A.Records}
  {F : Type} [Field F] [NumberField F] {S : FieldSetup F}

abbrev Roll (S : FieldSetup F) (x : Years K A) (U : UFrame I) (m : A.Records) :=
  ℚ → Recipe U (x.lamp m) (Worth.Mask S)

abbrev Roll.bids (r : Roll S x U m) (w : S.clock.Panel → ℝ)
    (τ : Task (Worth.Mask S)) : Grant (Worth.Mask S) x U m :=
  ⟨r τ.a, τ.rate S 0 w⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain
