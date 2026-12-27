module

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.TranslationPrice
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.MarketDay
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Entropy
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Read
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Framem
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Defs

/-!
Contact API for ordinary frames.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization

open P3
variable {I : Type} [Finite I] [LinearOrder I] (R : Realization) [R.World]

theorem sounder (m : ℕ) [NeZero m] (B : AxBlock ℝ I) :
    Sounder ((R.framem m).mat B)
      (R.apply m (R.paletteMod m B.s))
      (Real.log m / R.b ^ Nat.card I) := by
     let := Fintype.ofFinite I
     rw [Nat.card_eq_fintype_card]
     exact (R.framem_priced m B).sounder ((R.framem m).isPMat _).toIsSheaf

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization
