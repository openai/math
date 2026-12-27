module

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.TranslationPrice
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Refinement.Market
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Entropy
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Read
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Refinement.Frame
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Defs

/-!
Contact API for refined frames.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Refinement

open P2
variable {I : Type} [Finite I] [LinearOrder I]
variable {R : Realization} [R.World] {z : ℝ} {c p : Nat.Primes}
variable (M : Refinement R z c p)

theorem sounder (n : ℕ) (B : AxBlock (Axis z) I) :
    Sounder ((M.fplus n).mat B)
      (R.apply _ (M.palettePlus n B.s))
      (Real.log (c.val ^ n : ℕ) / R.b ^ Nat.card I) := by
     let := Fintype.ofFinite I
     rw [Nat.card_eq_fintype_card]
     exact (M.fplus_priced n B).sounder ((M.fplus n).isPMat _).toIsSheaf

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Refinement
