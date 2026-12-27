module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.CM
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Jacket
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Recognize
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Cant.Concert

/-!
# CM two-variable supply
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC

open P6 Patch Brand Prim Filter

/-- Isogeny to one curve (independent of p) with two-variable
Euler-system drift, hitting the normalized critical class.
Including vertical hypotheses except finitely many p. -/
theorem cm_jacket (E : EC ℚ) (h : CM E) :
    ∃ A : EC ℚ, E.Isogenous A.toGS ∧
      (∀ p (τ : Branch p), A.Jacket τ False) ∧
      ∀ᶠ p in cofinite, ∀ τ : Branch p, A.Jacket τ True := by
    obtain ⟨palette,he⟩ := cm_palette E h
    exact ⟨refE,he,fun _ => Cant.jacket_soft, Cant.often_free.mono fun _ u τ => Cant.jacket_hard τ u⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC
