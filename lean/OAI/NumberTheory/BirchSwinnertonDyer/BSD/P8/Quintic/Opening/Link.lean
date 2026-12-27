module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Fiber.Setup.Exhaustion
public import OAI.NumberTheory.BirchSwinnertonDyer.Exhibit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Opening.Slots

/-!
# Compatibility of the hub and the coding
-/

set_option autoImplicit false
@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Opening

open Common CategoryTheory BSDSpec.Quintic.Theta
open P6.Three89 (F1 R)

attribute [local instance] field

abbrev setup := Fiber.recipe c
abbrev T := Fiber.exhibit c
abbrev load : X5.galPts := setup.carrier 1

lemma linkage : Linked b R T where
  rotation _ := rfl
  coord _ _ _ := by rw [F1.spec_resBCoord]; rfl
  point := rfl
  trace := ⟨load, by have h := setup.carrier_trace 1; rw [one_smul] at h; exact h, setup.carrier_delta 1⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Opening
