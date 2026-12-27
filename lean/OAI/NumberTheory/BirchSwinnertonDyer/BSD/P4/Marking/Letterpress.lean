module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Marking.Stencil
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax.Msg.Develop

/-!
# Explicit location of the horizontal insertion

The `bleach` used to make finite local columns is precisely an insertion
on **any** tiny layout: after clearing, take the received letter,
descend to the marked slot, take sections (formula `Hue`).
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Marking

variable {Y} (B : Marking Y) (C : Context) (p : Nat.Primes)

theorem bleach_dab (X : Ribbon) (c k l : ℝ) :
    (B.msg p).Hue C X c k l (B.bleach C p X c k l) := by
  rw [bleach_pigment]
  exact (B.msg p).hue_spec C X c k l

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Marking
