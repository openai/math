module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rope.Core

/-!
# Non-arrow steps
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Weft

open CategoryTheory Limits

open Rope

/-- All elementary operations except order arrows. -/
def quiet {P : Config} {a b} : Step P a b → Prop
  | .arr _ => False
  | _ => True

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Weft
