module

public import OAI.NumberTheory.Beal.Klein.Params
import OAI.NumberTheory.Beal.Klein.SieveVerifySyzygy
import OAI.NumberTheory.Beal.Klein.SieveVerifyBoxes
import OAI.NumberTheory.Beal.Klein.SieveSyzygyProof
import OAI.NumberTheory.Beal.Klein.SieveBoxesProof

/-!
# The syzygy sieve and box sieve for (3,4,7)

-/

namespace OAI.NumberTheory.Beal.Klein.Sieve

public theorem siftGoal : SiftGoal := Syzygy.sound Syzygy.verified

public theorem boxGoal : BoxGoal := Boxes.sound Boxes.verified

end OAI.NumberTheory.Beal.Klein.Sieve
