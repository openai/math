module

public import OAI.NumberTheory.Langlands.Arch.Bridge
import OAI.NumberTheory.Langlands.Arch.Bridge.Average
import OAI.LieTheory.Langlands.FiniteDMClosure
import OAI.NumberTheory.Langlands.LocalFieldReal

/-!
# From matrix coefficient bounds to Whittaker decay (closure)
-/

namespace OAI.NumberTheory.Langlands.Arch

open LieTheory.Langlands

public theorem whBridge : WhBridge where
  decay {K} _ _ _ _ _ {_ _ π} h := by
    let := archAlgebra K
    have := finiteDM.{0}
    exact Bridge.whDecay h

end OAI.NumberTheory.Langlands.Arch
