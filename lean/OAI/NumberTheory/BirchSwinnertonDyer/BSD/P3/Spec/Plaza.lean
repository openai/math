module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Laurent.Plaza
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Formal.Target

/-!
# Plaza for the Laurent comparison

To avoid diamonds with the general Ind instances, in proofs about IP or PIP
use specifically this plaza, not an abstract one.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spec
open _root_.CategoryTheory CategoryTheory Limits BSDSpec.Laurent

abbrev plaza (C : P4.Context) : Plaza where
  Δ := Raw.Curr C
  inside := Formal.incl C
  inside_eq := rfl
  out := SharedCat.Pro.const
  out_eq := rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spec
