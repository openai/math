module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles.ALimit.Receipt
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles.ALimit.Construction.Construction

/-!
# Existence of the limiting arithmetic category
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles.ALimit
open SharedCat P2.H

universe v

theorem exists_receipt {I : Type v} (A : I → Arith.{v}) (u : Ultrafilter I)
    [CountablyIncomplete u] [∀ i, FrameCompat (A i)] :
    Nonempty (Receipt A u) := by
  exact Construction.exists_receipt A u

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles.ALimit
