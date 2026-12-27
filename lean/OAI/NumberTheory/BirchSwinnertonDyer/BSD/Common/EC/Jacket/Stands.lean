module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Jacket
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Columns
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Anchorage

/-!
Generic fullness on a curve with a two-variable Jacket.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC

open P6 Patch Brand
open Nat (Primes)
open scoped PowerSeries.WithPiTopology

open Filter

variable {p : Primes}


lemma Jacket.stands {E : EC ℚ} {τ : Branch p} {vertical : Prop}
    (h : E.Jacket τ vertical) : E.Stands τ := by
  obtain ⟨a⟩ := h.anchorage; exact ⟨_,_,a.kato.eligible,a.model,a.volume⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC
