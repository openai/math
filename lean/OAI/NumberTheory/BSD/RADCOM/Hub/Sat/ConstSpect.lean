module
public import OAI.NumberTheory.BSD.RADCOM.Hub.Sat.Return
import OAI.NumberTheory.BSD.RADCOM.Hub.Spect.Limit

/-! Bridge spectator test limit to saturation returns via constants. -/

namespace OAI.NumberTheory.BSD.RADCOM.Coh
open Sheet Filter

public theorem provideConstSpect : ConstSpect where
  spect L F := by
    intro T P _ _ n D K K' r h
    exact SpectBound.limit (F.link _) (F.link _)
      (K := fun _ => K) (K' := fun _ => K')
      (D := fun _ => D)
      (by rw [← F.link_mul]; exact F.const_cut h.1)
      (fun j => F.const_cut (h.2 j)) (fun j => F.const_cut (h.3 j))
      tendsto_const_nhds (.of_forall fun _ => h)

end OAI.NumberTheory.BSD.RADCOM.Coh
