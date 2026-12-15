module

public import OAI.NumberTheory.Beal.JetBounds.JetLaws
public import OAI.NumberTheory.Beal.Profile.Rules
import OAI.NumberTheory.Beal.Jets.PrismConstruction
import OAI.NumberTheory.Beal.Jets.Lower
import OAI.NumberTheory.Beal.JetBounds.Taper
import OAI.NumberTheory.Beal.JetBounds.Sweep
import OAI.NumberTheory.Beal.JetBounds.FlagOverlap
import OAI.NumberTheory.Beal.JetBounds.Cover

set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Jets

public theorem jets [Profiles] (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] :
    JetAPI K := by
  have h := lower K (prisms K)
  exact {
    taper := fun L => taper h L
    sweep := fun L => sweep h L
    flagOverlap := flagOverlap h
    realizesProfile_frob := fun hk hu _ hw hl _ _ _ hx => (realizesProfile_frob_iff h hk hu hw hl).mp hx
    feeds_frob := fun hk hu _ hw _ _ _ ha ht hl le _ _ _ hx hy =>
      feeds_frob h hk hu hw ha ht hl le hx hy
    covers := fun hk hu _ _ _ _ ht hc hl _ _ _ hx => covers h hk hu ht hc hl hx
  }

end OAI.NumberTheory.Beal.Jets
