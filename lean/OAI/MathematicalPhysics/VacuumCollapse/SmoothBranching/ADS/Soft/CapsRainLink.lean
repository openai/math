module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.CapsRainEar
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.APILow

/-!
# Angular response tested in weak form

Identification with the low null kernel. This fixes the sign, scale,
and mirror convention. Compare ADS Xray and Ysoft.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft

set_option autoImplicit false

@[expose] public section
noncomputable section

open RM Ultra Years Action WGeo Null

variable [Request] [Design] [Scene] [Pace] [Kit] [Stage] [Yard]
variable [Mosaic] [TieSym] [RawKit]

class RainLink [Rain] : Prop where
  drip [Span] [GoodSpan] {γ : Hy (ℝ → Dens)} {t : Hy Wave} :
    Drip γ → Full t →
    Ev (cbra t (rainfall γ) = -m • markIntegral γ (lowKern (sumPair t 0)))
  day [Span] [GoodSpan] {j : Hy ℕ} {ρ : Hy Dens} {t : Hy Wave} :
    RainDay j ρ → Full t →
    Ev (cbra t (rain j ρ) = -m • markIntegral (pulse j ρ) (lowKern (sumPair t 0)))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft
