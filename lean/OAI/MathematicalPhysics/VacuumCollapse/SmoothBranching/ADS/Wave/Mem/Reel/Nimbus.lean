module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.PrincipalStages

/-!
# Scaling the sky

Reflecting proof (ADS hcell). Criterion for identifying the principal sky
response with field differentiation.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Reel

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc

variable [Request] [Design] [Block] [Loom] [Hart.Selection] [Limit] [Hart.Theory]

class Nimbus : Prop where
  scale {p : Reel} {W} : p.Reach → p.Cloth W → ∀ {frm χ},
    let s := p.seat W frm χ
    ∀ i, s.Active i →
    s.Pool p.meter auxTop false (s.strike .sky) →
    s.Pool p.meter auxTop false (s.strike (.tap i 0)) →
    let sky := s.resolvent false (s.strike .sky)
    let tap := s.resolvent false (s.strike (.tap i 0))
    p.SkyMatch (p.light W) sky tap ∧
      ∃ δ : K, δ ≲ₖ[haze] p.k⁻¹ ∧
        ∀ i, s.Active i → (sky - δ • tap).nu i / p.reed.freq i ≲ₖ[haze] p.k⁻¹

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Reel
