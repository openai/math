module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.CR

/-!
# Estimating via compact edits

The `compare` principle is a residual estimate in the perturbative regime,
for candidate solutions obtained by a compact edit of a response.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc EE.Spot

class LightToolsTheory [KRespond] : Prop where
  update [Zoom] {w p : ℝ} {h a Λ : K}
      {S k : KFieldM} {H H' : KFieldV} :
    Light w h a Λ S H →
    0 < p →
    KSourceM w k → KX h p k →
    KSourceV w H' → KY1 h p (H' - H) →
    let g := kcr h a Λ S H + k
    ∃ S', Light w h a Λ S' H' ∧ KY h p (S' - S) ∧
      kSolves a Λ S' H' g ∧ Set.EqOn (kcr h a Λ S' H') g kBelt
  compare [Zoom] {w q : ℝ} {h a Λ : K}
      {S S' k : KFieldM} {H H' : KFieldV} :
    Light w h a Λ S H → Light w h a Λ S' H' →
    KSourceM w k → (∃ p > 0, KX h p k) →
    let g := kcr h a Λ S H + k
    KY h q (DeT.redDen Λ (vol g) g (KerrK.bl a) H' - S') →
    KX h q (kcr h a Λ S' H' - g)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell
