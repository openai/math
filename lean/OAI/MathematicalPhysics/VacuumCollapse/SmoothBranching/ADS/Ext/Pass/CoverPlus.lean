module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pass.PassCover

/-!
# A lower cost for splitting

Same result as the split part of `CoverTheory.coverage`, with a lower
fee to allow two-level splitting.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pass

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Cover

class CoverPlusTheory : Prop where
  split [Zoom] {I : Type} [Fintype I] {P : Problem I}
      {b a : I → Z → K} {m : Z → K} :
    P.Healthy → P.Transit b a m →
    ∀ {S : Z → Rotate.RM} {r r' p : ℝ},
    1e10 * P.b ≤ r → r < r' → P.Fit S r p P.demand →
    ∃ T : I → Z → Rotate.RM, (∀ i, P.Fit (T i) r' (p - 1e8 * r) (P.thru i)) ∧
      ∑ i, T i = S ∧
      ∀ i z, z ∉ P.waste → ∀ q : ℝ, Price q (div P.nom S z) →
        Price (q - 1e8 * r) (div P.nom (T i) z)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pass
