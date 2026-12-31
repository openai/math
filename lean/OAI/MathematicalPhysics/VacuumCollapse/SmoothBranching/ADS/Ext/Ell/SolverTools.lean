module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.CRSeal

/-!
# Internal interfaces for the compact solver

* `ForgeTheory`: elliptic upgrade for high derivatives at a zoom scale.
* `FeedEdit`: helper from the proof of the compact edit property; if a
  new source after compact editing is well supported, it still has all
  the symmetries, and lifts.
* `Nozzle`, `Fed`: mechanism for choosing the smallness threshold at
  just one place despite different demands.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open scoped Extensions.Matrix

open ZoomCalc Ultra
open scoped Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise Topology
sb_fix_matrix

/-- Conditions on a metric produced by the real solver. -/
structure Furnace (ε h a Λ : ℝ) (S : FieldM) (H : FieldV) (g : FieldM) : Prop
    extends RawSol a Λ S H g where
  sourceS : SourceM S
  sourceH : SourceV H
  pos : 0 < h
  spin : |a| ≤ 1/2
  cosmo : |Λ| ≤ 1
  close : ∃ α f, X α h ε (g - f) ∧ Set.EqOn f (Kerr.bl 0) belt

class ForgeTheory : Prop where
  rule : ∃ ε : ℝ, 0 < ε ∧ ∀ [Zoom] {hK : K} {h a Λ : Hy ℝ}
      {S : Hy FieldM} {H : Hy FieldV} {g : Hy FieldM},
    Ev (Furnace ε h a Λ S H g) → Reads hK h → 0 < hK →
    ∀ {x} {p}, x ∈ kBelt → 0 ≤ p → Patch hK p x →
    RateZ S (disc p x) (-2*p) p → RateZ H (disc p x) (-p) p → RateZ g (disc p x) 0 p

class FeedEdit [KRespond] : Prop where
  certify [Zoom] {w p : ℝ} {h a Λ : K}
      {S k : KFieldM} {H H' : KFieldV} :
    Light w h a Λ S H →
    0 < p →
    KSourceM w k → KX h p k →
    KSourceV w H' → KY1 h p (H' - H) →
    let g := kcr h a Λ S H + k
    ∀ S', Function.support S' ⊆ kSourceAnn → kSolves a Λ S' H' g →
      Lifts S' ∧ KSymM S'

class Nozzle [Respond] where
  warm : ℝ → Prop
  enough : ∀ᶠ h in 𝓝[>] 0, warm h

class Fed [Respond] [Nozzle] [Threshold] : Prop where
  enough : ∀ᶠ h in 𝓝[>] 0, Fine h
  pass : ∀ h, Fine h → RawOK h ∧ Nozzle.warm h

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell
