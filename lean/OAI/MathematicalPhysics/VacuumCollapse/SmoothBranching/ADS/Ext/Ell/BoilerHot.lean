module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Box

/-!
# Held-scale response

A convenient consequence of the compact elliptic response theory for use
*both* before restart and after (cf. ADS `rell`, and its use at each station
in `rattach`). Fix Hölder exponent 1/100. With the safety caps at raw
scale and an advisory width that sees the source regularity and the
singular core, record response, lifts and estimates in K. This adds
a little to the seal (`Ell.SealTheory`); in particular it gives a way
to estimate the gauge error at this scale, losing exponent times width.
This *doesn't* require the stronger regime of `Ell.LightTheory`; raw
scale may even be fixed here.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open Ultra ZoomCalc

open EE.Spot
open scoped Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

section
variable [Zoom]

structure Hot [Threshold] (w : ℝ) (h a Λ : K) (S : KFieldM) (H : KFieldV)
    (hr ar Λr : Hy ℝ) (Sr : Hy FieldM) (Hr : Hy FieldV) : Prop
    extends OnBench h hr ar Λr Sr Hr where
  width : Low w h
  spin : Reads a ar
  cosmo : Reads Λ Λr
  sourceS : KSourceM w S
  sourceH : KSourceV w H
  matchS : MatchesM S Sr
  matchH : MatchesV H Hr

/-- Additional guarantees about recovered responses. -/
structure Steam (w : ℝ) (a Λ : K) (S : KFieldM) (H : KFieldV)
    (g : KFieldM) (gr : Hy FieldM) : Prop
    extends KSol w a Λ S H g where
  bound : ∀ x ∈ kBelt, Price 0 (g x)
  dm_bound : ∀ x ∈ kBelt, Price 0 (dm g x)
  det_neg : ∀ x ∈ kBelt, (g x).det < 0
  det_low : ∀ x ∈ kBelt, Low 0 (g x).det
  models : ModelsOn g gr kBelt
  rate : RateZ gr kBelt 0 w
  div {B} {Br : Hy FieldM} : MatchesM B Br → MatchesV (divDen g B) (divDen gr Br)
  force : KSourceV w (divDen g S)

end

class HotTheory [Threshold] [KRespond] [Respond] : Prop where
  steam [Zoom] {w h a Λ S H} {hr ar Λr : Hy ℝ}
      {Sr : Hy FieldM} {Hr : Hy FieldV} :
    Hot w h a Λ S H hr ar Λr Sr Hr →
    Steam w a Λ S H (kcr h a Λ S H) (cr hr ar Λr Sr Hr)
  light [Zoom] {w h a Λ S H} {hr ar Λr : Hy ℝ}
      {Sr : Hy FieldM} {Hr : Hy FieldV} :
    Hot w h a Λ S H hr ar Λr Sr Hr →
    High 0 h → Light w h a Λ S H
  gauge [Zoom] {w h a Λ S H} {hr ar Λr : Hy ℝ}
      {Sr : Hy FieldM} {Hr : Hy FieldV} :
    Hot w h a Λ S H hr ar Λr Sr Hr →
    let g := kcr h a Λ S H
    ∀ {p : ℝ}, KY h p (divDen g S) →
    KX h (p - 0.01*w) (DeT.w g (KerrK.bl a) - H)

namespace Hot
export HotTheory (steam light gauge)
end Hot

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell
