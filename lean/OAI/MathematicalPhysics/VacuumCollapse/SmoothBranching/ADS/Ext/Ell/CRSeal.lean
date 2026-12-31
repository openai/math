module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.CRRaw
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.CR
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseTransferDefs

/-!
# Compact response: real seals

The same compact solver also operates on raw real data; compatibility of `kcr`
with `cr`. Important e.g. when actual vacuum is needed on part of a station.

The predicate `Fine` on a real scale `h` stipulates once and for all that h is
small enough for the compact solver machinery.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell

set_option autoImplicit false

@[expose] public section

open scoped Extensions.Matrix
open ZoomCalc Ultra AxK
open scoped Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise Topology
sb_fix_matrix

class Threshold where
  Fine : ℝ → Prop

export Threshold (Fine)

/-- The Hessian cost associated with proximity to the equatorial cluster
is affordable on a patch of radius slightly higher than p. -/
def Patch [Zoom] (h : K) (p : ℝ) (x : KV 4) : Prop :=
  Low (4*p) h ∨ Low p (srad x - 3) ∨ Low p (x 3)

section

variable [Zoom]

/-- Hypotheses on a raw instance of `cr`, indexed by the ultrafilter.
The first argument is the scale in the zoom field; others are raw. -/
structure OnBench (h : K) (hr a Λ : Hy ℝ) (S : Hy FieldM) (H : Hy FieldV)
    [Threshold] : Prop where
  reads : Reads h hr
  pos : 0 < h
  safe : Ev (Safe hr a Λ S H)
  fine : Ev (Fine hr)

end

class SealTheory [Respond] [KRespond] [Threshold] : Prop where
  eventually_fine : ∀ᶠ h in 𝓝[>] 0, Fine h
  rawOK {h} : Fine h → RawOK h
  /-- Recover `kcr` from raw data, even when `Light` is not applicable. -/
  models [Zoom] {h a Λ : K} {S : KFieldM} {H : KFieldV}
      {hr ar Λr : Hy ℝ} {Sr : Hy FieldM} {Hr : Hy FieldV} :
    OnBench h hr ar Λr Sr Hr →
    Reads a ar → Reads Λ Λr →
    ModelsOn S Sr Set.univ → TameZ Sr (Set.univ : Set (KV 4)) →
    ModelsOn H Hr Set.univ → TameZ Hr (Set.univ : Set (KV 4)) →
    ModelsOn (kcr h a Λ S H) (cr hr ar Λr Sr Hr) kBelt
  /-- Infer high derivatives, e.g. after restart from raw constraints. -/
  rate [Zoom] {h : K} {hr a Λ : Hy ℝ} {S : Hy FieldM} {H : Hy FieldV} :
    OnBench h hr a Λ S H →
    ∀ {x : KV 4} {p : ℝ}, x ∈ kBelt → 0 ≤ p → Patch h p x →
    RateZ S (disc p x) (-2*p) p → RateZ H (disc p x) (-p) p →
    RateZ (cr hr a Λ S H) (disc p x) 0 p

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell
