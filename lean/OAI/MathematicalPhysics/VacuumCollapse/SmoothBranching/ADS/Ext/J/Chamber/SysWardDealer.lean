module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.SysLoadLoader

/-!
# Access to hard rescue in the junction high solve

Compare ADS `jbelt`, `dstations`. The high solve raises through-accuracy after
the first recovery. During this process it can need interventions from
Program slots of the WKB studio (the `Wind` data).

Here we specify just the intervention opportunity (`Dealer`), including
width, support and spectral controls for really using the resulting edit in
the presence of the loaded WKB equation. We allow the opportunity to be
localized also in angle. One can use it when solving the junction without
having to know the origin of these hard-slot voices; see also `LoaderTheory`
for other relevant operations. Settlement later in the construction.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Chamber

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc D

variable [Request] [Design] [Forecast] [Zoom]

/-- Usable angular aperture, with averaging cutoff in it. -/
structure Flap (s : Stage) (σ : K) (χ : K → K) : Prop where
  wide : UniformZ (s.bandN / 2) χ
  price : Price (-(s.bandN / 2)) χ
  periodic (x t) : T.Glide.Turn t → χ (x + t) = χ x
  support (x) : χ x ≠ 0 → Tassel s σ x
  nonneg (x) : 0 ≤ χ x
  avg : (∫ᶻ t, χ (2 * K.pi * t) ∂unitZ) = 1

variable (C : Chamber) (s : Stage) {b : Book} (v : Speed b) (A : C.Allow)

/-- Qualification of an edit to supply residual density `d`.

`h` is the metric edit provided by rescue itself. We measure the response
if *also* making another metric edit `g`, comparing two live winds. -/
structure Remit (k : ℕ) (r : ℝ) (d : MF) (q : ℝ) (h : MF) (f : C.full.Program) : Prop where
  metric : C.Boxed s v r k h
  plays : C.Plays s A f
  send : C.Sends s v k r s.lastBand f
  tail (X) : C.ann.level X < -2 * s.front → ∀ i, f i X = 0
  price : Price (q - s.fy (c 194)) h
  fee : Price (q - s.fy (c 194) - 24 * C.p) f
  pays {w w' g} : C.Live s A w → C.Live s A w' →
    w'.g 0 = w.g 0 + (g + h) → w'.f 0 = w.f 0 + f →
    Price (q - s.fy (c 194)) g →
    Price (q + s.fy (c 176)) ((w'.take 0).F1 - (w.take 0).F1 -
      Raw.L C.full.Λ (C.full.venue 0) g - d)

/-- An aperture offering hard rescue. Takes compatible densities marshalled
from a trellis there, on axially nonzero inks. -/
def Dealer : Prop :=
  ∃ σ χ, Flap s σ χ ∧
  ∀ {k r}, s.Tier k r s.lastBand →
    ∀ {z}, v.Trellis s k r z →
      (∀ m i u, z m i u ≠ 0 → (b.charge m.word).2 ≠ 0 ∧ Tassel s σ (u 3)) →
      let d := C.marshalD s (v.sumAll s k z)
      ∀ {q}, 40.1 * C.p ≤ q → Price q d →
        Price (q + s.fy (c 190)) (Raw.div (C.full.venue 0) d) →
        ∃ h f, C.Remit s v A k r d q h f

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Chamber
