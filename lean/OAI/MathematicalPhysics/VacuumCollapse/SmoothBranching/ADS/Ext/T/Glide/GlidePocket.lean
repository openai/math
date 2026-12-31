module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Regular

/-!
# Further properties of pocket charts

This file provides pocket unit conversion, deck shift, translation
and reversal in pocket coordinates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc
open scoped Matrix

section

variable [Zoom]

/-- Reversal matrix in pocket coordinates (also in glide coordinates). -/
def reversal : KMat 4 4 := Matrix.diagonal ![-1, -1, 1, -1]

namespace Ann

/-- Conversion factors from pocket units to chart. -/
def pocketDiag (b : Ann K) : KV 4 :=
  ![b.pocketUnit * b.red, b.pocketUnit / 3, b.a⁻¹, b.a⁻¹]

end Ann

end

/-- Further pocket identities. -/
class PocketTheory : Prop where
  jac_pocket [Zoom] (b : Ann K) (q) :
    jac b.pocket q = Matrix.diagonal b.pocketDiag
  jac_pocketChart [Zoom] {b : Ann K} {w} (h : b.Regular w) {q} : q ∈ b.pocketBand →
    jac b.pocketChart q = jac b.chart (b.pocket q) * Matrix.diagonal b.pocketDiag
  pocket_pull [Zoom] {b : Ann K} {w} (h : b.Regular w) {q} : q ∈ b.pocketBand →
    b.gPocket q = (b.pocketUnit ^ 2)⁻¹ • pull b.gCart b.pocketChart q
  pocket_slide [Zoom] {b : Ann K} {w} (h : b.Regular w) {q} : q ∈ b.pocketBand →
    ∀ t z, b.gPocket (slide t z q) = b.gPocket q
  pocket_deck [Zoom] {b : Ann K} {w} (h : b.Regular w) {q} : q ∈ b.pocketBand →
    ∀ {v}, Turn v → b.gPocket (q + Pi.single 3 (b.a * v)) = b.gPocket q
  pocket_flip_metric [Zoom] {b : Ann K} {w} (h : b.Regular w) {q} : q ∈ b.pocketBand →
    b.gPocket (flip q) = reversal * b.gPocket q * reversal

namespace Ann

export PocketTheory (jac_pocket)

namespace Regular

export PocketTheory (jac_pocketChart pocket_pull pocket_slide pocket_deck pocket_flip_metric)

end Regular
end Ann

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide
