module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE.CartanBridgeAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE.DivAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyGeoCartanAPI

/-!
# Raw Cartan fields on the cylinder

The unsplit residual is intrinsically an array of forms; pulling it into
coordinates gives exactly the unsplit residual there. Also, a split phase
uses the fixed tractor, and its residual determines (and can be recovered
from) the unsplit residual with no new derivatives. We use these facts to
relate geometry in charts with the split action model.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Adapter

set_option autoImplicit false

@[expose] public section
noncomputable section

open CEFE
open scoped ContDiff

/-- Unsplit residual in canonical frame components. -/
def rawError (g : ESU → Raw) (p : ESU) : Current → Res :=
  unsplit (g p) (Ed (fun x => (g x).I) p)
    (Ed₁ (fun x => (g x).A) p)
    (Ed₂ (fun x => (g x).r) p)

/-- Raw fields in coordinates. -/
def rawPull (z : V 4 → ESU) (g : ESU → Raw) (x : V 4) : Raw :=
  pullRawAt (ESU.frameJac z x) (g (z x))

/-- Split-action residual allowing also a source;
`phaseError f p 0` is `residual f p`. -/
def phaseError (f : ESU → Phase) (p : ESU) : Current → Res :=
  let z := toSplit f
  (z p).resDiv (splitDeriv z p)

/-- Transformation of residuals from divergence to raw. -/
def toRawError (c : Frm LorAlg) (r : Res) :=
  toUnsplit c (r.E, r.F, r.G, corrH c r)

open scoped FastInstances FastInstances.Normed

class RawAPI : Prop where
  unsplit_rawPull {z : V 4 → ESU} {g : ESU → Raw} {x : V 4}
      (hz : CdAt (flat 4) ESU 2 z x)
      (hg : CmAt ESU 1 g (z x)) (Y : Current) :
    unsplitAt (rawPull z g) x (pull₃ (ESU.frameJac z x) Y) =
      pullRes (ESU.frameJac z x) (rawError g (z x) Y)
  contDiffAt_rawPull {k} {z : V 4 → ESU} {g : ESU → Raw} {x : V 4}
      (hk : k ≤ ∞) (hz : CdAt (flat 4) ESU (k+1) z x)
      (hg : CmAt ESU k g (z x)) :
    ContDiffAt ℝ k (rawPull z g) x
  toRaw_cof (f : ESU → Phase) (p : ESU) : (toRaw f p).cof = (f p).solder
  cmAt_toRaw {k} {f : ESU → Phase} {p : ESU}
      (hk : k ≤ ∞) (hf : CmAt ESU (k+1) f p) :
    CmAt ESU k (toRaw f) p
  rawError_toRaw {f : ESU → Phase} {p : ESU}
      (hf : CmAt ESU 2 f p) (Y : Current) :
    rawError (toRaw f) p Y = toRawError (f p).c (phaseError f p Y)
  toRawError_eq_zero_iff (c : Frm LorAlg) (r : Res) :
    toRawError c r = 0 ↔ r = 0

export RawAPI (unsplit_rawPull contDiffAt_rawPull toRaw_cof cmAt_toRaw rawError_toRaw toRawError_eq_zero_iff)

theorem rawError_toRaw_eq_zero_iff [RawAPI] {f : ESU → Phase} {p : ESU}
    (hf : CmAt ESU 2 f p) :
    rawError (toRaw f) p 0 = 0 ↔ residual f p = 0 := by
  rw [rawError_toRaw hf, toRawError_eq_zero_iff]
  rfl

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Adapter
