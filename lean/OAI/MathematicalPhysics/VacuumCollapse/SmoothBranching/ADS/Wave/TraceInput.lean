module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveTrace
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.KCanvas.WaveTraceCanvas
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Stamp
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyKmanWidth
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Block
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseTransferDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Spot.Spot

/-!
# Symbolic comparison and wall marking

Interface before diagonalization. Time increases towards the future
for these symbolic fields, so when rendering the raw counterparts
we must account for a reversal.

* Inputs: `TraceData`, `TraceInput`, `TraceMarker`.
* `TraceReads`: accuracy of the raw fill. This is needed before
  diagonalization for the comparison with the exterior.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave

set_option autoImplicit false

@[expose] public section
noncomputable section

open Ultra ZoomCalc KCanvas Ext Ext.G
open scoped Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

variable [Request] [Design] [Block]

class TraceData where
  /-- Compact comparison fill in body coordinates. -/
  fill : KV 4 → KMat 4 4
  /-- Body to laboratory (polar, radius preserving on a short tube). -/
  b : KV 4 → KV 4
  /-- Clock rate for wall marking. -/
  rate : K
  /-- Wall angular velocity around the third axis. -/
  spin : K

variable [TraceData]
open TraceData

local notation "B" => band (s 390)

namespace TraceData

def tube : Set (KV 4) := {p | p ∈ B ∧ |p 0| ≤ 2}

variable [Stamp]

/-- Gauge on a wall collar, aligning the two screw motions. -/
def guide (p : KV 4) : KV 4 :=
  let t := rate * p 0 / (1 + Stamp.d0)
  ktx t (KS3.rotate (KS3.exp ((t / 2) • Stamp.ω)) *ᵥ ksp (AxK.rot (spin * p 0) p))

end TraceData

class TraceInput [Stamp] : Prop where
  regular : RegularZ (s 390) fill B
  symm : ∀ p ∈ B, (fill p).IsSymm
  even : ∀ p ∈ B, AxK.EvenAt fill p

  close : ∀ p ∈ TraceData.tube, Price (0.44 * s 600) (fill p - emptyMetric p)
  center {t : K} : |t| ≤ 2 →
    Price ((s 800 : ℝ) - c 180 * (s 400 : ℝ)) (fill (ktx t 0) - keta 4)
  vacuum {p : KV 4} : AxK.srad p ≤ 0.24 → |p 0| ≤ 2 →
    IsUnit (phys fill p).det ∧ EE.Spot.ricci (phys fill) p + (3 : K) • phys fill p = 0

  b_regular : RegularZ (s 390) b TraceData.tube
  b_zero : b 0 = 0
  b_even : ∀ p ∈ TraceData.tube, b (AxK.parity p) = AxK.parity (b p)
  b_radius : ∀ p ∈ TraceData.tube, AxK.srad (b p) = AxK.srad p
  b_guide {p : KV 4} : p ∈ TraceData.tube → 1 ≤ AxK.srad p → b p = guide p
  b_close : ∀ p ∈ TraceData.tube, Price (0.44 * s 600) (b p - p)

  rate_high : High 0 (rate - 1)
  spin_high : High 0 spin

  compare : ∀ p ∈ TraceData.tube, Price ((s 800 : ℝ) - c 180 * (s 600 : ℝ))
    (pullback b (pullback toDisk Stamp.g) p - fill p)

class TraceMarker [Outer] : Prop where
  reads_rate : Reads rate Outer.rate
  reads_spin : Reads spin Outer.spin

class TraceReads [Trace] : Prop where
  models : ModelsOn fill (Canvas.rev Trace.fill) B
  tame : TameZ (Canvas.rev Trace.fill) B

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave
