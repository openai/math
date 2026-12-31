module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.BufferedCylinder.Calendar
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Guard.SealMasksAndLocalEstimates
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Transfer.LiftOfSolution


open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.AsymptoticField.Trajectory
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.Guard

open Analysis.AsymptoticField Transfer Set Slot
open BufferedCylinder.Day Keel Filter
open scoped FastCol Topology

variable [Scale] [p : Params]

/-- Stress coefficient smallness with room for shell comparisons. -/
class Gentle [Stress] : Prop where
  bound : ‖Slot.tau‖ ≤ micro 299

/-- Threshold to stay clear of launch during deep winding. -/
abbrev loomRad := scalePowerNorm (p.S 233)
/-- Inset workspace for the sharp comparisons. -/
abbrev postRad := scalePowerNorm (Ex.ap - 0.55 * Ex.side)

/-- Outside the keep-clear bore around the pole (after issue). -/
def Unoccluded (s : 𝓡) (x : AsymptoticVector3) : Prop :=
  s ≤ 1 ∨ ‖Nscl‖⁻¹ < ‖x - center s‖

/-- Avoidance of the deep launch region. -/
def Lit [BufferedCylinder.Day] (s : 𝓡) (x : AsymptoticVector3) : Prop :=
  s ≤ dStart ∨ park ≤ s ∨ loomRad < ‖x‖

section

variable [Capacity] [Nominal] [Stress] [Event]

/-- Field incident from a child's singular jet. -/
def singular (s : 𝓡) (x : AsymptoticVector3) : AsymptoticVector3 :=
  singField s (Event.J (psi s)) x

/-- Leading velocity, no startup cutoff. -/
def baseBody (s : 𝓡) : AsymptoticVector3 → AsymptoticVector3 :=
  (Event.body s).b

open Metric in
/-- Plate estimate used for comparisons. -/
class Light : Prop where
  jet : ∀ s ∈ life, ∀ x ∈ arena,
    JetBound (closedBall 0 (Real.exp (-1))) (plate s) x (scalePowerNorm 0.3)

section

variable [Keel] [BufferedCylinder.Day]

/-- The A18 reference and estimates used for trajectory control.
`source` includes stress combination and startup convention. The
`VGap` bounds are for differences of both values and first derivatives. -/
class Shell : Prop where
  formula {s x} : s ∈ life → x ∈ arena → Lit s x → Unoccluded s x →
    v s =ᶠ[𝓝 x] (plate s + source s + singular s)
  source_regular {s} : s ∈ life → Regular (source s)
  /-- Across launch and up to issue: plate is accurately read by regular port. -/
  lucid {s x} : s ∈ Icc 0 1 → ‖x‖ ≤ postRad → Lit s x →
    VGap v (source + regular) (micro 291) s x
  first {s x} : s ∈ Icc 0 dStart → ‖x‖ ≤ postRad →
    VGap v regular (micro 291) s x
  /-- After parking: inset comparison with principal layer flow. -/
  riding {s x} : s ∈ Icc park Slot.last → ‖x‖ ≤ postRad → Unoccluded s x →
    VGap v (baseBody + Event.ambient) (micro 291) s x
  /-- Cruder, remote comparison dropping source and pole entirely. -/
  bare {s x} : s ∈ life → x ∈ arena → (s ≤ dStart ∨ loomRad < ‖x‖) →
    VGap v plate (Real.exp (-8)) s x
  /-- Before issue: for use off film, where the body too will be small. -/
  vacuum {s x} : s ∈ Icc park 1 → x ∈ arena →
    VGap v (plate + baseBody) (micro 291) s x
  /-- After parking, full workspace: coarse comparison with leading body. -/
  tail {s x} : s ∈ Icc park Slot.last → x ∈ arena → Unoccluded s x →
    ‖v s x - baseBody s x‖ ≤ scalePowerNorm 0.8 ∧ VGap v baseBody (scalePowerNorm 1.8) s x ∧
      (s ≤ 1 → VGap v baseBody (scalePowerNorm 0.8) s x)

open TwoRegionControl

/-- Pocket patches must lie close to the shore graph at the relevant scale. -/
class Shoreline [Patch] : Prop where
  thin {x} : Patch.allowed x → ‖toSide x‖ ≤ wi 2 ∧
    ‖toSide x 2 - Nominal.shore.g (toSide x)‖ ≤ (e 193)⁻¹

end

/-! ### Higher port degree (Paper III) -/

def highRegular (s : 𝓡) := regField (payload s)

def highSingular (s : 𝓡) :=
  singFieldR s (outgoing (warp (psi s)))

/-- Shell field model with both ports read at higher degree. -/
def cargo : Wind :=
  inbound (source + highRegular) + source + highSingular

/-- Error of the higher-degree model on the same region as `Shell.formula`. -/
class Cargo [Keel] [BufferedCylinder.Day] : Prop where
  gap {s x} : s ∈ life → x ∈ arena → Lit s x → Unoccluded s x →
    VGap Keel.v cargo (micro 999) s x

end

/-! ### Additional comparison -/

/-- Remote comparison where the regular port still reads the plate. -/
class Horizon [Capacity] [Event] [Keel] : Prop where
  uncoupled {s x} : s ∈ Icc 0 1 → loomRad < ‖x‖ → ‖x‖ ≤ postRad →
    VGap Keel.v regular (Real.exp (-8)) s x

end HarmonicTransfer.Guard

end

end OAI.MathematicalPhysics.NavierStokes
