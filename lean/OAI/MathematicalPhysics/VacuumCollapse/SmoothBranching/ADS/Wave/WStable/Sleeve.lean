module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.Socket
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Lab.WBaseDetuneFreeArc
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WavePackKCoreBridge
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.Chart

/-!
# Sleeving a frozen pump

For a normalized wave, scale the amplitude while scaling **all**
the detuning parameters quadratically. See `Lab.FreeArc`.
Here is a bridge between such data at an abstract block and real
periodic approximations usable for optics in time windows — hence
the choice to work directly in the lab coordinates.

In this file: data and the basic sleeving principle. The phase on
the lab torus is frozen; the obtained disk metric can be used both
at that frozen phase and on short windows during which the phase
moves with the detuning. One can lift at the same time the Jacobi
fields and the real pump, when one has it.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Ultra ZoomCalc Lab
open scoped Matrix.Norms.Elementwise

variable [Request] [Design] [Block] [Loom]

/-- Pump data (including the continuation in amplitude). -/
structure Fabric where
  α : K
  σ : Speed
  x : Phase → Pack.WallOsc
  g : K → LabTen

namespace Fabric

def metric (f : Fabric) : LabTen := f.g f.α

variable [OptNorm]

def speed (f : Fabric) : Speed := Lab.dial f.σ f.α

/-- The wave at the phase of the metric at past time t (phase at zero
taken to be zero). -/
def wave (f : Fabric) (t : K) : Pack.WallOsc := f.x ((-t) • f.speed.ν)

structure Good (f : Fabric) : Prop where
  glow : Reads f.α glow
  even (θ) : Pack.winvert (f.x θ) = f.x θ
  free : ∃ p ≤ (c 130 : ℝ), Lab.FreeArc p f.σ f.x f.g

variable [SecMetric]

structure View (f : Fabric) (θ : Phase) (p : Hy Prism) : Prop where
  ready : Ev p.Ready
  d0 : Reads f.σ.d0 p.d0
  omega : Reads f.σ.Ω p.ω
  wave : Pack.RapLift (f.x θ) p.wave

/-- Reading the metric at the given phase on the disk. -/
def Shows (f : Fabric) (θ : Phase) (p : Hy Prism) : Prop :=
  ∀ z ∈ shell 0 1, ∃ r : KMat 4 4,
    Price (1.4 * (s 600 : ℝ)) (r - f.metric θ z) ∧
    ∀ y : Hy (V 4), Reads z y → Ev (0 ≤ defZ y) → Reads r (p.image y)

end Fabric

class SleeveTheory [OptNorm] [SecMetric] : Prop where
  cover {f : Fabric} (hf : f.Good) (θ : Phase) :
    ∃ p : Hy Prism, f.View θ p ∧ f.Shows θ p

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable
