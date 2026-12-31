module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Spark
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.EAlg.Reduced.Cross
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Generic.Waves

/-!
# A pair of regular probe signals

Interface for Cd4, Cf: local WKB form of the realizing waves in an
observation window.

* We use both TT test polarizations for each signal (`Carrier`).
* `PairSignal` adds the interaction amplitudes, at sum and difference
  frequencies. Only the difference frequency has leading requirements.
* A "slow" argument σ varies the background along the mode, also varying
  the signals. Phases are **standard** in σ. We use the rescaled family at
  σ=s/K^r in amplitudes and expressions, to keep tag sizes controlled.
* The leading behavior (`Flash`) is through joint first derivative in
  (s,x) at the event; in particular we differentiate the conformal
  polarization transmission. Higher jets there and amplitudes in the
  rest of the window only require bounds.
* The resulting metric cube (`synthetic`) is used through first derivative
  in s, so no actual slow deformation or higher-derivative compatibility is
  posited.

Take mode zero for an ordinary probe pair.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Generic

open Filter SmoothBranching.Ultra Branching.EAlg SmoothBranching.EAlg EAlg.Reduced
open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

abbrev Sample := ℝ × V 4
local notation "Met" => V 4 → Mat 4 4
local notation "A" => Hy (Sample → Ten ℂ)

/-- Background in wave variables at a sample point; before rescaling. -/
def background (g m : Met) (y : Sample) : Ten ℝ :=
  encode (g y.2 + y.1 • m y.2)

/-- Limit of `resize r`. -/
def freeze (r : ℕ) (y : Sample) : Sample :=
  if r = 0 then y else (0, y.2)

def realWave (r : ℕ) (φ : Sample → ℝ) (a : A) : Hy (Sample → Ten ℝ) :=
  fun y k => (oscillate K (φ ∘ resize r) (fun z => a z k) y).re

structure Carrier where
  phase : Sample → ℝ
  amp : Fin 2 → A
  /-- Untagged limit columns (use at zero slow argument only if r>0). -/
  L : Sample → Mat 10 2
  /-- Tag in the normalized TT basis. -/
  B : M2

structure PairSignal where
  plus : Fin 2 → Fin 2 → A
  minus : Fin 2 → Fin 2 → A

/-- Jet bounds on a standard neighborhood. -/
def ActiveAmp (a : A) (x : V 4) : Prop :=
  ∃ W ∈ 𝓝 ((0 : ℝ), x), ∀ y : Hy Sample, Ev (y ∈ W) → AllJetAt .base 1 a y

def MutedAmp (a : A) (x : V 4) : Prop :=
  ∃ W ∈ 𝓝 ((0 : ℝ), x), Ev (∀ y ∈ W, a y = 0)

def FirstZero {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : V 4) (f : Sample → F) : Prop :=
  f (0,e) = 0 ∧ fderiv ℝ f (0,e) = 0

namespace Carrier

variable (c : Carrier)

structure Active (x : V 4) : Prop where
  phase : ∀ᶠ y in 𝓝 ((0 : ℝ), x), ContDiffAt ℝ ∞ c.phase y
  amp (i) : ActiveAmp (c.amp i) x

def Muted (x : V 4) : Prop :=
  ∀ i, MutedAmp (c.amp i) x

variable (r : ℕ)

def signal (i : Fin 2) : Hy (Sample → Ten ℝ) := realWave r c.phase (c.amp i)

def k (y : Sample) : V 4 :=
  grad (fun x => c.phase (y.1,x)) y.2

def lead (i : Fin 2) (y : Sample) : Ten ℂ :=
  let R := c.L (freeze r y)
  fun k => (R k i : ℂ) + y.1 * Complex.I^r * ((R * c.B) k i : ℂ)

/-- Leading behavior in a screen normalized using the body metric.
For the action formula, use where the metric is sliced and `Active`. -/
structure Flash (g m : Met) (e : V 4) (fr : Fin 2 → V 4) : Prop where
  cd : ContDiffAt ℝ 1 c.L (0,e)
  normalize : face (encode (g e)) fr * c.L (0,e) = 1
  null : FirstZero e fun y =>
    let z := freeze r y
    quadChar (body (background g m z)) (c.k z)
  lorenz : FirstZero e fun y =>
    let z := freeze r y
    sC (background g m z) (c.k z) * c.L z
  gram : FirstZero e fun y =>
    let z := freeze r y
    stf ℝ ((c.L z)ᵀ * tt (background g m z) * c.L z)
  lead (i) : jnorm 1 (c.amp i - c.lead r i) (0,e) ≺ 1

end Carrier

namespace PairSignal

variable (p : PairSignal)

def Active (x : V 4) : Prop :=
  ∀ i j, ActiveAmp (p.plus i j) x ∧ ActiveAmp (p.minus i j) x

def Muted (x : V 4) : Prop :=
  ∀ i j, MutedAmp (p.plus i j) x ∧ MutedAmp (p.minus i j) x

variable (r : ℕ) (c d : Carrier)

def signal (i j : Fin 2) : Hy (Sample → Ten ℝ) :=
  (2 : ℝ)⁻¹ •
    (realWave r (c.phase - d.phase) (p.minus i j) +
     realWave r (c.phase + d.phase) (p.plus i j))

variable (g m : Met)

/-- Synthetic pair, at probe coordinates a,b and slow argument s. -/
def model (i j : Fin 2) : Hy (ℝ → ℝ → Sample → Mat 4 4) :=
  fun a b y => decode (
    background g m (resize r y) +
      a • c.signal r i y + b • d.signal r j y + (a*b) • p.signal r c d i j y)

def synthetic (i j : Fin 2) : HC (Sample → Mat 4 4) :=
  p.model r c d g m i j (if 0 ∈ bits then step else 0) (if 1 ∈ bits then step else 0)

def lead (i j : Fin 2) (y : Sample) : Ten ℂ :=
  let z := freeze r y
  crossC (background g m z) (c.k z) (-d.k z) (c.lead r i y) (star (d.lead r j y))

def Flash (e : V 4) : Prop :=
  ∀ i j, jnorm 1 (p.minus i j - lead r c d g m i j) (0,e) ≺ 1

end PairSignal

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Generic.Waves
