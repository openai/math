module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.SensingAperture.Basic
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.MaterialKernel.Definition
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.RotatingShear.Decode.Sample
public import OAI.Analysis.AsymptoticField.Step
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.NominalLaunch.Input

/-!
# Synthesis and illumination — interface

From a rough scene (bookings and velocity data), produce a smooth
observation motion with both focusing dwells and pilot signals.
The service promise is `Offers`.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.Harmonic.SolidHarmonic
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace StableCascade.SensingAperture

open Analysis.AsymptoticField HarmonicTransfer TwoRegionControl Set
open Real (exp)
open scoped FastCol Matrix Matrix.Norms.Elementwise

open Program
open scoped FastVJet

section
variable [Scale] [p : Params]

/-! ## Fine smoothing

Kernel for reading a smoothed **derivative**, using the whole time
interval, even up to the endpoints. The velocity variation will be
obtained this way from its given primitive. By using the same
kernel on varying signal spaces one can preserve or approximately
preserve relations among velocity variation and other signals.
-/

def stepDot' := dirDerivWithin univ (1 : 𝓡) stepDot
def slot (h : 𝓡) := h * (tPack - tApproach)
def inset (h t : 𝓡) := (1 - h) * t + h * tApproach

/-- Local coordinate inside smoothing kernel. -/
def phase (h t s : 𝓡) := (s - inset h t) / slot h

def weight (h t s : 𝓡) :=
  -(slot h)⁻¹ ^ 2 * stepDot' (phase h t s)

/-- Fine smoothing. Takes a primitive signal as input, outputs
smoothed rate. -/
def blur {E : Type} {E₀ : ℕ → Type} [Model E E₀]
    [NormedAddCommGroup E] [NormedSpace 𝓡 E]
    (h : 𝓡) (f : 𝓡 → E) (t : 𝓡) :=
  intervalIntegral tApproach tPack fun s => weight h t s • f s

/-! ## Inputs

On side offsets here we keep all velocity data, even exterior chamber
emissions. We only need primitive increments; agreement conditions
are Lipschitz-norm agreements for these primitives.
-/

lemma room_swBall [FarApart] : room ⊆ swBall := by
  intro x hx
  apply mem_ball_zero_iff.mpr
  exact lt_of_le_of_lt hx (Real.exp_lt_one_iff.mpr (by separate))

variable [Capacity]

/-- The reference booking scenario, with command, additional
breeze and chart (the CW sweep). -/
structure Script where
  base : Base
  wave : Wave degree
  ramps : Ramps
  breeze : Field
  chart : Field

/-- Adds actual velocity data (primitives for nominal velocity
and variation), timing and a comparison velocity on the measurement windows. -/
structure Scene extends Script where
  stops : Stops
  U : Field
  variation : Field
  /-- Time variation; derivative gives clock variation. -/
  r : 𝓡 → 𝓡
  /-- Smooth representative for exterior velocity on the windows. -/
  extra : Field

def Script.predicted (d : Script) : Field :=
  fun t x => if t < tTurn then stream d.wave t x
    else stream d.wave t x + d.breeze t x

def Scene.model (e : Scene) : Field := stream e.wave + e.extra

def Scene.clock (e : Scene) := dirDerivWithin univ (1 : 𝓡) e.r

structure Script.Sound (d : Script) : Prop where
  good : d.base.Good
  drives : Drives d.wave d.base
  norm_Q : ‖d.base.Q‖ = Q 1
  ramps : d.ramps.Good d.base.Q
  breeze : Breeze d.breeze
  join : ∀ x ∈ room, d.breeze tTurn x = 0
  sweep : Sweep d.wave d.base d.ramps d.breeze d.chart

variable [FarApart]

/-- In particular:

* `tracking`: nominal velocity tracks the script's prediction,
  through the whole experiment.
* `agrees`: it matches the smoother model on test windows to
  window-specific target accuracy.

Both comparisons are by Lipschitz norm of primitives. -/
structure Scene.Sound (e : Scene) : Prop extends e.toScript.Sound where
  pool : Pool e.U
  pool_variation : Pool e.variation
  tracking : Agrees times e.U e.toScript.predicted (V (-0.93))
  reg : Regular e.r
  norm : ∀ t ∈ times, ‖e.r t‖ ≤ old
  clock : ∀ t ∈ times, ‖e.clock t‖ ≤ old
  clock_lip : ∀ t ∈ times, ∀ u ∈ times,
    ‖e.clock u - e.clock t‖ ≤ Q 1 * ‖u - t‖
  extra_reg :
    RegularOn (Function.uncurry e.extra) (buffer e.stops true ×ˢ room)
  extra_jet : ∀ i, ∀ t ∈ buffer e.stops i, ∀ x ∈ room,
    JetBound ((win e.stops i).dirs ×ˢ room) (Function.uncurry e.extra) (t, x) old
  agrees : ∀ i,
    Agrees (buffer e.stops i) e.U e.model (exp (-1.005 * gain i))

/-! ## Motion, scan and packet agreements -/

open MaterialKernel RotatingShear RotatingShear.Decode

abbrev Linked (e : Scene) := Ticket e.chart e.U e.variation e.clock

/-- A motion with associated fields and pilot data, and blur width `h`. -/
structure Lamp where
  motion : Motion
  fields : Fields
  pilot : Pilot
  rotation : 𝓡 → AsymptoticMatrix3
  h : 𝓡

def Lamp.jitter (g : Lamp) (x : AsymptoticVector3) (t : 𝓡) : AsymptoticVector3 :=
  (Decode.width a)⁻¹ •
    ((g.rotation t)ᵀ *ᵥ (g.motion.F t (Decode.width a • x) - center)) - x

open scoped Topology

/-- Specifications for a motion at smoothing tolerance `ε`, including:

* mirroring bookings
* illumination and scan hypotheses
* pilot and scaled jitter control
* fields linked to the scene: model on windows and variation blurred
  at the given width. -/
structure Works (e : Scene) (l : Lease) (ε : ℝ) (g : Lamp) : Prop where
  controls : Controls a g.motion
  mirror : ∃ ψ, Mirrors ε g.motion l ψ
  dwell : Illuminates a g.motion
  window : ∀ i, WindowHyp a g.motion (win e.stops i) e.r
  kinematics : ∀ i, Kinematics a g.motion (win e.stops i) g.fields
  pilot : PilotOK a g.motion (win e.stops) e.r g.pilot
  rotation : ∀ i, Band (win e.stops i) g.rotation 1
  orthogonal : ∀ t, g.rotation t * (g.rotation t)ᵀ = 1
  jitter : ∀ i, ∀ x, ‖x‖ ≤ 1 → x 1 = 0 →
    Band (win e.stops i) (g.jitter x) (exp (-a.ω))
  h_pos : 0 < g.h
  h_bound : ‖g.h‖ ≤ min ε (V (-100))
  offsets : ∀ t ∈ times, ∀ x ∈ a.domain, out (g.motion.F t x) ∈ inner
  model : ∀ i, ∀ t ∈ (win e.stops i).span, ∀ᶠ s in 𝓝 t, ∀ x ∈ inner,
    g.fields.H s (loc x) = axes *ᵥ e.model s x
  variation : ∀ t ∈ times, ∀ x ∈ inner,
    g.fields.U t (loc x) = axes *ᵥ blur g.h (fun s => e.variation s x) t

/-! ## Output law (on specially chosen dwell and pilot inputs) -/

def swiftDirections : Set 𝓡 := {v | ‖v‖ ≤ exp (-2 * a.ω)}

/-- Bounds for the wave on a time buffer, useful for preparing the scene. -/
structure Swift (s : Stops) (u : Wave degree) : Prop where
  reg : RegularOn u (buffer s true)
  jet : ∀ t ∈ buffer s true, JetBound swiftDirections u t (e 170)

/-- Promises for any sound scene using these dwell and pilot inputs.
One booking, with motions mirroring it to arbitrarily high precision
(in first-order increments, up to quadratic remainder). -/
structure Offers (d : TwoRegionControl.Dwell) (g : 𝓡 → 𝓡) : Prop where
  swift : ∀ {base : Base} {u},
    base.Good → base.pilot = g → Drives u base → ∀ s, Swift s u
  light : ∀ (e : Scene),
    e.Sound → e.base.dwell = d → e.base.pilot = g →
    ∃ l, Linked e l ∧ ∀ ε, 0 < ε → ∃ r, Works e l ε r

end

/-- Service promise instantiated at the selected dwell and pilot. -/
class Service [Scale] [Params] [FarApart] [Capacity]
    [NominalLaunch.Dwell] [NominalLaunch.Pilot] : Prop where
  offers : Offers NominalLaunch.Dwell.dwell NominalLaunch.Pilot.pilot

end StableCascade.SensingAperture

end

end OAI.MathematicalPhysics.NavierStokes
