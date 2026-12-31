module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.LayerCharging.EstimatesAndLaws
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Moment
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FreeFlightSignal.Deck
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ScoreStatement
import OAI.Analysis.AsymptoticField.Tropical.NormRules

/-!
# Playing the charging solver with reserves

The quiet solver's interface (Paper II A6; built in `Tuner`).
Choose loading for the film solver, depending on grating data
and a stress parameter. Keep the ordinary program out front, control
the exterior moment signal by choosing population on reserve stripes.
`LayerCharging.PedalLaw` describes this loading; `FreeFlightSignal.QuietLaw` the signal.

There is also a plain background load independent of the grating;
it gives a slow solution, not itself the intended cascade flow.
We give a disc between the two loads on which even an enormous
amplification still allows many of the charging estimates.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer
namespace LayerCharging

open Analysis.AsymptoticField
open scoped FastPack

variable [Scale] [Params] [FarApart]

/-- Admitted stress budget. -/
abbrev presetCost : ℝ := scalePowerNorm (-1000000)

class Pedal where
  profiles : Skt → 𝓡 → Chorus
  /-- Plain background load. -/
  bass : Load

export Pedal (bass)

variable [Pedal]

/-- The solver input. -/
def preset (gr : Skt) (stress : 𝓡) : Load := (stress, Pedal.profiles gr stress)

/-- Film solver composed with this input. -/
def run [Engine] (gr : Skt) (stress : 𝓡) : Log :=
  perform (preset gr stress)

variable [Protocol]

/-- One load is close to another, in the sense of amplifying between
them on an analytic disc. With the red flag on, the disc allows larger
reserves. Tunes the fixed point in comparison with a slow background.
Also gives the disc of `Connected`. -/
def Amp (red : Bool) (gain : ℝ) (l l' : Load) : Prop :=
  ∃ p : 𝓡 → Load, Disc p ∧ (∀ z, ‖z‖ < 1 → Valid false red (p z)) ∧
    p 0 = l ∧ p (ns (-gain)) = l'

/-- Changed little from plain background (in amplitude) by Schwarz.
The disc here authorizes the larger reserve inputs. -/
structure Connected (l : Load) : Prop where
  valid : Valid false false l
  amp : Amp true 4000 bass l

section

variable [Capacity] [Score] [MovingLoop] [Choir]

/-- Load admissible for wide trials; also positive (floor test)
and stable in relative size near narrow grating data. -/
class PedalLaw : Prop where
  bass_valid : Valid true false bass
  preset_connected {gr σ} :
    Attested .wide gr → ‖σ‖ ≤ presetCost → Connected (preset gr σ)
  preset_disc {gr : 𝓡 → Skt} {σ : 𝓡 → 𝓡} : Disc gr → Disc σ →
    (∀ z, ‖z‖ < 1 → Attested .wide (gr z)) → (∀ z, ‖z‖ < 1 → ‖σ z‖ ≤ presetCost) →
    Disc (fun z => preset (gr z) (σ z))
  preset_front (gr σ) : SameFront (preset gr σ).2 (ordinary gr)
  preset_actual {gr σ} :
    Attested .wide gr → TouchesNarrow gr → ‖σ‖ ≤ presetCost → Actual (preset gr σ)
  preset_relative : ∃ δ < 1, ∀ {gr σ gr₀ σ₀},
    Attested .wide gr → TouchesNarrow gr → ‖σ‖ ≤ presetCost →
    Attested .wide gr₀ → TouchesNarrow gr₀ → ‖σ₀‖ ≤ presetCost →
    ∀ b s, ClosePop δ ((preset gr σ).2 b s) ((preset gr₀ σ₀).2 b s)

export PedalLaw (bass_valid preset_connected preset_disc preset_front
  preset_actual preset_relative)

end

/-!
## Coarse comparison to plain background

At huge amplification, the ordinary grating itself could be significant.
But many quantities remain moderately bounded. By Schwarz, at actual
amplification they must then be nearly insensitive to the grating.
-/

theorem Connected.slowBridge {l} (h : Connected l)
    (h0 : Valid true false bass) : SlowBridge l := by
  obtain ⟨p, hp, hv, e, w⟩ := h.amp
  exact ⟨p, _, hp, by trop, w, e.symm ▸ h0, hv⟩

variable {l l' : Load}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝓡 E] [IsUltrametricDist E]
  [CompleteSpace E]

theorem Connected.sub_bass (h : Connected l)
    {f : Load → E} (rig : RigOn f {v | Valid false true v})
    {M : ℝ} (bd : ∀ v, Valid false true v → ‖f v‖ ≤ M) :
    ‖f l - f bass‖ ≤ scalePowerNorm (-4000) * M := by
  obtain ⟨p, hp, hv, e, w⟩ := h.amp
  have H := (rig hp hv).norm_sub_zero_le (fun z hz => bd _ (hv z hz))
    (z := ns (-4000)) (by trop [])
  rwa [w, e, norm_cpowN] at H

theorem Connected.diff (h : Connected l) (h' : Connected l')
    {f : Load → E} (rig : RigOn f {v | Valid false true v})
    {M : ℝ} (bd : ∀ v, Valid false true v → ‖f v‖ ≤ M) :
    ‖f l - f l'‖ ≤ scalePowerNorm (-4000) * M :=
  um_trans' (h.sub_bass rig bd) (h'.sub_bass rig bd)

variable [MovingLoop] [MovingLoop.Wind] [Choir] [Meter] [Riff] [Play]
variable [Engine] [BankJump] [EngineLaw] [EngineSpec]

theorem Connected.phase_sub_bass (h : Connected l) (b s) :
    ‖((perform l).reel b s).note.phase -
      ((perform bass).reel b s).note.phase‖ ≤ scalePowerNorm (-3997) := by
  refine (h.sub_bass (f := fun l => ((perform l).reel b s).note.phase)
    (fun _ hp hm => ((perform_disc hp hm).reel b s).note.phase)
    (fun _ hv => ((perform_lit hv).work b s).price.phase_le)).trans ?_
  trop []

theorem Connected.phase_sub (h : Connected l) (h' : Connected l') (b s) :
    ‖((perform l).reel b s).note.phase -
      ((perform l').reel b s).note.phase‖ ≤ scalePowerNorm (-3997) :=
  um_trans' (h.phase_sub_bass b s) (h'.phase_sub_bass b s)

end LayerCharging

/-!
## Observing a quiet film

Once the reference curve is calm we have the following formulas for
position, velocity, moment derivative signal on any quiet film (Paper II
A6.7). Here this means a solution **or trial** between the quiet start
and the quiet slot cut; it does not require successful quieting of the
signal, nor any of the actual Eulerian interpretation.

We use the formulas after angle sampling here for ease of comparing
with physical observables, though the estimates use lifted formulas.
-/

namespace FreeFlightSignal
open Analysis.AsymptoticField LayerCharging
open scoped FastPack

variable [Scale] [Params] [FarApart]

/-- Observe at one virtual point of a film. -/
structure Site where
  block : Block
  strip : Strip
  reel : Reel
  x : PlainPt

variable [MovingLoop] [MovingLoop.Wind] [Choir] [Protocol]

namespace Site

variable (a : Site)

abbrev p := a.x.1.1

/-- Sample with all carriers turned on. -/
def read (f : Echo) : 𝓡 :=
  cre (Packet.eval a.x 0 ((dial a.block a.strip).sample a.reel.note.phase f))

def pos : 𝓡 × 𝓡 :=
  MovingLoop.chartY (a.p, a.read a.reel.y)

/-- Graph tangent relative to reference arclength. -/
def vector : 𝓡 × 𝓡 :=
  MovingLoop.lHat (aim a.p (a.read a.reel.y) (a.read a.reel.z))

/-- Tangent relative to loop label. -/
def tangent : 𝓡 × 𝓡 := MovingLoop.g a.p • a.vector

/-- Physical velocity (calm reference). -/
def vel : 𝓡 × 𝓡 :=
  a.read a.reel.v • a.vector + a.read a.reel.g • MovingLoop.vert (a.p, a.read a.reel.y)

/-- Volume density. -/
def mass : 𝓡 := MovingLoop.g a.p * a.read a.reel.note.D

def threadSq : 𝓡 := cre (thread a.block a.strip a.x)

def content (σ : 𝓡) (k : ℕ) : 𝓡 := a.mass * bulk k a.pos a.vel (σ * a.threadSq)

def rind (k : ℕ) : 𝓡 := edge k a.pos a.vel a.tangent

end Site

variable (d : LayerCharging.Log)

def site (p : 𝓡 × 𝓡) (b : Block) (s : Strip) (y q : 𝓡) : Site :=
  ⟨b, s, d.reel b s, ((p, y), q)⟩

def first (p : 𝓡 × 𝓡) : Site :=
  site d p .inner .lf 0 Strip.lf.start

def last (p : 𝓡 × 𝓡) : Site :=
  site d p .outer .rf 0 Strip.rf.stop

/-- Total in cross section: volume term plus outer minus inner surface. -/
def sectionTest (σ : 𝓡) (k : ℕ) (p : 𝓡 × 𝓡) : 𝓡 :=
  deck (fun b s y q => (site d p b s y q).content σ k) +
    (last d p).rind k - (first d p).rind k

/-- Signal (derivative) for degree-`k+1` moment, in slot time. -/
def signal (σ : 𝓡) (k : ℕ) (t : 𝓡) : 𝓡 :=
  intervalIntegral 0 1 fun ξ => sectionTest d σ k (t, ξ)

/-!
## Quieting theorem for the exterior moment signal

Paper II A6.8. Through an overlap from the quiet side we obtain
a slow rate for the signal, as needed in A17.
This does not require assuming positivity of the loaded
profiles; it holds uniformly for broad trials of the full solver.
-/

open Set

variable [Capacity] [Engine] [Pedal]

/-- Natural size budget for signal. -/
abbrev signalCost : ℝ := scalePowerNorm (-0.985)

/-- Signal becomes slow in an overlap at the cut. -/
class QuietLaw : Prop where
  jet_signal {gr σ} : Attested .wide gr → ‖σ‖ ≤ presetCost →
    ∀ k ∈ Icc 1 degree, ∀ t ∈ Icc (13 / 20) (1 - 2 / 3 * Slot.t0),
      JetBound {v | ‖v‖ ≤ Real.exp (-0.1)} (signal (run gr σ) σ k) t signalCost

export QuietLaw (jet_signal)

end FreeFlightSignal
end HarmonicTransfer

end

end OAI.MathematicalPhysics.NavierStokes
