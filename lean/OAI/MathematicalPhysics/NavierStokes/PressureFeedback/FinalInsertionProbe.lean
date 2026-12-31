module

public import OAI.Analysis.AsymptoticField.Point
public import OAI.Analysis.AsymptoticField.AnalyticDisc.RestrictedRegularity
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.FinalInsertion.Room
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Asymptotic.Spectrum
import OAI.Analysis.AsymptoticField.AnalyticDisc.DiscBasic

/-!
# Launches through slot probe

At launch, there are only three probe harmonics to consider.
Here we measure the through-plot price of the two nonconstant
ones via shifts.

The actuator we accept is any tiny amendment of the final launch
voice with pure first harmonic.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.FinalInsertion

open Analysis.AsymptoticField Set NonlinearStack
open Real (exp)
open scoped FastCol

open Asymptotic.Prism
open Filter Topology

variable [Scale]

/-- Three probe harmonics: 0, ±1. -/
def BasicModes := Spectrum (Finset.Iic 1)

lemma _root_.OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Asymptotic.Monochrome.basic {f}
    (h : Asymptotic.Monochrome 1 f) : BasicModes f :=
  ((Spectrum.single 1).mpr h).mono (by decide)

namespace BasicModes

lemma const (a : 𝓡) : BasicModes (fun _ => a) :=
  (Spectrum.const a).mono (by decide)

lemma add {f g} (hf : BasicModes f) (hg : BasicModes g) :
    BasicModes (fun x => f x + g x) :=
  Spectrum.add hf hg

lemma smul (c : 𝓡) {f} (hf : BasicModes f) :
    BasicModes (fun x => c * f x) :=
  Spectrum.cmul c hf

/-- Derivative in an analytic family preserves the three-mode test.
Just differentiate the finite interpolation formula. -/
lemma variation {f : 𝓡 → 𝓡 → 𝓡} {A : ℝ}
    (d : ∀ x, BDisc (fun z => f z x) A)
    (h : ∀ z, ‖z‖ < 1 → BasicModes (f z)) :
    BasicModes (fun x => deriv (fun z => f z x) 0) := by
  have diff x := ((d x).differentiableAt (x := 0) (by simp)).hasDerivAt
  refine spectrum_iff.mpr fun x => (diff x).unique ?_
  refine (HasDerivAt.fun_sum (fun _ _ => (diff _).const_smul _)).congr_of_eventuallyEq ?_
  filter_upwards [Metric.ball_mem_nhds (0 : 𝓡) one_pos] with z hz
  exact spectrum_iff.mp (h z (mem_ball_zero_iff.mp hz)) x

variable {f : 𝓡 → 𝓡}

lemma high_int (h : BasicModes f) (m : ℤ) (hi : 1 < m.natAbs) :
    pcf 1 (fun x => (f x : 𝓒)) m = 0 :=
  h.off m (by simpa using hi)

lemma high (h : BasicModes f) {m} (hi : m ∈ cInt) (hm : 1 < |m|) :
    pcf 1 (fun x => (f x : 𝓒)) m = 0 := by
  by_cases low : ∃ i : ℤ, m = i
  · obtain ⟨i, rfl⟩ := low
    apply h.high_int
    exact_mod_cast (show (1 : 𝓡) < i.natAbs by simpa using hm)
  · exact h.1.tail hi low

lemma nonzero (h : BasicModes f) {c : 𝓡} {M : ℝ} (b : ∀ x, ‖f x - c‖ ≤ M)
    {m} (hi : m ∈ cInt) (hm : m ≠ 0) :
    ‖pcf 1 (fun x => (f x : 𝓒)) m‖ ≤ M := by
  have n := NearlyInternalOn.const (S := Set.uIcc (0 : 𝓡) 1) (c : 𝓒)
  have k := norm_pcf_le one_ne_zero (h.1.niOn.sub n)
    (fun x _ => show ‖(f x : 𝓒) - (c : 𝓒)‖ ≤ M by rw [← map_sub, norm_algebraMap']; exact b x) m
  rwa [pcf_sub h.1.niOn n, pcf_const one_ne_zero _ hi, ite_eq_right hm, sub_zero] at k

end BasicModes

abbrev XA := AsymptoticVector3 × Ang

def vary (f : XA → 𝓡) (y : XA) (ξ : 𝓡) :=
  f (y.1, y.2 + Pi.single 18 ξ)

def Probe (D : Set XA) (f : XA → 𝓡) (M : ℝ) : Prop :=
  ∀ y ∈ D, BasicModes (vary f y) ∧ ∀ ξ, ‖vary f y ξ - f y‖ ≤ M

variable [p : Params] [Room] [Stage] [Gates]

/-- Actuator price at the slot (*before* wavelength factor).
The wavelength does not depend on the actuator. -/
structure Pulse (m : XA → 𝓡) : Prop where
  voice : (flag false).Voice 16 m
  mono : ∀ y ∈ (flag false).S, Asymptotic.Monochrome 1 (vary m y)
  tiny : ∀ y ∈ (flag false).S, ‖m y‖ ≤ exp (p.B 850 - p.B 900 / 2)

theorem Pulse.mode {m} (h : FinalInsertion.Pulse m) (y) (hy : y ∈ (flag false).S) :
    BasicModes (vary m y) :=
  (h.mono y hy).basic

/-- The represented pulse, physically in launch units. -/
def spark (m : XA → 𝓡) : XA → 𝓡 :=
  (flag false).S.indicator fun y => Master.ell 16 * m y

end PressureFeedback.FinalInsertion

end

end OAI.MathematicalPhysics.NavierStokes
