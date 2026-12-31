module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Optic.Core
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.APIParaBasic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManRound

/-!
# Leading wave: source conditions

Quantitative version of the incoming amplitude conditions
(ADS). We take the spatially banded force
after half-wave injection, divided by the small scalar `m`.
It is a continuous path, supported in the early time interval
(not periodized yet).

To measure that it launches on the optical Lagrangian with bounded
action per angle, we test it with three families of spatial wave
observables. Precisely these tests, following the Hamiltonian flow,
will propagate. The angle estimate charges the area of a set
through the support of the angular *test function*, avoiding the
need for pointwise amplitudes on the front.

An additional observable `Y` for measuring energy along the front
is not required in the source conditions.

This file gives data definitions; a companion contract specifies the
observables microlocally.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front

set_option autoImplicit false

@[expose] public section

noncomputable section

open Micro RM Ultra Years MeasureTheory

/-! ## Observable data -/

/-- Quantization of a real symbol. Use as a spatial observable at
a fixed time, on the ambient sign-indexed tensor space. The argument
is the symbol on the positive sign, in right frame frequency. -/
class Cups [Request] [Design] [Scene] where
  reader [UIdx] : (S3 → V 3 → ℝ) → SOp WaveIx WaveIx

namespace Cups

variable [Request] [Design] [Scene] [WGeo.Yard] [Cups] [UIdx]

/-- Angular observable (also use with `f = 1`). -/
def J (hot : Bool) (f : Bool → V 3 → ℝ) (t : ℝ) : SOp WaveIx WaveIx :=
  reader (Optic.J hot f t)

/-- Energy observable (used at high frequency). -/
def Y (hot : Bool) (f : Bool → V 3 → ℝ) (t : ℝ) : SOp WaveIx WaveIx :=
  reader (Optic.Y hot f t)

/-- Distance observable. -/
def Z (hot a : Bool) (i : Fin 4) (t : ℝ) : SOp WaveIx WaveIx :=
  reader (Optic.Z hot a i t)

end Cups

/-! ## Auxiliary definitions -/

namespace Lamp

/-- Spacetime L² size on the line (for well-behaved paths). -/
def timeSize (u : ℝ → SField WaveIx) : ℝ :=
  Real.sqrt (∫ t, wnorm 1 (u t) ^ 2)

/-- Angular support charge, adding up both launch poles. -/
def area (f : Bool → V 3 → ℝ) : ℝ :=
  ∑ a, (roundArea 3).real (Function.support (f a))

variable [Request] [Design]

/-- Frequency of angular tests (allowance for derivatives in the exponent of `N`). -/
def angleRate : ℝ := 1 / (c 6.93 : ℝ)

/-- Finer frequency for energy tests at high frequencies. -/
def binRate : ℝ := 1 / (c 3.9 : ℝ)

/-- Error allowance on source action. -/
def launchError [Moment] (hot : Bool) : ℝ :=
  N ^ (-(if hot then 0.4 else zed / 1000))

/-- Internal part of source conditions. -/
structure Source [Moment] (hot : Bool) (φ : ℝ → SField WaveIx) : Prop where
  cont (i) : Continuous (fun t => φ t i)
  supp : Function.support φ ⊆ Set.Icc (N ^ (-Optic.tau)) 0.08
  band (t i) (hi : φ t i ≠ 0) : slam i.1 ∈ Set.Icc (Optic.weLow hot) (Optic.weHigh hot)
  tt (t) : sprojectTT (φ t) = φ t
  mirror (t) : sreflectWave .wall (φ t) = φ t
  real (t i) : sbarOp (φ t) (i.1, Swap.rev i.2) = φ t i

/-! ## Time interval

The observables will propagate through this interval of evolution,
beyond the source interval. -/

variable [Moment] [Tempo]

/-- Time to start tapering away. -/
def noon : ℝ := chi * Real.log N / sigma

/-- Interval of evolution. -/
def hours : Set ℝ := Set.Icc 0 (2 * noon)

/-- Early wave will include this taper. -/
def taper (t : ℝ) : ℝ := 1 - Ramp.step (t / noon - 1)

end Lamp

/-! ## Source conditions -/

open Lamp

/-- Energy and microlocal bounds on incoming force. -/
structure Fuel [Request] [Design] [Scene] [WGeo.Yard] [Cups] (hot : Bool)
    (φ : Hy (ℝ → SField WaveIx)) : Prop where
  good : Ev (Source hot φ)
  size : timeSize φ ≲[.subpow 0 m⁻¹] 1
  caught : Ev (timeSize (fun t => Cups.J hot 1 t (φ t) - φ t) ≤ launchError hot)
  z (a i) :
    Ev (timeSize (fun t => Cups.Z hot a i t (φ t)) ≤ N ^ (10 ^ 12 * Optic.tau))
  angle (f : Hy (Bool → V 3 → ℝ)) (hf : Optic.Spice angleRate f)
      (hb : Ev (∀ a x, |f a x| ≤ 1)) :
    Ev (timeSize (fun t => Cups.J hot f t (φ t)) ≤
      N ^ (10 ^ 12 * Optic.tau) * Real.sqrt (area f) + launchError hot)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front
