module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.APIParaFuel
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.APIPathBasic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIKit

/-!
# Leading wave: estimates

Properties of the two waves `Lamp.output`, `Lamp.raw` to be obtained for
admissible phase and fuel. Compare ADS.

* `Flame`: approximation, path bounds and localization of the final wave.
* `Flicker`: additional transport estimates for the underlying wave,
  which can be sampled by wave packets to derive dispersion and density
  estimates (compare ADS).

Recall that we normalize by dividing out `m`, including from the source.
Everything here pertains to the full duration branch. In use, both waves
are zero whenever the source is zero; in particular, on shorter branches.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front

set_option autoImplicit false

@[expose] public section

noncomputable section

section
namespace Lamp

open Micro RM Ultra Years Action MeasureTheory

variable [Request] [Design]

/-! ## Error allowance -/

/-- Envelope for the residual in the dual path norm and for energy errors. -/
def error [Moment] (hot : Bool) : ℝ :=
  N ^ (-(if hot then 0.2 else zed / 100000))

/-! ## Final wave -/

section

variable [Moment]

/-- Global spatial frequency range. -/
def band (hot : Bool) : Set ℝ :=
  if hot then
    Set.Icc (m⁻¹ * N ^ (-0.2 : ℝ)) (m⁻¹ * N ^ (0.3 * b))
  else
    Set.Icc (N ^ (zed / 200)) (m⁻¹ * N ^ (-0.09 : ℝ))

/-- Sharper ceiling (up to negligible tails). -/
def ceiling [Tempo] [Horizon] (t : ℝ) : ℝ :=
  P t * N ^ (-0.78 * b)

/-- Restrict to the high tail. -/
def tail [Tempo] [Horizon] (t : ℝ) (x : SField WaveIx) : SField WaveIx :=
  fun i => if ceiling t < slam i.1 then x i else 0

/-- Symmetry and spectral properties. -/
structure Condition (hot : Bool) (x : Wave) : Prop where
  tt : IsTT x
  mirror : reflectWave .wall x = x
  real : cbar x = x
  cone : InCone 0.02 x
  spectrum (i) (hi : x i ≠ 0) : slam i.1.2 ∈ band hot

/-- Build wave from a line path, using the central period. -/
def loop (x : ℝ → SField WaveIx) : Wave :=
  byTime (fun t => x (foldTime t))

/-- A taper error term, before periodization. -/
structure TaperTerm [Tempo] (hot : Bool) (u : ℝ → SField WaveIx) : Prop where
  cont (i) : Continuous (fun t => u t i)
  supp : Function.support u ⊆ Set.Icc noon (2 * noon)
  spectrum (t i) (hi : u t i ≠ 0) : slam i.1 ∈ band hot

end

variable [Scene] [Pace]

section

variable [Lamp] [Press] [Kit]

/-- Small error in the dual path norm. -/
def SmallDual (hot : Bool) (x : Hy Wave) : Prop :=
  Ev (Fits 1 x ∧ Xdual opPath x ≤ error hot)

/-- Properties of the final wave (given phase budget `q`). -/
structure Flame [Span] (hot : Bool) (v : Hy Veil)
    (φ : Hy (ℝ → SField WaveIx)) (q : Hy ℝ) : Prop where
  condition : Ev (Condition hot (output hot v φ))
  energy (t : Hy ℝ) :
    wnorm 1 (atTime (output hot v φ) t) ≲[.subpow 0 m⁻¹] 1
  path :
    X opPath (output hot v φ) ≲[.subpow 0 m⁻¹] if hot then q ^ 4 else 1
  early (t : Hy ℝ) (ht : Ev (foldTime t ∉ Set.Icc (-0.1) (2.1 * noon))) :
    wnorm 1 (atTime (output hot v φ) t) ≺[.poly 0 m⁻¹] 1
  high (t : Hy ℝ) :
    wnorm 1 (tail t (atTime (output hot v φ) t)) ≺[.poly 0 m⁻¹] 1
  residual :
    ∃ w : Hy (ℝ → SField WaveIx),
      Ev (TaperTerm hot w) ∧
      timeSize w ≲[.subpow 0 m⁻¹] 1 ∧
      SmallDual hot (opPi (output hot v φ) + v.op (output hot v φ) - loop φ - loop w)
  drive :
    ∃ g : Hy Wave,
      Ev (Fits 1 g) ∧
      wnorm 1 g ≲[.subpow 0 m⁻¹] 1 ∧
      SmallDual hot (opPath (output hot v φ) + v.op (output hot v φ) - g)

end

/-! ## Transported energy bins -/

variable [Lamp] [WGeo.Yard] [Cups]

section

variable [UIdx]

/-- Test the hard source with an angular bin and frequency weight. -/
def weighed (f : Bool → V 3 → ℝ) (φ : ℝ → SField WaveIx) : ℝ → SField WaveIx :=
  fun t => Cups.Y true f t (φ t)

/--
Energy propagated per bin, up to an approximate frequency ratio.
For convenience in controlling its derivative we take the *exact*
raw response to the weighted source (only this source, with angular
cutoff). This makes the energy exactly constant after the source stops.
-/
def ember (v : Veil) (φ : ℝ → SField WaveIx) (f : Bool → V 3 → ℝ) (t : ℝ) : ℝ :=
  wnorm 1 (raw true v (weighed f φ) t) ^ 2

/-- Bin energy estimates and identification. -/
structure EmberLaw (v : Veil) (φ : ℝ → SField WaveIx)
    (f : Bool → V 3 → ℝ) : Prop where
  smooth : ContDiff ℝ 1 (ember v φ f)
  start : ember v φ f 0 = 0
  plateau (t) (ht : φ t = 0) : deriv (ember v φ f) t = 0
  bound (t) : ember v φ f t ≤ timeSize (weighed f φ) ^ 2
  derivative :
    Real.sqrt (∫ t, deriv (ember v φ f) t ^ 2) ≤ timeSize (weighed f φ) ^ 2
  approx (t) (ht : t ∈ hours) :
    |ember v φ f t - wnorm 1 (Cups.Y true f t (raw true v φ t)) ^ 2| ≤ error true

end

/-! ## Underlying wave -/

/-- Properties of the raw response. -/
structure Flicker (hot : Bool) (v : Hy Veil) (φ : Hy (ℝ → SField WaveIx)) : Prop where
  starts : Ev (∀ t, t ≤ N ^ (-Optic.tau) → raw hot v φ t = 0)
  finite : Ev (∀ t (i : S3.Freq × WaveIx), m⁻¹ ^ 2 < slam i.1 → raw hot v φ t i = 0)
  energy (t : Hy ℝ) : wnorm 1 (raw hot v φ t) ≲[.subpow 0 m⁻¹] 1
  close : Ev (∀ t, wnorm 1 (atTime (output hot v φ) t -
    taper (foldTime t) • raw hot v φ (foldTime t)) ≤ error hot)
  caught : Ev (∀ t ∈ hours,
    wnorm 1 (Cups.J hot 1 t (raw hot v φ t) - raw hot v φ t) ≤ error hot)
  z (a i) :
    Ev (∀ t ∈ hours,
      wnorm 1 (Cups.Z hot a i t (raw hot v φ t)) ≤
        N ^ (if hot then 0.18 else 10 ^ 13 * Optic.tau))
  angle (f : Hy (Bool → V 3 → ℝ)) (hf : Optic.Spice angleRate f)
      (hb : Ev (∀ a x, |f a x| ≤ 1)) :
    Ev (∀ t ∈ hours, wnorm 1 (Cups.J hot f t (raw hot v φ t)) ≤
      N ^ (10 ^ 13 * Optic.tau) * Real.sqrt (area f) + error hot)
  ember (h : hot = true) (f : Hy (Bool → V 3 → ℝ)) (hf : Optic.Spice binRate f) :
    Ev (EmberLaw v φ f)

end Lamp
end

open Micro RM Ultra Years Action

variable [Request] [Design] [Scene] [Pace] [WGeo.Yard] [Press] [Cups]

/-- Inputs to the leading-wave estimates. -/
structure Lamp.Fire [Span] (hot : Bool) (v : Hy Veil)
    (φ : Hy (ℝ → SField WaveIx)) (q : Hy ℝ) : Prop where
  full : Ev (tT = fullT)
  fuel : Fuel hot φ
  range : Ev (1 ≤ q ∧ q ≤ N ^ (10000 * Years.eta))
  basic : Veil.Basic v
  scalar : Veil.Scalar v
  placed : Veil.Placed v
  light : Veil.LightOn v (WGeo.Ray.flow WGeo.Yard.dome) q
  mirror : Ev (reflectWave .wall ⊚ v.op = v.op ⊚ reflectWave .wall)

/-- Estimates for both leading waves. -/
class FlameAPI [Lamp] [Kit] : Prop where
  flame [Span] {hot : Bool} {v : Hy Veil} {φ : Hy (ℝ → SField WaveIx)} {q : Hy ℝ}
    (h : Lamp.Fire hot v φ q) : Lamp.Flame hot v φ q
  flicker [Span] {hot : Bool} {v : Hy Veil} {φ : Hy (ℝ → SField WaveIx)} {q : Hy ℝ}
    (h : Lamp.Fire hot v φ q) : Lamp.Flicker hot v φ

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front
