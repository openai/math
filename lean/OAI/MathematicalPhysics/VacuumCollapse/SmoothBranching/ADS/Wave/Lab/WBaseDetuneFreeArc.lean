module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Lab.WBaseDetuneFields
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.Base
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveWBaseNormal
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveWBaseTTKMode

/-!
# Amplitude variation

In the reflecting construction (ADS), we also let the wave amplitude
vary, holding fixed

* normalized wall momentum (given by positive-frequency data),
* unscaled speed.

Here are hypotheses on such a family of **regular** detuned fields,
for use in extracting the leading coefficients and the obstruction
at cubic order. The family is analytic at width `p` over K.
The lab metric on the family is `g a`, with detuning parameter
`dial σ a` proportional to `a^2`.

The linearized wall drive vanishes; we include this fact as a hypothesis.
The quadratic drive also vanishes (by parity). At second order,
the tilted background contributes; `second` has this contribution
subtracted.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Lab

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc

variable [Request] [Design] [Block] [Loom]

def first (g : K → LabTen) : LabTen :=
  fun θ x => Cal.coeffM 1 (fun a => g a θ x) 0

variable [OptNorm]

def dial (σ : Speed) (a : K) : Speed :=
  (a^2 * (2 * K.real qOpt) / K.pi) • σ

def second (σ : Speed) (g : K → LabTen) : LabTen :=
  fun θ x => Cal.coeffM 2 (fun a => g a θ x - bgT (dial σ a) θ x) 0

def driveCoef (n : ℕ) (σ : Speed) (g : K → LabTen) : WallTen :=
  fun θ x => Cal.coeffM n (fun a => drive (dial σ a) (g a) θ x) 0

structure FreeArc (p : ℝ) (σ : Speed) (x : Phase → Pack.WallOsc)
    (g : K → LabTen) : Prop where
  pos : 0 < p
  speed_price : Price (-p) σ
  wave_price : Price (-p) x
  wave_pos (θ) : Pack.Pos (x θ)
  wave_band (θ) : Pack.Band p (x θ)
  per : Phase.Per x
  wave_lifts : Lifts (Function.uncurry x)
  wave_hol (θ z) : Hol (fun φ => x φ z) (disc p θ)

  fit (a) (ha : High p a) : FitG (dial σ a) 0 (g a)
  radial (a) (ha : High p a) : Lab.radial (g a) (1 - mon p)
  res (a) (ha : High p a) (θ y) (hy : y ∈ shell 0 1) :
    Lab.res (dial σ a).ν (g a) θ y = 0
  mom (a) (ha : High p a) :
    Lab.mom (dial σ a) (g a) = fun θ => a • Grav.kWallReal (x θ)

  price (a) (ha : High p a) (θ y) (hy : y ∈ shell 0 1) : Price (-p) (g a θ y)
  regular (a) (ha : High p a) :
    RegularZ p (Function.uncurry (g a)) (Set.univ ×ˢ shell 0 1)
  hol (θ y) (hy : y ∈ shell 0 1) : Hol (fun a => g a θ y) (disc p 0)
  flip (a) (ha : High p a) (θ t y) (hy : ktx t y ∈ shell 0 1) :
    g (-a) θ (ktx (t + K.pi) y) = g a θ (ktx t y)
  zero (θ y) (hy : y ∈ shell 0 1) : g 0 θ y = kBg y
  drive_one : driveCoef 1 σ g = 0

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Lab
