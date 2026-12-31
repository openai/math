module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.APIParaFuel
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsCapSysDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsSymbolCalc
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsGalaxyYears

/-!
# Leading wave: observables

For the transport argument of our version of ADS: we transport spatial pseudodifferential tests
along the Hamiltonian characteristics. At any given frequency we
will have a wide annular chart of each operator, of controlled size
in the single-scale calculus and giving *exactly* that operator on
a smaller annulus. This is useful not only for the transport
analysis but also for reading off the tests in terms of either the
launched force or a packet analysis near a caustic.

This file specifies the properties both of the transported symbols
(`LensAPI`) and of their quantized operators (`CupsAPI`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped Extensions.Matrix

open Micro Ultra RM Years Lamp
open scoped ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

namespace Cups

abbrev Mark := S3 → V 3 → ℝ

/-- Sign-diagonal symbol at a given frequency scale. -/
def zoom (a : Mark) (p : ℝ) (x : S3) (ξ : V 3) : Matrix WaveIx WaveIx ℂ :=
  Matrix.diagonal fun i => a x (p • i.1.val • ξ)

/-- Symbol cut by a radial filter at this scale. -/
def focus (χ : ℝ → ℝ) (a : Mark) (p : ℝ) (x : S3) (ξ : V 3) :
    Matrix WaveIx WaveIx ℂ :=
  χ (rad ξ) • zoom a p x ξ

variable [Request] [Design]

/-! ## Cost schedule

`thick` means we add a frequency factor. The cost includes fixed
losses due to high derivatives. -/

def cost [Moment] (thick : Bool) (r p : ℝ) : ℝ :=
  N ^ (10 ^ 9 * r) * (if thick then p else 1)

/-- Frequency band carried by the transported symbol. `margin > 0`. -/
def track [Moment] [Tempo] (hot : Bool) (margin t : ℝ) : Set ℝ :=
  Set.Icc (Optic.weLow hot * Optic.rho / margin)
    (margin * Optic.weHigh hot * Real.exp (-sigma * t))

/-! ## Symbol criteria

Ask for the annular-calculus bounds, with two base derivatives
(in a Taylor sense). We include time derivatives as well as spatial
ones, so that the operator itself can be differentiated.
-/

section

variable [Scene] [Pace] [WGeo.Yard] [UIdx]

def flowHam (t p : ℝ) (x : S3) (ξ : V 3) : Matrix WaveIx WaveIx ℂ :=
  Matrix.diagonal fun i => WGeo.Ray.Ham WGeo.Yard.dome i.1 t (x, p • ξ)

/-- Frequency, continuity and transport conditions up to the end of the taper.
`da` is intended as a time derivative. -/
structure RayLaw (hot : Bool) (a da : ℝ → Mark) : Prop where
  support (t : ℝ) (ht : t ∈ hours) (x ξ) (h : a t x ξ ≠ 0 ∨ da t x ξ ≠ 0) :
    rad ξ ∈ track hot 1000 t
  cont (t : ℝ) (ht : t ∈ hours) : Continuous (Function.uncurry (a t))
  cont' (t : ℝ) (ht : t ∈ hours) : Continuous (Function.uncurry (da t))
  transport (t : ℝ) (ht : t ∈ hours) (x : S3) (ξ : V 3) (hne : ξ ≠ 0) (p : ℝ) (hp : 1 ≤ p) :
    spatialPoisson (flowHam t p) (zoom (a t) p) x ξ = (-p) • zoom (da t) p x ξ

end

section

variable [Scene] [Pace]

/-- Bounds at scale `p` and with a fixed filter `χ`. The last condition
reflects the tighter size near returning foci for the order-one observable.
-/
structure Focused (thick : Bool) (r : ℝ) (a da : Hy (ℝ → Mark))
    (p : Hy ℝ) (χ : ℝ → ℝ) : Prop where
  profile (t : Hy ℝ) (ht : Ev (t ∈ hours)) :
    Profile .space .base (cost thick r p) 1 16384 2 (focus χ (a t) p)
  profile' (t : Hy ℝ) (ht : Ev (t ∈ hours)) :
    Profile .space .base (cost thick r p) 1 16384 1 (focus χ (da t) p)
  time (t s : Hy ℝ) (ht : Ev (t ∈ hours)) (hs : Ev (s ∈ hours)) (x : Hy S3) :
    Fleet .base (cost thick r p * (s - t) ^ 2) 16384
      (focus χ (a s) p x - focus χ (a t) p x - (s - t) • focus χ (da t) p x)
  time' (t s : Hy ℝ) (ht : Ev (t ∈ hours)) (hs : Ev (s ∈ hours)) (x : Hy S3) :
    Fleet .base (cost thick r p * |s - t|) 16384 (focus χ (da s) p x - focus χ (da t) p x)
  near (h : thick = true) (t : Hy ℝ) (ht : Ev (t ∈ hours)) (x : Hy S3) :
    Fleet .base (cost thick r p * (Optic.A + |Real.sin t| + ‖imQ x.val‖)) 16384
      (focus χ (a t) p x)

/-- Criteria for an increasing-time family of observables. -/
def Lens [WGeo.Yard] (hot thick : Bool) (r : ℝ) (a : Hy (ℝ → Mark)) : Prop :=
  ∃ da : Hy (ℝ → Mark), Ev (RayLaw hot a da) ∧
    ∀ (p : Hy ℝ), Ev (1 ≤ p) →
      ∀ (χ : ℝ → ℝ), ContDiff ℝ ∞ χ →
        (∃ C : ℝ, 0 < C ∧ Function.support χ ⊆ Set.Icc (1 / C) C) →
        Focused thick r a da p χ

end

end Cups

/-- Properties of principal symbols. -/
class LensAPI [Request] [Design] [Scene] [Pace] [WGeo.Yard] : Prop where
  j (hot : Bool) (f : Hy (Bool → V 3 → ℝ)) (hf : Optic.Spice angleRate f) :
    Cups.Lens hot false angleRate (Optic.J hot f)
  y (f : Hy (Bool → V 3 → ℝ)) (hf : Optic.Spice binRate f) :
    Cups.Lens true false binRate (Optic.Y true f)
  z (hot a : Bool) (i : Fin 4) :
    Cups.Lens hot true Optic.tau (Optic.Z hot a i)

namespace Cups

/-! ## Operators and their anchors -/

/-- Wide annular filter. -/
def plate (r : ℝ) : ℝ :=
  Ramp.step (r * 2 ^ 201 - 1) * Ramp.step (2 - r / 2 ^ 200)

/-- At frequency `p ≥ 1`, use this anchor operator. -/
def anchor (Y : SOp WaveIx WaveIx) (p : ℝ) : SOp WaveIx WaveIx :=
  Y ⊚ (MatOp.diag fun i => plate (slam i.1 / p))

/-- Tag by distance to the poles plus the patch radius
(using max to keep the tag locally constant). -/
def tag (R : ℝ) (x : S3) : ℝ := max R ‖imQ x.val‖

def weight (R : ℝ) (x : S3) : ℝ := R / tag R x

variable [Request] [Design]

/-- Exact properties at each time. In particular this implies that
the anchor agrees exactly in each row or column with `slam` within
a factor of `2 ^ 100` of `p`. -/
structure Rim [Moment] [Tempo] (hot : Bool) (X : ℝ → SOp WaveIx WaveIx) : Prop where
  continuous (j i) : ContinuousOn (fun t => (X t).get j i) hours
  support (t) (ht : t ∈ hours) (j i) (h : (X t).get j i ≠ 0) :
    slam j.1 ∈ track hot (10 ^ 6) t ∧ slam i.1 ∈ track hot (10 ^ 6) t ∧
    slam j.1 ≤ 128 * slam i.1 ∧ slam i.1 ≤ 128 * slam j.1 ∧ j.2.1 = i.2.1

variable [Scene] [Pace]

/-- Anchoring and observable estimates.
For order-one symbols we include the improvement in size near a focus,
upon multiplying by the weight at patch scale. -/
structure Anchored (hot thick : Bool) (r : ℝ)
    (X : Hy (ℝ → SOp WaveIx WaveIx)) (a : Hy (ℝ → Mark)) : Prop where
  rim : Ev (Rim hot X)
  snap (t p : Hy ℝ) (ht : Ev (t ∈ hours)) (hp : Ev (1 ≤ p)) :
    Snap .space .base (cost thick r p) p 1 2048 1 (anchor (X t) p) (focus plate (a t) p)
  weighted (h : thick = true) (t p R : Hy ℝ) (ht : Ev (t ∈ hours)) (hp : Ev (1 ≤ p))
      (hR : Ev (1 ≤ p * R ∧ R ≤ 1 ∧ Optic.A ≤ R ∧ |Real.sin t| ≤ R)) :
    Snap .space .base (cost thick r p * R) p R⁻¹ 2048 1
      (sscalarOp (fun x => weight R x) ⊚ anchor (X t) p)
      (fun x => weight R x • focus plate (a t) p x)

end Cups

/-- Anchoring the three observable families we use. -/
class CupsAPI [Request] [Design] [Scene] [Pace] [WGeo.Yard] [Cups] : Prop where
  j (hot : Bool) (f : Hy (Bool → V 3 → ℝ)) (hf : Optic.Spice angleRate f) :
    Cups.Anchored hot false angleRate (Cups.J hot f) (Optic.J hot f)
  y (f : Hy (Bool → V 3 → ℝ)) (hf : Optic.Spice binRate f) :
    Cups.Anchored true false binRate (Cups.Y true f) (Optic.Y true f)
  z (hot a : Bool) (i : Fin 4) :
    Cups.Anchored hot true Optic.tau (Cups.Z hot a i) (Optic.Z hot a i)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front
