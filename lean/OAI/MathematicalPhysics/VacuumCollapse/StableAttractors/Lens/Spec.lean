module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAxis
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Corner.ConDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinEquation

/-!
# Focus hypotheses ([V] K1.4)

Interface from K to L near a node, for the parametrix part of the local
energy estimate (see `Second.Lens.Result`). Records a version of the K1.4
harmonic expansions and bounds; the smooth response enters separately
via the witness criterion (`Second.Robust.Node`).

One standard patch `U` in axis coordinates (used near a point in its interior).
Also standard are axis, base metric, settings. All field components are in lab
basis throughout, whether in axis or lab coordinates. We use a *conformal*
frame on the axis (`Axis.GoodAt`) and lab time (rather than proper time).

Conventions for reading `Spec` against K1.4:

* Spatial radius `rad` in axis coordinates. Sign `s`: incoming `true`,
  outgoing `false`.
* Mean plus real part of a (two-sided) finite Fourier series, with core
  and exterior representations on overlapping domains `rad < 100/k`,
  `rad > 1/k`. Would even tolerate mode zero (with even-mode bounds).
* Exterior amplitudes enter with a `p` factor. For leading `A` it suffices
  to have conormal bounds + `O(rad)` accuracy against polar
  traces `tip` (smooth in ambient angular variables at the sphere).
  We just use pointwise disjointness of `A` of opposite signs, not angular caps.
* Estimates allow subpower by default (`K.g`). `Corner.CN`: conormal,
  i.e. symbol estimates `Sym` with no cost for time derivatives and
  `1/rad` per spatial derivative. In core replace this by `k`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Lens

set_option autoImplicit false

@[expose] public section
noncomputable section

open ER

open Corner (rad dir)

abbrev Pt := X 4
abbrev CTenF := Pt → Ten ℂ

def a (k : ℝ) : ℝ := k ^ (-(1/4 : ℝ))
def p (k : ℝ) (x : Pt) : ℝ := k⁻¹ / rad x

def core (k : ℝ) (U : Set Pt) := {x ∈ U | rad x < 100 / k}
def exterior (k : ℝ) (U : Set Pt) := {x ∈ U | k⁻¹ < rad x}
def coreCost (k : ℝ) (i : Fin 4) := if i = 0 then (1 : ℝ) else k

/-- Flat incoming (`true`) or outgoing phase. -/
def signedTime (s : Bool) (x : Pt) : ℝ := x 0 + poleSign s * rad x

/-- Eikonal quadratic form in lab components. -/
def nullForm (g : Ten ℝ) (q : Pt) : ℝ :=
  ∑ i, ∑ j, unpack (invTen g) i j * q i * q j

def cis (x : ℝ) : ℂ := Complex.exp (x * Complex.I)

def realPart (z : Ten ℂ) : Ten ℝ := fun i => (z i).re

def parityScale (k : ℝ) (j : ℤ) : ℝ :=
  if Even j then a k ^ 2 else a k

/-- Data for K1.4 expansions. All fields in axis coordinates. -/
structure Series where
  modes : Finset ℤ
  mean : TenF
  coreAmp : ℤ → CTenF
  amp : Bool → ℤ → CTenF
  phase : Bool → ScalF
  /-- Base phases. -/
  phase₀ : Bool → ScalF
  /-- Leading amplitudes, i.e. the coefficients remaining after factoring out `p*a`. -/
  A : Bool → CTenF
  /-- Polar traces of `A` at the axis. -/
  tip : Bool → ℝ × X 3 → Ten ℂ

namespace Series

variable (F : Series)

def inner (k : ℝ) (x : Pt) : Ten ℝ :=
  F.mean x + realPart (∑ j ∈ F.modes, cis (j * k * x 0) • F.coreAmp j x)

def outer (k : ℝ) (x : Pt) : Ten ℝ :=
  F.mean x + p k x • realPart
    (∑ s, ∑ j ∈ F.modes, cis (j * k * F.phase s x) • F.amp s j x)

/-- Leading harmonic. -/
def harmonic (s : Bool) (j : ℤ) (x : Pt) : Ten ℂ :=
  if j = 1 then F.A s x else if j = -1 then star (F.A s x) else 0

/-- Eikonal defect for `mean`. -/
def eik (ax : Axis) (s : Bool) (x : Pt) : ℝ :=
  nullForm (F.mean x) (grad4 (F.phase s ∘ ax.localize) (ax.lab x))

/-- Amplitude for transport (divided by radius). -/
def radiation (s : Bool) (x : Pt) : Ten ℂ := (rad x)⁻¹ • F.A s x

end Series

def tipSet (U : Set Pt) : Set (ℝ × X 3) :=
  {z | X.cons z.1 (0 : X 3) ∈ U ∧ z.2 ∈ shell 3}

/-- Internal smoothness needed of the expansion data. -/
structure Series.Smooth (F : Series) (k : ℝ) (U : Set Pt) : Prop where
  mean : COn ⊤ F.mean U
  phase (s) : COn ⊤ (F.phase s) (exterior k U)
  phase₀ (s) : COn ⊤ (F.phase₀ s) (exterior k U)
  A (s) : COn ⊤ (F.A s) (exterior k U)
  tip (s) : COn ⊤ (F.tip s) (tipSet U)

variable (K : Scale)
local notation "k" => (K.val)

/-- K1.4 expansions and estimates. `g`, `base` metrics in lab.
`beam` specifies pointwise base transport/polarization in lab; the criterion
in `Second.Lens.Result` uses `BeamEq`. -/
structure Spec (U : Set Pt) (ax : Axis) (base : TenF)
    (g : ℋ TenF) (F : ℋ Series)
    (beam : ScalF → CTenF → Pt → Prop) : Prop where
  smooth : Ev (F.Smooth k U)
  metric (x : ℋ Pt) : Ev (x ∈ U) → Ev (CAt ⊤ g (ax.lab x))

  modes : Ev (1 ∈ F.modes ∧ -1 ∈ F.modes)
  size : K.Bd 0 (fun [Cur] => (F.modes.card : ℝ))
  freq (j : ℋ ℤ) : Ev (j ∈ F.modes) → K.Bd 0 (fun [Cur] => (j : ℝ))

  core_repr : Ev (∀ x ∈ core k U, g (ax.lab x) = F.inner k x)
  core_mean (x : ℋ Pt) : Ev (x ∈ core k U) →
    K.g.Sym ⊤ (F.mean - base ∘ ax.lab) x (coreCost k) (a k ^ 2)
  core_fast (j : ℋ ℤ) (x : ℋ Pt) : Ev (j ∈ F.modes) → Ev (x ∈ core k U) →
    K.g.Sym ⊤ (F.coreAmp j) x (coreCost k) (parityScale k j)

  repr : Ev (∀ x ∈ exterior k U, g (ax.lab x) = F.outer k x)
  mean : Corner.CN K.g (exterior k U) (fun _ => a k ^ 2) (F.mean - base ∘ ax.lab)
  fast (s : Bool) (j : ℋ ℤ) : Ev (j ∈ F.modes) →
    Corner.CN K.g (exterior k U) (fun x => parityScale k j * (p k x + a k ^ 2))
      (F.amp s j - a k • F.harmonic s j)

  phase₀ (s : Bool) : Corner.CN ordinary (exterior k U) (fun x => rad x ^ 2)
    (F.phase₀ s - signedTime s)
  phase (s : Bool) : Corner.CN K.g (exterior k U) (fun x => a k ^ 2 * rad x)
    (F.phase s - F.phase₀ s)
  eik (s : Bool) : Corner.CN K.g (exterior k U) (fun x => a k ^ 2 * p k x)
    (F.eik ax s)

  A (s : Bool) : Corner.CN K.g (exterior k U) (fun _ => 1) (F.A s)
  tip (s : Bool) (z : ℋ (ℝ × X 3)) : Ev (z ∈ tipSet U) →
    K.g.Sym ⊤ (F.tip s) z (fun _ => 1) 1
  limit (s : Bool) (x : ℋ Pt) : Ev (x ∈ exterior k U) →
    K.g.Dom (F.A s x - F.tip s (x 0, dir x)) (rad x)
  match_tip : Ev (∀ z ∈ tipSet U, F.tip false z = -F.tip true (z.1, -z.2))
  sep : Ev (∀ x ∈ exterior k U, F.A true x = 0 ∨ F.A false x = 0)

  wave : Ev (∀ s x, x ∈ exterior k U →
    beam (F.phase₀ s ∘ ax.localize) (F.radiation s ∘ ax.localize) (ax.lab x))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Lens
