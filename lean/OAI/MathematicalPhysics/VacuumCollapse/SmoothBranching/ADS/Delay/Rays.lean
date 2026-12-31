module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveWBaseModes
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Ray.Core
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.Bessel.Bessel
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyRotation
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyPolar

/-!
# Twistor incidence

Phase-space description of null rays on the empty doubled cylinder,
in wall-diamond oscillator variables (ADS Q, qquartic).
The twistor carries two circular coordinates or centered spinors `left`, `right`;
incidence with a spacetime point means their positive-energy coherent
beam phase has real part maximal there (on horizontal twistors).
This gives the same incidence as the spinor phase of the flat plane-wave integral
but extends directly through infinity.

* `OnRay Z t p`: twistor `Z` labels ray `p` on time section `t`. Use nonzero
  energy, right-invariant spatial momentum and future time (Hamiltonian `rad`).
* `ray` gives that ray at any time. Use on `Valid`.
* `symbol`: function F of the two pair moments, for optical delay.
* `rChart`: a spatial chart on rays suited to reading optical velocities.
  `onRay_loc` gives the exact chart formula.

`RaysAPI` is the incidence theorem. See also `Delay.KRays` on transfer to K;
`Delay.Symbol` for symbol calculus.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Delay

set_option autoImplicit false

@[expose] public section
noncomputable section

open WGeo Spin
open scoped Matrix

/-- Twistor, pair (position, momentum) of oscillator phase space. -/
abbrev Tw := V 4 × V 4

/-- Vanishing common-phase momentum, also allows zero. -/
def horizontal (Z : Tw) : Prop := (star (asSpin Z.1) ⬝ᵥ asSpin Z.2).im = 0

def Valid (Z : Tw) : Prop := horizontal Z ∧ Z ≠ 0

def left (Z : Tw) : CV 2 :=
  Grav.wallQuarter *ᵥ ((2 : ℂ)⁻¹ • (asSpin Z.1 + Complex.I • asSpin Z.2))

def right (Z : Tw) : CV 2 :=
  Grav.wallQuarterᴴ *ᵥ ((2 : ℂ)⁻¹ • (asSpin Z.1 - Complex.I • asSpin Z.2))

def momentum (Z : Tw) : V 3 := (2 : ℝ) • space (nullVec (left Z))

def rtEnergy (Z : Tw) : ℝ := (Z.1 ⬝ᵥ Z.1) / 4 + (Z.2 ⬝ᵥ Z.2) / 4

/-- Incidence with ray on time section. -/
structure OnRay (Z : Tw) (t : ℝ) (p : Ray.Point) : Prop where
  mom : momentum Z = p.2
  sync : right Z = Complex.exp (-Complex.I * t) • ((qmat p.1.1)ᴴ *ᵥ left Z)
  ne : p.2 ≠ 0

/-- Quaternion with given first column, polymorphic formula in real components. -/
def firstColumn {R : Type} [Neg R] (a b c d : R) : Fin 4 → R :=
  packQ (arr3 (-c) (-d) b) a

def colQ (v : CV 2) : V 4 :=
  firstColumn (v 0).re (v 1).re (v 0).im (v 1).im

def posNum (Z : Tw) (t : ℝ) : V 4 :=
  mulQ (colQ (Complex.exp (-Complex.I * t) • left Z)) (conjQ (colQ (right Z)))

/-- Explicit ray. Position uses the SU(2) matrix mapping right spinor
to time-adjusted left spinor. -/
def ray (Z : Tw) (t : ℝ) : Ray.Point := (sph.toSph (posNum Z t), momentum Z)

def rtPhase (s : ℝ) (Z : Tw) : Tw := (phase s Z.1, phase s Z.2)

def rtFlip (Z : Tw) : Tw := (Spin.flip Z.1, Spin.flip Z.2)

/-- Common reflection at the wall. -/
def rMirror (p : Ray.Point) : Ray.Point :=
  (S3.mirror p.1, (-S3.rotate p.1⁻¹) *ᵥ p.2)

/-- Change origin in time (labeling the same point at time later by s). -/
def rtRot (s : ℝ) (Z : Tw) : Tw :=
  (Real.cos (s/2) • Z.1 - Real.sin (s/2) • Z.2,
   Real.sin (s/2) • Z.1 + Real.cos (s/2) • Z.2)

/-- Spatial round ray shift in the positive family. -/
def rRound (s : ℝ) (p : Ray.Point) : Ray.Point :=
  (S3.polar s (sph.toSph p.2) * p.1, p.2)

/-- Stereographic ray chart. Here x is stereo position; **twice** p
is momentum in the stereo coordinates. -/
def rChart (x p : V 3) : Ray.Point :=
  ((sph.stereo true).symm x,
    imQ (mulQ (mulQ (packQ x 1) (packQ p 0)) (packQ (-x) 1)))

def rSigma (x : V 3) (z : V 4) : V 4 := asReal (psigma x *ᵥ asSpin z)

/-- Twistor in centered coordinates to wall coordinates. -/
def rtWall (Z : Tw) : Tw :=
  let j := rSigma (Pi.single 2 1)
  (Real.sqrt 2)⁻¹ • (Z.1 + j Z.2, Z.2 - j Z.1)

def rtLoc (t u : ℝ) (Z : Tw) : Tw :=
  rtWall (rtRot t (Z.1, u • Z.2))

def crossX (Z W : Tw) : ℂ :=
  (star (asSpin Z.1) ⬝ᵥ asSpin W.2 - star (asSpin Z.2) ⬝ᵥ asSpin W.1) / 2

def crossY (Z W : Tw) : ℂ :=
  (asSpin Z.1 ⬝ᵥ asSpin W.2 - asSpin Z.2 ⬝ᵥ asSpin W.1) / 2

open Classical in
/-- Optical pair function. Arbitrary value zero on the axes. -/
def symbol (Z W : Tw) : ℝ :=
  if crossX Z W ≠ 0 ∧ crossY Z W ≠ 0 then
    Pack.Bessel.f ‖crossX Z W‖ ‖crossY Z W‖
  else 0

theorem valid_left {x : V 4} (hx : x ≠ 0) : Valid (x, 0) :=
  ⟨by
    have hz : asSpin 0 = 0 := by funext i; fin_cases i <;> rfl
    simp only [horizontal, hz, dotProduct_zero, Complex.zero_im],
  fun h => hx (congrArg Prod.fst h)⟩

theorem valid_right {y : V 4} (hy : y ≠ 0) : Valid (0, y) :=
  ⟨by
    have hz : asSpin 0 = 0 := by funext i; fin_cases i <;> rfl
    simp only [horizontal, hz, star_zero, zero_dotProduct, Complex.zero_im],
  fun h => hy (congrArg Prod.snd h)⟩

open scoped ContDiff

class RaysAPI : Prop where
  onRay_iff {Z : Tw} {t : ℝ} {p : Ray.Point} :
    OnRay Z t p ↔ Valid Z ∧ ray Z t = p

  exists_onRay (t : ℝ) {p : Ray.Point} (hp : p.2 ≠ 0) :
    ∃ Z, OnRay Z t p
  unique {Z W : Tw} {t : ℝ} {p : Ray.Point} (h : OnRay Z t p) (h' : OnRay W t p) :
    ∃ s : ℝ, W = rtPhase s Z

  /-- Quantitative phase uniqueness. -/
  fiber_bound {Z W : Tw} {t : ℝ} {p q : Ray.Point}
      (h : OnRay Z t p) (h' : OnRay W t q) :
    ∃ s : ℝ, |s| ≤ Real.pi ∧ rtEnergy (W - rtPhase s Z) ≤
      2 * rad (q.2 - p.2) + rtEnergy Z * rad (q.1.1 - p.1.1)^2

  energy {Z : Tw} {t : ℝ} {p : Ray.Point} (h : OnRay Z t p) :
    rad p.2 = rtEnergy Z
  numerator {Z : Tw} {t : ℝ} {p : Ray.Point} (h : OnRay Z t p) :
    posNum Z t = rtEnergy Z • p.1.1
  cd_ray {Z : Tw} (h : Valid Z) (t : ℝ) :
    ContDiffAt ℝ ∞ (fun x : Tw × ℝ => Ray.pack (ray x.1 x.2)) (Z, t)

  phase {Z : Tw} {t : ℝ} {p : Ray.Point} (h : OnRay Z t p) (s : ℝ) :
    OnRay (rtPhase s Z) t p
  smul {Z : Tw} {t : ℝ} {p : Ray.Point} (h : OnRay Z t p) {c : ℝ} (hc : c ≠ 0) :
    OnRay (c • Z) t (p.1, c ^ 2 • p.2)
  mirror {Z : Tw} {t : ℝ} {p : Ray.Point} (h : OnRay Z t p) :
    OnRay (rtFlip Z) t (rMirror p)
  rot {Z : Tw} {t : ℝ} {p : Ray.Point} (h : OnRay Z t p) (s : ℝ) :
    OnRay (rtRot s Z) (t+s) p
  shift {Z : Tw} {t : ℝ} {p : Ray.Point} (h : OnRay Z t p) (s : ℝ) :
    OnRay Z (t+s) (rRound s p)
  flow {Z : Tw} {t : ℝ} {p : Ray.Point} (h : OnRay Z t p) (b : ℝ) :
    OnRay Z b (Ray.flow Ray.empty .pos t b p)

  onRay_loc (t u : ℝ) {z : V 4} (hz : z ≠ 0) (x : V 3) :
    OnRay (rtLoc t u (z, (2 : ℝ)⁻¹ • rSigma x z)) t
      (rChart ((-u/2) • x)
        (((z ⬝ᵥ z)/4) • (sph.toSph (space (nullVec (asSpin z)))).1))

  rad_rChart (x p : V 3) : rad (rChart x p).2 = (1 + x ⬝ᵥ x) * rad p
  rad_null (x : V 4) : rad (space (nullVec (asSpin x))) = (x ⬝ᵥ x) / 2

  boundX {Z W : Tw} {t : ℝ} {p q : Ray.Point} (h : OnRay Z t p) (h' : OnRay W t q) :
    ‖crossX Z W‖ ^ 2 ≤ rtEnergy Z * rtEnergy W * rad (p.1.1 - q.1.1)^2
  boundY {Z W : Tw} {t : ℝ} {p q : Ray.Point} (h : OnRay Z t p) (h' : OnRay W t q) :
    ‖crossY Z W‖ ^ 2 ≤ rtEnergy Z * rtEnergy W * rad (p.1.1 - (S3.mirror q.1).1)^2
  beam_coord {Z : Tw} {t : ℝ} {p : Ray.Point} (h : OnRay Z t p) (q : V 4) :
    Complex.exp (-Complex.I * t) * (star (right Z) ⬝ᵥ ((qmat q)ᴴ *ᵥ left Z)) =
      ⟨rtEnergy Z * (p.1.1 ⬝ᵥ q), -(p.2 ⬝ᵥ imQ (mulQ p.1.1 (conjQ q)))⟩

  z_left {x : V 4} (hx : x ≠ 0) (t : ℝ) :
    S3.z (ray (x, 0) t).1 = 2 * nullVec (asSpin x) 3 / (x ⬝ᵥ x) * Real.sin t
  z_right {y : V 4} (hy : y ≠ 0) (t : ℝ) :
    S3.z (ray (0, y) t).1 = -(2 * nullVec (asSpin y) 3 / (y ⬝ᵥ y)) * Real.sin t
  apex_left {x : V 4} (hx : x ≠ 0) :
    (ray (x, 0) 0).1.1 = arr4 0 0 (-1) 0
  apex_right {y : V 4} (hy : y ≠ 0) :
    (ray (0, y) 0).1.1 = arr4 0 0 1 0

export RaysAPI (onRay_iff exists_onRay cd_ray onRay_loc rad_rChart rad_null
  z_left z_right apex_left apex_right)
namespace OnRay
export RaysAPI (unique fiber_bound energy numerator phase smul mirror rot shift flow
  boundX boundY beam_coord)
end OnRay

variable [RaysAPI] {Z : Tw} {t : ℝ} {p : Ray.Point}

theorem OnRay.valid (h : OnRay Z t p) : Valid Z := (onRay_iff.mp h).1

theorem OnRay.eq (h : OnRay Z t p) : ray Z t = p := (onRay_iff.mp h).2

theorem Valid.onRay (h : Valid Z) (a : ℝ) : OnRay Z a (ray Z a) :=
  onRay_iff.mpr ⟨h, rfl⟩

theorem Valid.energy_pos (h : Valid Z) : 0 < rtEnergy Z := by
  rw [← (h.onRay 0).energy]
  exact rad_pos_iff.mpr (h.onRay 0).ne

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Delay
