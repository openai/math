module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WavePackKIP
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WavePackRad
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyKSphere

/-!
# Cell profiles, geometry and tubes

Interface for the reflecting-wave packet calculus. See ADS qpack,
qpackwall. We use the zoom field K so that the many negligible errors
literally vanish and we can speak of e.g. *support* in a tube.

* `Rad`: a cell profile in oscillator coordinates (`Pack.Rad` file).
* `ess`: soft (i.e., smooth in K with compact support), with the phase law.
* `erg`, `dir`: map from spinors to null momenta. `polar` is the corresponding
  unitary change of representation, and `radiation` Fourier transforms to retarded time.
* `Tube`: the radiation localization condition in qpackwall,
  formulated as support plus modulated smoothness in `polar`.
  `ScreenTube` is the version in `radiation`.
* `WallTube`: the condition in physical wall-trace variables.
* `mρ`, `mTime`, `mImpact`: first moments (Weyl currents) used in replacing
  through interactions by effective forces.

All polar-coordinate formulas use longitude around the *third* spatial axis;
latitude coordinate z is the sine latitude. Pauli convention (σ₃,σ₁,σ₂).
Angular density convention for the moments is relative to **probability** area.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc KSpin Matrix
open scoped ComplexConjugate

variable [Zoom]

/-- Smooth radiation amplitude with the two helicity laws. -/
def ess (a : Rad) : Prop := SoftZ a ∧ helic a

/-- Smooth wall-chart oscillator, positive-frequency convention. -/
def Pos (a : WallOsc) : Prop := SoftZ a ∧ chiral a

theorem ess.softZ {a : Rad} (ha : ess a) : SoftZ a := ha.1
theorem ess.helic {a : Rad} (ha : ess a) : helic a := ha.2

/-- Quantitative `ess`, also requiring annular support. No amplitude bound;
one can add e.g. `Price 0 a` or `Price 0 (knorm2 a)`. -/
structure RadBand (p : ℝ) (a : Rad) : Prop where
  band : Band p a
  helic : helic a
  annular : ∀ z, a z ≠ 0 → Low p z

theorem RadBand.ess {p : ℝ} {a : Rad} (ha : RadBand p a) : ess a :=
  ⟨ha.band.softZ, ha.helic⟩

/-! ## Geometry -/

/-- Direction of propagation; intended away from `z=0`. -/
def dir (z : Sp) : KS2 :=
  KSph.toSph (space (nullVec (asSpin z)))

/-- Oriented determinant of the two spinors. -/
def spdet (z w : Sp) : KC :=
  asSpin z 0 * asSpin w 1 - asSpin z 1 * asSpin w 0

/-- Spatial rotation. -/
def spin (r : KS3) (z : Sp) : Sp :=
  asReal (qmat r.1 *ᵥ asSpin z)

/-- Same rotation, on amplitudes. Active. -/
def rspin (r : KS3) (a : Rad) : Rad :=
  fun z => a (spin r⁻¹ z)

/-- Matrix `w·σ` applied to the spinor. -/
def spSigma (w : Fin 3 → K) (z : Sp) : Sp :=
  asReal (psigma w *ᵥ asSpin z)

/-- Infinitesimal spin rotation. -/
def spinGen (w : Fin 3 → K) (z : Sp) : Sp :=
  asReal ((-KC.I / 2) • asSpin (spSigma w z))

/-- Angular momentum. -/
def rang (w : Fin 3 → K) (a : Rad) : Rad :=
  fun z => (-KC.I) • difZ a z (spinGen w z)

/-- Retard in cell time. -/
def rshift (t : K) (a : Rad) : Rad :=
  fun z => KC.phase (t * erg z) • a z

/-- Dilation, unitary normalization. A radiation time t goes to s·t. -/
def rdil (s : K) (a : Rad) : Rad :=
  fun z => s • a (K.sqrt s • z)

/-! ## Polar and radiation -/

abbrev Polar := K × K × K
abbrev Film := Polar → Hel

/-- Unit spinor in the longitude gauge. This is
`exp(−iσ₂ φ/2) exp(iσ₁ asin(z)/2) (1,0)` (standard Pauli numbering).
As for `KS2.longitude`, z is clamped outside [−1,1]. -/
def lonSp (φ z : K) : Sp :=
  let y := min 1 (max (-1) z)
  let g := K.sqrt ((1 + K.sqrt (1 - y^2)) / 2)
  let h := y / (2*g)
  let c := K.cos (φ/2)
  let s := K.sin (φ/2)
  arr4 (c*g) (s*g) (-s*h) (c*h)

def lon (r : KS3) (φ z : K) : KS2 :=
  KS2.rotate r (KS2.longitude φ z)

def polarPt (r : KS3) (p : Polar) : Sp :=
  (2 * K.sqrt p.1) • spin r (lonSp p.2.1 p.2.2)

/-- Spectral half-density. The measure in `Polar` is dE dφ dz. The formula
extends by zero for negative E and constantly out the z faces (so, by zero
for tubes). -/
def polar (r : KS3) (a : Rad) : Film :=
  fun p => K.sqrt (4 * K.pi * p.1) • a (polarPt r p)

/-- Fourier transform in the energy only. -/
def radiation (r : KS3) (a : Rad) : Film :=
  fun p => (K.sqrt (2*K.pi))⁻¹ •
    ∫ᶻ E, KC.phase (-(p.1 * E)) • polar r a (E, p.2)

/-- A chosen inverse chart. The angle restores the phase fiber. -/
def polarWitness (r : KS3) (z : Sp) : Polar × K :=
  Classical.epsilon fun d =>
    0 < d.1.1 ∧ |d.1.2.2| ≤ 1 ∧ z = KSpin.phase d.2 (polarPt r d.1)

open Classical in
/-- Polar synthesis, intended on tubes only. -/
def unpolar (r : KS3) (g : Film) : Rad :=
  fun z =>
    if z = 0 then 0 else
    let d := polarWitness r z
    (K.sqrt (4 * K.pi * d.1.1))⁻¹ •
      fun j => KC.phase (winding j * d.2) * g d.1 j

/-- Radiation synthesis. -/
def unradiation (r : KS3) (g : Film) : Rad :=
  unpolar r fun p => (K.sqrt (2*K.pi))⁻¹ •
    ∫ᶻ t, KC.phase (p.1 * t) • g (t, p.2)

/-! ## Tubes -/

/-- In the frame rotated by `r`, waves running along the equator:
time τ of closest approach, energy F, angular momentum G. -/
structure RayRow where
  r : KS3
  τ : K
  F : K → K
  G : K → K

/-- Control with bandwidth d^(-p). -/
structure RowGood (p : ℝ) (s : RayRow) : Prop where
  time : Price 0 s.τ
  positive (φ : K) : 0 < s.F φ
  upper : Price (-2*p) (s.F 0)
  lower : High p (s.F 0)⁻¹
  sizeF (φ : K) : ExactPrice 0 (s.F φ / s.F 0)
  sizeG (φ : K) : Price 0 (s.G φ / s.F 0)
  oscF {φ ψ : K} : Price p (φ-ψ) → Price (-p) (s.F φ - s.F ψ)
  oscG {φ ψ : K} : Price p (φ-ψ) → Price (-p) (s.G φ - s.G ψ)
  periodF (φ : K) {k : K} : IntK k → s.F (φ + K.pi*k) = s.F φ
  periodG (φ : K) {k : K} : IntK k → s.G (φ + K.pi*k) = s.G φ

/-- Support at the level of rays, and smoothness on narrow boxes after modulation.

In coordinates (v,φ,z), modulate the film by the negative axial carrier G
and by a prescribed v-phase. Test smoothness on increments much smaller
(in price) than d^p * (scale,1,1). Use the carrier at the **center** only. -/
def FilmHol (p : ℝ) (s : RayRow) (scale : K) (freq : K → K) {A : Type}
    [SMul KC A] [Arcs A] (g : Polar → A) : Prop :=
  ∀ (x : Polar),
    Hol (fun y : Polar => KC.phase (freq x.2.1 * y.1 - s.G x.2.1 * y.2.1) • g y)
      {y | High p ((y.1 - x.1) / scale) ∧ High p (y.2 - x.2)}

/-- Row tube on spinor amplitudes. -/
structure Tube (p : ℝ) (s : RayRow) (a : Rad) : Prop where
  ess : ess a
  support (E φ z : K) : polar s.r a (E, φ, z) ≠ 0 →
    Price (-p) (E - s.F φ) ∧ Price (-p) (s.F 0 * z)
  hol : FilmHol p s (s.F 0) (fun _ => -s.τ) (polar s.r a)

/-- Row tube on radiation films in the same frame. -/
structure ScreenTube (p : ℝ) (s : RayRow) (g : Film) : Prop where
  lifts : Lifts g
  periodic (t φ z : K) {k : K} : IntK k → g (t, φ + 2*K.pi*k, z) = g (t, φ, z)
  support (t φ z : K) : g (t, φ, z) ≠ 0 →
    Price (-p) (s.F 0 * (t - s.τ)) ∧ Price (-p) (s.F 0 * z)
  hol : FilmHol p s 1 s.F g

/-- Tubes on physical wall traces, component by component. The definition
uses both projective copies (the support condition involves sine), but does
not impose periodicity, parity or spin constraints. -/
structure WallTube (q u : K) (p : ℝ) (s : RayRow) (f : K → KS2 → KC) : Prop where
  lifts : Lifts (Function.uncurry f)
  support (t φ z : K) : f t (lon s.r φ z) ≠ 0 →
    Price (-p) (s.F 0 * K.sin (t - q - u*s.τ - K.pi/2) / u) ∧ Price (-p) (s.F 0 * z)
  hol : FilmHol p s u (fun φ => s.F φ / u) (fun x => f x.1 (lon s.r x.2.1 x.2.2))

/-! ## Angular moments -/

def momUnit (n : KS2) : Sp :=
  Classical.epsilon fun z => dir z = n ∧ z ⬝ᵥ z = 1

/-- Radial valuation over a direction, against probability area.
Used for invariant densities, so we need not integrate over the spin phase. -/
def angVal (f : Sp → KC) (n : KS2) : KC :=
  ∫ᶻ E : K, (16 * K.pi^2 * max E 0) • f ((2*K.sqrt E) • momUnit n)

/-- Time-current direction. -/
def tdir (z : Sp) : Sp := (1/2 : K) • z

/-- Tangential impact-current direction. -/
def bdir (i : Fin 3) (z : Sp) : Sp :=
  (1/2 : K) • spSigma (Pi.single i 1 - ((dir z).1 i) • (dir z).1) z

/-- Weyl current. First argument is the ket. -/
def momCurr (x y : Rad) (z v : Sp) : KC :=
  (kip (y z) (difZ x z v) - kip (difZ y z v) (x z)) / (2 * KC.I)

/-- Angular energy density. -/
def mρ (x y : Rad) : KS2 → KC :=
  angVal (fun z => erg z • kip (y z) (x z))

def mTime (x y : Rad) : KS2 → KC :=
  angVal (fun z => momCurr x y z (tdir z))

/-- Closest position has the **negative** displacement. -/
def mImpact (x y : Rad) (n : KS2) (i : Fin 3) : KC :=
  angVal (fun z => momCurr x y z (bdir i z)) n

/-- Weyl action of an angularly weighted energy. -/
def mADens (w : KS2 → KC) (x : Rad) : Rad :=
  fun z => erg z • w (dir z) • x z

/-- Weyl action of a fiberwise linear symbol, symmetric ordering. -/
def momAct (v : Sp → Sp) (w : KS2 → KC) (x : Rad) : Rad :=
  fun z => (2 * KC.I)⁻¹ •
    ∑ j : Fin 4,
      let ej : Sp := Pi.single j 1
      let b := fun z => v z j • w (dir z)
      (b z • difZ x z ej + difZ (fun y => b y • x y) z ej)

def mATime (w : KS2 → KC) (x : Rad) : Rad :=
  momAct tdir w x

def mAImpact (w : KS2 → Fin 3 → KC) (x : Rad) : Rad :=
  ∑ i : Fin 3, momAct (bdir i) (fun n => w n i) x

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack
