module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.AFLine
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WavePackKCoreAnalysis

/-!
# Binding packet pairs

Reflecting proof, ADS hmem and hcell. Vocabulary for the resonant interaction
in a membrane. In the radiation profile use one shear slot and helicity at a time.
An interaction that pairs such slots is reduced, to leading order, to one of the
quantities in this file. Here are some features of the kernel:

* Away from persistent crossings the logarithm uses just the classical geometry.
* For the interaction between opposite rulings in the same chamber, it is replaced
  by a Hartree-type interaction on the transverse oscillators, defined using
  rotating quadratures.
* It is useful to switch from the radiation amplitude itself to a normal form
  in which the oscillator quadrature *angle* in the Hartree interaction is given
  by a half-longitude difference, and in which the squared norm is energy.
* The through subtraction used in cell mechanics also has a leading order rule
  (classical).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc

open Pack
open scoped ComplexConjugate

variable [Zoom]

/-! ## Quadratures in two dimensions -/

/-- The rotation `exp(−iθN)` on unit oscillator, N the level.
Positions go to `cos(θ)y + sin(θ)ξ`. -/
def qRot (θ : K) (u : Y → KC) : Y → KC :=
  kRotate (phaseRot (-θ)) u

/-- Unitary dilation for positive scale. -/
def qDil (s : K) (u : Y → KC) : Y → KC :=
  fun y => s⁻¹ • u (s⁻¹ • y)

/-- Polarized density for the quadrature `a y + b ξ`. -/
def qDens (a b : K) (u v : Y → KC) : Y → KC :=
  let s := (a^2 + b^2)⁻¹
  fun y => ∫ᶻ ξ, kwig u v ((a*s) • y - b • ξ, (b*s) • y + a • ξ)

/-! ## Logarithm rules -/

section

variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]

/-- Integrate against `log |y|`, via polar coordinates and signed radius. -/
def logPair (φ : Y → A) : A :=
  ∫ᶻ r, (|r| * K.log |r| / 2) •
    ∫ᶻ θ in 0..2*K.pi, φ (arr2 (r * K.cos θ) (r * K.sin θ))

def logPotential (φ : Y → A) (x : Y) : A :=
  logPair fun y => φ (x-y)

/-- Potential of density scaled by t: log of `|x−t y|`. -/
def logScaled (t : K) (φ : Y → A) (x : Y) : A :=
  (t^2)⁻¹ • logPotential (fun y => φ (t⁻¹ • y)) x

/-- `log|2sin((θ-a)/2)|` average against a periodic function of θ, via the
change of variable `θ = a + v − sin v`. -/
def clog (a : K) (m : K → A) : A :=
  ∫ᶻ v,
    let t := v - K.sin v
    ((1 - K.cos v) * K.log |2 * K.sin (t/2)|) • m (a+t)
    ∂circleZ

end

/-! ## Traps -/

/-- Cost multiplier on a target `u`, for one angle of a trap.
Source state polarized: ket `w`, bra `v`. Widths `s` on target,
`t` on source. Both densities read on quadrature `y cos θ - ξ sin θ`. -/
def logTrap (s t θ : K) (w v u : Y → KC) : Y → KC :=
  let ρ := fun y => conj (qRot (-θ) v y) * qRot (-θ) w y
  qRot θ (fun y => logScaled t ρ (s • y) * qRot (-θ) u y)

/-! ## Ruling geometry -/

@[ext (iff := false)] structure Bowl where
  /-- Center time. -/
  τ : K
  /-- Signed radius. -/
  β : K
  /-- Rescaled energy. -/
  f : K → K

namespace Bowl

variable (a : Bowl)

def sign : K := a.β / |a.β|

/-- Dilation factor for transverse coordinates. -/
def D (ψ : K) : K :=
  K.sqrt (|a.β| * a.f ψ)

/-- Width on common quadratures. -/
def width (ψ : K) : K :=
  |a.β| / a.D ψ

/-- Put a physical amplitude into normal form: energy given by squared norm. -/
def std (u : Pattern KC) : Pattern KC :=
  fun ψ => K.sqrt (a.f ψ) • qDil (a.D ψ) (u ψ)

/-- Undo normal form. -/
def phys (u : Pattern KC) : Pattern KC :=
  fun ψ => (K.sqrt (a.f ψ))⁻¹ • qDil (a.D ψ)⁻¹ (u ψ)

variable (b : Bowl)

/-- Amplitude function for classical separation. -/
def sep (Δ : K) : K :=
  (a.β + b.β) * K.sin (Δ/2) - (a.τ - b.τ) * K.cos (Δ/2)

def span : K := K.sqrt ((a.β + b.β)^2 + (a.τ - b.τ)^2)

def Opp : Prop := a.τ = b.τ ∧ a.β = -b.β

/-- Phase offset at which separation vanishes. -/
def root : K :=
  Classical.epsilon fun t =>
    |t| ≤ 2*K.pi ∧ K.cos (t/2) * a.span b = a.β + b.β ∧
    K.sin (t/2) * a.span b = a.τ - b.τ

end Bowl

/-- Geometry read from a leaf. -/
def Leaf.bowl (x : Leaf) : Bowl := ⟨x.L.τ, x.L.β, x.f⟩

/-! ## Classical angular kernels -/

section

variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]

def hit (m : K → A) (ψ : K) : A :=
  ∫ᶻ t, (1 - K.cos t) • m (ψ-t) ∂circleZ

def hitLog (a : K) (m : K → A) (ψ : K) : A :=
  clog a (fun t => (1 - K.cos t) • m (ψ-t))

open Classical in
/-- Classical part of flat delay: kernel
`(1−cos Δ) (log |2sin(Δ/2)| − 1 − log |sep Δ|)`.
For opposite rulings use ℓ instead of absolute separation; one must also
include a trap term then. -/
def flatDelay (ℓ : K) (a b : Bowl) (m : K → A) (ψ : K) : A :=
  hitLog 0 m ψ - hit m ψ -
    (if a.Opp b then K.log ℓ • hit m ψ
     else hitLog (a.root b) m ψ + K.log (a.span b / 2) • hit m ψ)

/-- Through term: kernel `(1−cos Δ) (−log |cot(Δ/2)| − 1/2)`.
Only its even angular part enters the mechanic. -/
def thruDelay (m : K → A) (ψ : K) : A :=
  hitLog 0 m ψ - hitLog K.pi m ψ - (2:K)⁻¹ • hit m ψ

end

/-! ## Rates in normal form -/

def stdM (w v : Pattern KC) (ψ : K) : KC := kip2 (v ψ) (w ψ)

/-- Longitude integral making up a trap from an opposite ruling.
Target longitude `ψ` and state `u`. Source ket `w`, bra `v`. -/
def trap (a b : Bowl) (w v : Pattern KC) (ψ : K) (u : Y → KC) : Y → KC :=
  fun y => ∫ᶻ t,
    (1 - K.cos t) • logTrap (a.width ψ) (b.width (ψ-t)) (a.sign * t/2)
      (w (ψ-t)) (v (ψ-t)) u y
    ∂circleZ

open Classical in
def flatRate (ℓ : K) (a b : Bowl) (w v : Pattern KC) (ψ : K) (u : Y → KC) :
    Y → KC :=
  flatDelay ℓ a b (stdM w v) ψ • u -
    (if a.Opp b then trap a b w v ψ u else 0)

def netRate (ℓ : K) (a b : Bowl) (w v : Pattern KC) (ψ : K) (u : Y → KC) :
    Y → KC :=
  flatRate ℓ a b w v ψ u - thruDelay (stdM w v) ψ • u

/-- Flat leading matrix element. First both ket slots (rulings `a b` respectively),
then both bra slots in the same order. Slots expressed in normal form. -/
def flatEntry (ℓ : K) (a b : Bowl) (u w z v : Pattern KC) : KC :=
  ∫ᶻ ψ, kip2 (z ψ) (flatRate ℓ a b w v ψ (u ψ)) ∂circleZ

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem
