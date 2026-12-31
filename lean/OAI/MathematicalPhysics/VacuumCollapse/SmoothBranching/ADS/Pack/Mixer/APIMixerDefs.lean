module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.Flat
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.Chart
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.WaveCircle

/-!
# Mixing kernel

We work over the zoom field with the angular operator for the exact quartic,
in wall oscillator coordinates. We never have to keep the full auxiliary
(e.g. fermion) fiber when estimating it: use the compression to the four
helicity pairs. In fact in the finite spin model the fiber is

      X: trivial   ⊕   X: spin 4
      Y: spin 4        Y: trivial

and compression retains both extreme weights on each side. Thus even a product of
a rotation in X and one in Y compresses as a composition.

`koKip` is our angular kernel pairing (normalization as for `Pack.B`).
See ADS qpack.

Colors: X (`false`) mixes complex-linearly. Y (`true`) is conjugate to X by
reflection of the second leg; we also reverse its azimuth convention.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.Mixer

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc
open scoped ComplexConjugate

variable [Zoom]

/-! ## Single leg -/

/-- Packet-chart installation, retaining both components before wall reflection. -/
def pre (q u : K) (x : Rad) : Rad :=
  fun z j => winst q u (fun w => x w j) z

/-- Reflection. Not to be confused with spatial inversion. -/
def mirror (x : Rad) : Rad :=
  fun z j => x (KSpin.flip z) j.rev

/-- Isometric embedding as a mirror-invariant state. -/
def double (x : WallOsc) : Rad :=
  fun z => (K.sqrt 2)⁻¹ • arr2 (x z) (wflip x z)

/-- Second leg reflection in position. -/
def flipRight (p : Duo) : Duo := (p.1, KSpin.flip p.2)

/-- Switch second helicity. -/
def flipHel (v : HH) : HH := fun i j => v i j.rev

def mirRight (a : Twin) : Twin := fun p => flipHel (a (flipRight p))

/-! ## Rotations -/

def rotPt (d : Bool) (θ φ : K) : Duo → Duo :=
  if d then flipRight ∘ mixPt θ (-φ) ∘ flipRight else mixPt θ φ

def rotHel (d : Bool) (θ φ : K) : HH → HH :=
  if d then flipHel ∘ mixHel θ (-φ) ∘ flipHel else mixHel θ φ

def rotBos (d : Bool) (θ φ : K) (a : Twin) : Twin :=
  fun p => a (rotPt d θ φ p)

def rot (d : Bool) (θ φ : K) (a : Twin) : Twin :=
  fun p => rotHel d θ φ (rotBos d θ φ a p)

def bothPt (θ φ τ ψ : K) : Duo → Duo :=
  rotPt false θ φ ∘ rotPt true τ ψ

def bothHel (θ φ τ ψ : K) : HH → HH :=
  rotHel true τ ψ ∘ rotHel false θ φ

/-- Rotate in both factors, including helicity. -/
def rotBoth (θ φ τ ψ : K) (a : Twin) : Twin :=
  fun p => bothHel θ φ τ ψ (a (bothPt θ φ τ ψ p))

abbrev Sheet := Fin 2 × Fin 2

/-- Matrix entry of the compressed fiber. Input k, output j. -/
def helEntry (θ φ τ ψ : K) (j k : Sheet) : KC :=
  bothHel θ φ τ ψ (Pi.single k.1 (Pi.single k.2 1)) j.1 j.2

/-- Rotation pairing. Ket first. -/
def raw (a b : Twin) (θ φ τ ψ : K) : KC :=
  kip2 b (rotBoth θ φ τ ψ a)

/-- Same, without fiber, on simple tensors. -/
def bare (f g f' g' : WallOsc) (θ φ τ ψ : K) : KC :=
  kip2 (fun p : Duo => f' p.1 * g' p.2) (fun p =>
    let s := bothPt θ φ τ ψ p
    f s.1 * g s.2)

/-- Two-angle matrix element. Each angle specifies a rotation by half
that angle on a flat great circle. Azimuths averaged independently. -/
def mixShell (a b : Twin) (θ τ : K) : KC :=
  ∫ᶻ φ, (∫ᶻ ψ, raw a b θ φ τ ψ ∂circleZ) ∂circleZ

/-! ## Quartic kernel pairing -/

/-- Radial operator (one axis and the cone). -/
def koFog (g : K → K → KC) (t : K) : KC :=
  (K.sin t)⁻¹ •
    ((-2 : K) • iterZ 2 (g t) 0 1 - (4 / K.sin t ^ 2) • (g t 0 - g t t))

/-- Symmetrized between the two axes. -/
def koOp (g : K → K → KC) (t : K) : KC :=
  (2⁻¹ : K) • (koFog g t + koFog (Function.swap g) t)

/-- Extension of the quartic to ordered helicity pairs.
Ket first. The parameter allows a constant shift.
-/
def koKip (c : K) (a b : Twin) : KC :=
  c • kip2 b a + ∫ᶻ t in 0..K.pi/2, koOp (mixShell a b) t

/-! ## Cayley parameters -/

/-- The denominator. -/
def cayDen (θ τ : K) : K := K.cos (θ/2) + K.cos (τ/2)

/-- Plane frequency for the pair of rotations. -/
def cayFreq (θ φ τ ψ : K) : KC × KC :=
  ((4 * K.sin (θ/2) / cayDen θ τ) • KC.phase φ,
   (4 * K.sin (τ/2) / cayDen θ τ) • KC.phase ψ)

/-- Amplitude in Weyl symbol. -/
def cayJac (θ τ : K) : K :=
  (2 / cayDen θ τ)^4

/-! ## Angle changes -/

/-- Change to angle adapted to a cutoff:
* k=false: twice angle arctan(h/2), gives exact radial measure dh/h.
* k=true: four times angle arctan(h/4), gives exact axis frequency.
-/
def bend (k : Bool) (h : K) : K :=
  ∫ᶻ t in 0..h, (1 + (t / if k then 4 else 2)^2)⁻¹

def bendStop (k : Bool) : K :=
  if k then 4 * (K.sqrt 2 - 1) else 2

/-- Jacobian from angle measure divided by sine, relative to dh/h. -/
def bendJac (k : Bool) (h : K) : K :=
  if k then (1+(h/4)^2) / (1-(h/4)^2) else 1

/-- Matrix element in rescaled angles. -/
def bent (k : Bool) (η : K) (a b : Twin) (s t : K) : KC :=
  mixShell a b (bend k (η*s)) (bend k (η*t))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.Mixer
