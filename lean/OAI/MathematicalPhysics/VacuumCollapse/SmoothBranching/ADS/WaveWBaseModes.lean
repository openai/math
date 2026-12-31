module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptySpin
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonSchBasic

/-!
# Oscillator conventions, graviton modes

Definitions for the flat-diamond model of positive-frequency free fields in ADS chapter Q.
The real-column layout of momentum-spinor coordinates, the choice of Pauli matrices and
the phase of the polarization are as in `Empty.Spin`.

* Oscillator action norm: ordinary L² Lebesgue measure on the real spinor variables.
* Weyl-plane-wave formula: spacetime phase `exp(i p·X)` where p is future
  (`p = Spin.nullVec (Spin.asSpin λ)`, dot with **negative** time component).
* Default flat coordinates `X` centered at the wall. More precisely the flat chart center
  is `t=0` and `q=(0,0,-1,0)∈S³`; the coordinates are time and spatial coordinates along
  the first, second, last ambient axes there.
* Cylinder field `graviton` is the **single** chiral field in the right-invariant frame.
  Away from the oscillator phase sector of gravity it gives the field of the projection.
* `GMode`: labels for positive-frequency modes. Spatial energy is `n+3`.
  Their oscillator wavefunctions are `GMode.fock`, orthonormal.
* Values on coherent Gaussians specify continuous linear operations.
  We use this to state the normalizations compactly.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false

@[expose] public section
noncomputable section

open MeasureTheory Matrix
open scoped ComplexConjugate Real

abbrev GravOsc := V 4 → ℂ

namespace Grav

def chiral (a : GravOsc) : Prop :=
  ∀ (θ : ℝ) (z : V 4), a (Spin.phase θ z) = Complex.exp (-4 * Complex.I * θ) * a z

structure State (a : GravOsc) : Prop where
  rapid : Rapid a
  chiral : chiral a

def proj (a : GravOsc) : GravOsc := fun z =>
  (2 * (π : ℂ))⁻¹ * ∫ θ in Set.Ioc (0:ℝ) (2*π),
    Complex.exp (4 * Complex.I * θ) * a (Spin.phase θ z)

/-- Unnormalized Fock beam. -/
def beam (v w : CV 2) : GravOsc := fun z =>
  let u := Spin.asSpin z
  Complex.exp (- ((z ⬝ᵥ z : ℝ) : ℂ) / 2 + star u ⬝ᵥ v + star w ⬝ᵥ u - star w ⬝ᵥ v)

/-- Normalized Gaussian of standard width. -/
def coherent (x ξ : V 4) : GravOsc := fun z =>
  (π : ℂ)⁻¹ * Complex.exp (- (((z-x) ⬝ᵥ (z-x) : ℝ) : ℂ) / 2 +
    Complex.I * (ξ ⬝ᵥ (z-(2:ℝ)⁻¹ • x) : ℝ))

def energy (a : GravOsc) : GravOsc := fun z =>
  (((z ⬝ᵥ z : ℝ) : ℂ) * a z - ∑ i : Fin 4,
    fderiv ℝ (fun y ↦ fderiv ℝ a y (Pi.single i 1)) z (Pi.single i 1)) / 4

def wallQuarterQ : V 4 := (Real.sqrt 2)⁻¹ • arr4 0 0 (-1) 1
def wallQuarter : CM 2 := Spin.qmat wallQuarterQ

/-- Value of `graviton (beam v w)`. The overall factor corresponds to flat
plane-wave polarization `Spin.pol`, volume in `V 4` with no normalizing factor;
the compactification factor between the two metrics is two at chart center. -/
def beamField (v w : CV 2) (x : ESU) : CM 3 :=
  let t : ℝ := x.1
  let v' := wallQuarter *ᵥ v
  let w' := wallQuarterᴴ *ᵥ w
  (8 * (π : ℂ) ^ 2 * Complex.exp (-3 * Complex.I * t +
    Complex.exp (-Complex.I * t) * (star w' ⬝ᵥ ((Spin.qmat x.2.val)ᴴ *ᵥ v')))) • Spin.pol v'

def observe (values : CV 2 → CV 2 → ℂ) : GravOsc → ℂ :=
  Classical.epsilon fun L =>
    RapObs L ∧ (∀ (c : ℂ) (a : GravOsc), Rapid a → L (c • a) = c * L a) ∧
    ∀ v w, L (beam v w) = values v w

end Grav

def graviton (a : GravOsc) (x : ESU) : CM 3 :=
  Matrix.of (fun i j => Grav.observe (fun v w => Grav.beamField v w x i j) a)

-- Mode indices.

abbrev GMode := (n : ℕ) × Fin (n+5) × Fin (n+1)

namespace GMode

def freq (k : GMode) := k.1 + 3

def monomial (k : GMode) (v w : CV 2) : ℂ :=
  Spin.spinVec (k.1+4) v k.2.1 * conj (Spin.spinVec k.1 w k.2.2) /
    (Real.sqrt (((k.1+4).factorial : ℝ) * k.1.factorial))

/-- Normalized mode in oscillator variables. Characterized by its transform on beams:
the pairing with a beam is `π times` the normalized monomial in the beam parameters. -/
def fock (k : GMode) : GravOsc :=
  Classical.epsilon fun a =>
    Rapid a ∧ ∀ v w : CV 2, ip2 a (Grav.beam v w) = π * monomial k v w

end GMode

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
