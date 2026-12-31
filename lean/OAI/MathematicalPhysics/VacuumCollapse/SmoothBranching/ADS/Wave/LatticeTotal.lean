module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveLatticeThrough
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyKmanDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseElementary

/-!
# Through kernel, scalar part and stress

Reflecting proof; see `ADS`, §Interaction and transverse derivative at zero impact
in the chapter on station mechanics. More definitions:

* `Through.green`, `Through.full`: kernel and operator, also usable for odd inputs
* `Through.total`, `Through.totalTime`: put together the scalar part and the part on
  nonconstant even modes
* `Through.oval`: kernel operator used to compute the action of `Through.val` at 0
* `Through.stress`: single-site stress
* `Through.dipAdj`: adjoint field for the dipole
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc

variable [Zoom]

/-- An even angular field with bandwidth tier `r`. -/
structure EvenZ (r : ℝ) (f : KS2 → K) : Prop where
  even (x : KS2) : f (-x) = f x
  reg : RegularZ r f Set.univ

structure EvenZ0 (r : ℝ) (f : KS2 → K) : Prop extends EvenZ r f where
  mean_zero : integralZ kProb2 f = 0

variable {r s : ℝ} {f : KS2 → K}

theorem EvenZ.weaken (h : EvenZ r f) (hrs : r ≤ s) : EvenZ s f :=
  ⟨h.even, h.reg.weaken hrs⟩

theorem EvenZ0.weaken (h : EvenZ0 r f) (hrs : r ≤ s) : EvenZ0 s f :=
  ⟨h.toEvenZ.weaken hrs, h.mean_zero⟩

namespace Through

def atanh (x : K) : K :=
  K.log ((1 + x) / (1 - x)) / 2

/-- Kernel on unit-energy rays through the center. `w` is the cosine of the
through time difference; `x` is the scalar product of directions. Used in the
interior `-1 < w, x < 1`. -/
def green (w x : K) : K :=
  (1 - w * x) * |atanh w - atanh x| - |w - x|

def greenc (ε w x : K) : K :=
  green w (max (-1 + ε) (min (1 - ε) x))

/-- Used as ε → 0, when the limit against an even input gives
the operator K at zero. -/
def kernel (ε x : K) : K :=
  (1 - x) * ((K.log (ε ^ 2 + (1 - x) / 2) - K.log (ε ^ 2 + (1 + x) / 2)) / 2 - 1 / 2)

def limitPos {E : Type} [Sub E] [Prices E] [Nonempty E] (f : K → E) : E :=
  Classical.epsilon fun x =>
    ∀ p : ℝ, ∃ q : ℝ, ∀ ε : K, 0 < ε → Price q ε → Price p (f ε - x)

def full (τ : K) (ρ : KS2 → K) (x : KS2) : K :=
  limitPos fun ε => ∫ᶻ y, greenc ε (K.cos τ) (x.1 ⬝ᵥ y.1) * ρ y ∂kProb2

def oval (ρ : KS2 → KC) (x : KS2) : KC :=
  limitPos fun ε => ∫ᶻ y, kernel ε (x.1 ⬝ᵥ y.1) • ρ y ∂kProb2

def scalar (τ : K) : K :=
  -K.log (2 * K.sin τ) + K.real (2 * Real.log 2 - 1 / 2)

variable [Through]

def total (τ : K) (ρ : KS2 → K) (x : KS2) : K :=
  scalar τ * integralZ kProb2 ρ + Through.val τ ρ x

def totalTime (τ : K) (ρ : KS2 → K) (x : KS2) : K :=
  -(K.cos τ / K.sin τ) * integralZ kProb2 ρ + Through.time τ ρ x

/-- Axial stress; the rotation on densities here uses the *pullback* sign.
`J` is the first impact moment, `ρ` the angular energy density. -/
def stress (ρ : KS2 → K) (J : KS2 → Fin 3 → K) : K :=
  ∫ᶻ x, J x ⬝ᵥ KS2.grad (Through.poisson (kRderiv 2 ρ)) x ∂kProb2

def gradAdj (J : KS2 → Fin 3 → K) (x : KS2) : K :=
  -∑ i, kRderiv i (fun y => cross3 y.1 (J y) i) x

/-- Adjoint field for dipole energy.
`T`, `J` are time and impact moments of the partner;
`τ` is partner time minus base time. -/
def dipAdj (τ : K) (T : KS2 → K) (J : KS2 → Fin 3 → K) : KS2 → K :=
  totalTime τ T + impact τ (gradAdj J)

end Through

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave
