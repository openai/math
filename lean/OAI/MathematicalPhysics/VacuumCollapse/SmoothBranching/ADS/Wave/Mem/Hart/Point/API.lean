module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.HartVocab

/-!
# The limiting point trap

Point-source limit in a chamber of the reflecting proof, ADS §hmem.
External API for this part of the spectral calculation.
We use `qRot (-θ)`, i.e., **positive** number phase at positive `θ`.

* `band k`: Fourier band of the log kernel expressed in rotating quadrature,
  weighted by the phase `exp(2 i k θ)`. Thus `k = 1` couples level `n`
  to level `n+2`. `hband` uses the additional weight `wt = 1 - cos(2θ)`.
* `H`: cost in the limit, after subtracting the log of width (at unit total
  source mass). Sign of log as in `Vocab`. `ground` is its normalized ground state.
* `L4`: oscillator Strichartz. `Kernel`: band representation,
  crucially a bound for **any** mean-zero angular weight.
  `Spectral`: ground state, gap and band bound used in the difference-mode test.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Hart.Point

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Pack
open scoped ComplexConjugate

section
variable [Zoom]

def logB (u v : Orbital) : KC := logPair fun y => conj (u y) * v y

def rotB (θ : K) (u v : Orbital) : KC :=
  logB (qRot (-θ) u) (qRot (-θ) v)

def wt (θ : K) : K := 1 - K.cos (2 * θ)

def band (k : K) (u : Orbital) : Orbital :=
  Classical.epsilon fun v => SoftZ v ∧ ∀ z : Orbital, SoftZ z →
    kip2 z v = ∫ᶻ θ, KC.phase (2 * k * θ) * rotB θ z u ∂circleZ

def hband (k : K) (u : Orbital) : Orbital :=
  band k u - (2:K)⁻¹ • (band (k - 1) u + band (k + 1) u)

def H (u : Orbital) : Orbital := hband 0 u

def energy (u : Orbital) : K := (kip2 u (H u)).re

def ground : Orbital :=
  Classical.epsilon fun u => SoftZ u ∧ kip2 u u = 1 ∧ (u 0).im = 0 ∧ 0 < (u 0).re ∧
    ∀ v, SoftZ v → energy u * knorm2 v ^ 2 ≤ energy v

end

class L4 : Prop where
  bound : ∀ [Zoom] {u : Orbital}, SoftZ u →
    (∫ᶻ θ, (∫ᶻ y, (qRot θ u y).abs ^ 4) ∂circleZ) ≲ₖ knorm2 u ^ 4

class Kernel : Prop where
  mean_zero : ∀ [Zoom] {f : K → KC} {u v}, IntegrableZ f circleZ →
    integralZ circleZ f = 0 → SoftZ u → SoftZ v →
    (∫ᶻ θ, f θ * rotB θ u v ∂circleZ).abs ≤
      3 * K.sqrt (∫ᶻ θ, (f θ).abs ^ 2 ∂circleZ) * knorm2 u * knorm2 v

  soft_band : ∀ [Zoom] {k u}, IntK k → SoftZ u → SoftZ (band k u)
  soft_hband : ∀ [Zoom] {k u}, IntK k → SoftZ u → SoftZ (hband k u)

  kip_band : ∀ [Zoom] {k u v}, IntK k → SoftZ u → SoftZ v →
    kip2 u (band k v) = ∫ᶻ θ, KC.phase (2 * k * θ) * rotB θ u v ∂circleZ
  kip_hband : ∀ [Zoom] {k u v}, IntK k → SoftZ u → SoftZ v →
    kip2 u (hband k v) = ∫ᶻ θ, wt θ • (KC.phase (2 * k * θ) * rotB θ u v) ∂circleZ
  adj_hband : ∀ [Zoom] {k u v}, IntK k → SoftZ u → SoftZ v →
    kip2 (hband k u) v = kip2 u (hband (-k) v)

  bound_band : ∀ [Zoom] {k u}, IntK k → SoftZ u →
    2 * |k| * knorm2 (band k u) ≤ knorm2 u
  bound_hband : ∀ [Zoom] {k u}, IntK k → 2 ≤ |k| → SoftZ u →
    |k| * knorm2 (hband k u) ≤ 2 * knorm2 u

  soft_H : ∀ [Zoom] {u}, SoftZ u → SoftZ (H u)
  kip_H : ∀ [Zoom] {u v}, SoftZ u → SoftZ v →
    kip2 u (H v) = ∫ᶻ θ, wt θ • rotB θ u v ∂circleZ
  adj_H : ∀ [Zoom] {u v}, SoftZ u → SoftZ v → kip2 (H u) v = kip2 u (H v)

class Spectral : Prop where
  tame : ∀ [Zoom], SchwartzCap Ultra.Budget.base 1 ground
  soft : ∀ [Zoom], SoftZ ground
  unit : ∀ [Zoom], kip2 ground ground = 1
  real : ∀ [Zoom] y, (ground y).im = 0
  radial : ∀ [Zoom] {x y}, pairZ x x = pairZ y y → ground x = ground y
  eigen : ∀ [Zoom], H ground = energy ground • ground
  bound : ∀ [Zoom], energy ground ≲ₖ 1
  gap : ∀ [Zoom] {v}, SoftZ v → kip2 ground v = 0 →
    (energy ground + 0.495) * knorm2 v ^ 2 ≤ energy v

  saving : ∀ [Zoom] {k : K}, IntK (k / 2) → 2 ≤ k →
    -(5/32) - (1/2) * (1 / (2*k*(k^2 - 1)) - (kip2 ground (hband k ground)).re) +
    (1/4) / 0.49 * (knorm2 (hband k ground)^2 + knorm2 (hband (-k) ground)^2)
      ≤ -(257/14112)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Hart.Point
