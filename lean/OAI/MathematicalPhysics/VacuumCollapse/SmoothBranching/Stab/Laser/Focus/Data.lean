module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManRadius
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JGrow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.WJ.QForm
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Scale

/-!
# Data near a focusing node

[V] K1.4, L4. One chart of the spoke (Eulerian). Inputs used to prove a
local wave parametrix estimate:

* `Packet` (W, context, params, state). The context gives the fixed base,
  node chart, and base phases. `Context.OK` for its hypotheses.
* `Test` (W, node, wave): local response to smooth inputs.

In particular `Packet` captures the leading pair of oscillatory waves, their
polarizations and transport identity, while frequency parity and conormal
bounds suffice for the fast remainder. It allows generation via a single fast
phase (blended away from the beams).

Throughout, “halo” means the points infinitely close to a given point.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Focus

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped Extensions.Matrix

open WJ Ultra
open Filter
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

/-! ### Basic notation -/

abbrev X := V 4

def radius (x : X) : ℝ := rad (sp x)

/-- + (`true`): incoming branch. -/
def sign (i : Bool) : ℝ := if i then 1 else -1

def cone (i : Bool) (x : X) : ℝ := x 0 + sign i * radius x

/-- Real form for the pair of first harmonics. -/
def wavelet {E : Type*} [Add E] [SMul ℝ E] (v : E × E) (θ : ℝ) : E :=
  Real.cos θ • v.1 + Real.sin θ • v.2

/-- Local magnification chart with independent spatial and temporal scales. -/
def zoom (s r : ℝ) (x v : X) : X := x + tx (s * v 0) (r • sp v)

def Halo (x : Hy X) := Near (𝓝 0) x

/-! ### Base -/

variable {P I : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [Fintype I]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Fixed data: equation (including parameters), base, and node chart. -/
structure Context (P I : Type) [Fintype I] where
  F : QForm P I
  baseY : X → P
  baseU : X → I → ℝ
  /-- Local to Eulerian coordinates. -/
  χ : X → X
  κ : X → X
  /-- Pair of base phases, as functions in Eulerian coordinates. -/
  ψ : Bool → X → ℝ

namespace Context

variable (C : Context P I)

def node : X := C.χ 0

def base (z : X) : P × (I → ℝ) := (C.baseY z, C.baseU z)

def lin (y : X → P) (u : X → I → ℝ) (z : X) : LC I ℝ :=
  (C.F.form 1).lin (y z, j2 u z)

def baseLC := C.lin C.baseY C.baseU

/-- Assumptions on the fixed base and local coordinates.
The base phases in local coordinates are t ± r + O(r²), with conormal
estimates. Only the axis value of the base principal matrix is normalized. -/
structure OK : Prop where
  sm : ∀ᶠ u in 𝓝 (C.base C.node), C.F.Smooth u ∧ (C.F.a u).IsSymm
  base_sm : ∀ᶠ z in 𝓝 C.node, ContDiffAt ℝ ∞ C.base z
  local_chart : ∀ᶠ x in 𝓝 0, ContDiffAt ℝ ∞ C.χ x ∧ C.κ (C.χ x) = x
  euler_chart : ∀ᶠ z in 𝓝 C.node, ContDiffAt ℝ ∞ C.κ z ∧ C.χ (C.κ z) = z
  time : ∀ᶠ t in 𝓝 (0 : ℝ), ∃ τ : ℝ, 0 < τ ∧ jacmat C.χ (tx t 0) 0 = tx τ 0
  axis : ∀ᶠ t in 𝓝 (0 : ℝ),
    let z := C.χ (tx t 0)
    let J := jacmat C.κ z
    ∃ c : ℝ, 0 < c ∧ J * C.F.a (C.base z) * Jᵀ = c • eta 4
  cone : ∀ (x : Hy X), Halo x → Ev (0 < radius x) → ∀ i,
    SmoothJetAt Budget.base (radius x ^ 2)
      ((fun w => C.ψ i (C.χ w) - cone i w) ∘ zoom 1 (radius x) x) 0

/-- Conditions for collinear interaction, on the base.
For each harmonic value the principal variation vanishes on `q`; the quadratic
interaction is independent of the angle. -/
def Collinear (z : X) (q : X) (A : (I → ℝ) × (I → ℝ)) : Prop :=
  let H := wavelet A
  let d θ := modGrad q (H θ)
  let rhs θ := C.F.q (C.base z) (d θ) (d θ)
  ∀ θ, symb (fderiv ℝ C.F.a (C.base z) (0, H θ)) q = 0 ∧ rhs θ = rhs 0

def radE (z : X) : ℝ := radius (C.κ z)

def coneWave (A : X → (I → ℝ) × (I → ℝ)) (θ : ℝ) (z : X) : I → ℝ :=
  (C.radE z)⁻¹ • wavelet (A z) θ

end Context

/-! ### Fast profiles -/

/-- Fields are functions of Eulerian coordinates; the fast parts depend on
an additional real periodic variable of period 2π. -/
structure Profiles (I : Type) where
  mean : X → I → ℝ
  phase : X → ℝ
  odd : X × ℝ → I → ℝ
  even : X × ℝ → I → ℝ
  φ : Bool → X → ℝ
  A : Bool → X → (I → ℝ) × (I → ℝ)
  trace : Bool → ℝ × V 3 → (I → ℝ) × (I → ℝ)

/-- Near the core `p ∼ 1`; outside `p ∼ 1/(Kr)`. -/
def ratios (K : ℝ) (x : X) : ℝ := (K * (K⁻¹ + radius x))⁻¹

namespace Profiles

variable (W : Scale) (C : Context P I)
variable (y : Hy (X → P)) (u : Hy (X → I → ℝ)) (d : Hy (Profiles I))

/-- Bounds for Eulerian fields pulled back to the local chart and rescaled
in the spatial argument. The base point `x` is in local coordinates. -/
abbrev Conorm (x : Hy X) (A : Hy ℝ) (f : Hy (X → E)) : Prop :=
  SmoothJetAt W.sub A (fun v => f (C.χ (zoom 1 (W.K⁻¹ + radius x) x v))) 0

def ConormWF (x : Hy X) (A : Hy ℝ) (f : Hy (X × ℝ → E)) : Prop :=
  ∀ θ : Hy ℝ, SmoothJetAt W.sub A (fun v : X × ℝ =>
    f (C.χ (zoom 1 (W.K⁻¹ + radius x) x v.1), v.2)) (0, θ)

def Exterior (x : Hy X) : Prop := Ev (Real.log W.K < W.K * radius x)

variable (x : Hy X)

/-- At each exterior point, either match one branch exactly and not use the
other one, or have no leading term and rapid amplitudes. This is a convenient
way to encode the disjoint angular caps. -/
def Branch : Prop :=
  (∃ i : Bool,
    Ev (d.phase =ᶠ[𝓝 (C.χ x)] d.φ i ∧ d.A (!i) =ᶠ[𝓝 (C.χ x)] 0) ∧
    ConormWF W C x (W.a * ratios W.K x * (ratios W.K x + W.a ^ 2))
      (fun q => d.odd q - (W.a / W.K) • C.coneWave (d.A i) q.2 q.1)) ∨
  (Ev (∀ i, d.A i =ᶠ[𝓝 (C.χ x)] 0) ∧
   ∀ n : ℕ,
     ConormWF W C x (W.a * ratios W.K x ^ n) d.odd ∧
     ConormWF W C x (W.a ^ 2 * ratios W.K x ^ n) d.even)

structure Outer : Prop where
  phase : ∀ i, Conorm W C x (W.a ^ 2 * radius x) (fun z => d.φ i z - C.ψ i z)
  eik : ∀ i, Conorm W C x (W.a ^ 2 * ratios W.K x)
    (fun z => symb (C.F.a (y z, d.mean z)) (grad (d.φ i) z))
  amplitude : ∀ i, Conorm W C x 1 (d.A i)
  axis : ∀ i, ‖d.A i (C.χ x) - d.trace i (x 0, dir (sp x))‖ ≲[W.sub] radius x
  transport : Ev (
    let z := C.χ x
    ∀ i θ, (C.baseLC z).transport (jCov (C.ψ i) z) (j1 (C.coneWave (d.A i) θ) z) = 0)
  collinear : Ev (
    let z := C.χ x
    ∀ i, C.Collinear z (grad (C.ψ i) z) (d.A i z))
  branch : Branch W C d x

/-- Estimates and identities at a point (in local coordinates). -/
structure GoodAt : Prop where
  state : Ev (
    let z := C.χ x
    u z = d.mean z + d.odd (z, W.K * d.phase z) + d.even (z, W.K * d.phase z))
  param : Conorm W C x (W.a ^ 2) (fun z => y z - C.baseY z)
  mean : Conorm W C x (W.a ^ 2) (fun z => d.mean z - C.baseU z)
  phase : Conorm W C x (W.K⁻¹ + radius x) (fun z => d.phase z - C.κ z 0)
  odd : ConormWF W C x (W.a * ratios W.K x) d.odd
  even : ConormWF W C x (W.a ^ 2 * ratios W.K x * (ratios W.K x + W.a ^ 2)) d.even
  parity : Ev (
    let z := C.χ x
    ∀ θ, d.odd (z, θ + Real.pi) = -d.odd (z, θ) ∧ d.even (z, θ + Real.pi) = d.even (z, θ))
  trace : ∀ i (n : Hy (V 3)), Ev (rad n = 1) → SmoothJetAt W.sub 1 (d.trace i) (x 0, n)
  matching : Ev (∀ n, rad n = 1 → d.trace true (x 0, n) = -d.trace false (x 0, -n))
  outer : Exterior W x → Outer W C y d x

end Profiles

def Packet (W : Scale) (C : Context P I) (y : Hy (X → P)) (u : Hy (X → I → ℝ)) : Prop :=
  ∃ d : Hy (Profiles I), ∀ x : Hy X, Halo x → Profiles.GoodAt W C y u d x

/-- Local smooth test. A pointwise bounded residual is already enough since
the target spacetime L² estimates are on infinitesimal cylinders. -/
def Test (W : Scale) (p : X) (L : Hy (X → LC I ℝ)) : Prop :=
  ∀ (τ : Hy ℝ), Near (𝓝 (p 0)) τ →
  ∀ (f : Hy (X → I → ℝ)), Ev (ContDiff ℝ ∞ f ∧ HasCompactSupport f) →
    (∀ z : Hy X, AllJetAt W.sub 1 f z) →
    (∀ z : Hy X, Ev (z ∈ tsupport f) → Near (𝓝 p) z) →
    Ev (∀ z : X, z 0 ≤ τ → f z = 0) →
    ∃ w : Hy (X → I → ℝ), ∀ z : Hy X, Near (𝓝 p) z →
      Ev (ContDiffAt ℝ 2 w z ∧ (z 0 ≤ τ → w z = 0)) ∧
      ‖w z‖ ≲[W.poly] 1 ∧ ‖(L z).resid (j2 w z) - f z‖ ≲ 1

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Focus
