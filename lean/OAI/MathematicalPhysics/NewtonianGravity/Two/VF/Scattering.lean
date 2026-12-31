module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.ArmCutSpec
public import OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.PassagesSpec

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.VF
open Euler Filter
open scoped Topology

namespace Scattering

/--
Normal form at x for two hypersurfaces in four-space with its standard
two-form. Here f and g are defining functions (hypersurfaces given by
their zero sets). In centered local analytic coordinates `((a,b),(t,h))`:

* f = h, g = constant (nonzero) times (b − t²), in particular the
  hypersurfaces are transverse;
* on h = 0 the restricted form is `η da∧db`, with η analytic and nonvanishing.

Thus on the intersection, with parameters (a,t), the form is
`2t η da∧dt`: a simple zero. Characteristics of the first hypersurface
are t-lines, so projection to their quotient reads (a,t) ↦ (a,t²).
The description applies just as well to a common nonzero scaling of the
two-form, such as `sliceForm` on the cut.
-/
def Fold (f g : W → ℝ) (x : W) : Prop :=
  ∃ (φ : W → W) (c : ℝ) (η : W → ℝ),
    AnalyticAt ℝ φ 0 ∧ φ 0 = x ∧ Function.Bijective (fderiv ℝ φ 0) ∧
    c ≠ 0 ∧ AnalyticAt ℝ η 0 ∧
    ∀ᶠ z in 𝓝 0,
      f (φ z) = z.2.2 ∧
      g (φ z) = c * (z.1.2 - z.2.1 ^ 2) ∧
      η z ≠ 0 ∧
      (z.2.2 = 0 → ∀ v w : W, v.2.2 = 0 → w.2.2 = 0 →
        portForm 2 (fderiv ℝ φ z v) (fderiv ℝ φ z w) =
          η z * Symp.canon ℝ v.1 w.1)

section
variable (o : PFrame) (s : Side) (δ ρ j : ℝ) (x : W)

/-- Point at outward elapsed physical time t from x is represented on a cut
of radius r, still in a δ-neighborhood of the radial end in cut
coordinates, with yaw θ. -/
def Within (t r : ℝ) (z : W) (θ : ℝ) : Prop :=
  ‖z‖ < δ ∧ o.On r 0 j z ∧
  Hop o.m 0 (o.slice s ρ 0 (j, x)) (o.slice s r 0 (j, z)) (s.time t, θ)

/-- Staying near in cut variables as one moves outwards in physical time.
Used to describe the local stable (for past: unstable) set. -/
def Stays : Prop :=
  ∀ t ≥ 0, ∃ r z θ, Within o s δ ρ j x t r z θ

/-- Euler asymptotic. Radius stays at least ρ and goes to infinity, cut variables
converge to zero, yaw converges. In particular we have convergence in shape
and scaled velocity: see `PFrame.cut`, with w and p tending to zero, and
angular momentum in scaled units j/r tending to zero. -/
def HasEnd : Prop :=
  ∃ (r : ℝ → ℝ) (z : ℝ → W) (θ : ℝ → ℝ) (b : ℝ),
    (∀ t ≥ 0, ρ ≤ r t ∧ Within o s δ ρ j x t (r t) (z t) (θ t)) ∧
    Tendsto r atTop atTop ∧ Tendsto z atTop (𝓝 0) ∧ Tendsto θ atTop (𝓝 b)

structure OnBranch (d : ℝ) : Prop where
  on : o.On ρ 0 j x
  small : ‖x‖ < δ
  branch : d = 0 ↔ Stays o s δ ρ j x
  hasEnd : d = 0 → HasEnd o s δ ρ j x

end

/-- Parameters: labeled masses and angular momentum. -/
abbrev Param := Wedge × ℝ

/-- Analytic family witnessing persistent scattering folds. The functions
`eqn` define the two branches on the incoming cut. `point` is the analytic
choice on that section. -/
structure Family (p : Param) (δ ρ : ℝ) (side : Side) (point : Param → W)
    (bridge : Param × W → W) (fee : Param × W → Pair)
    (eqn : Side → Param × W → ℝ) : Prop where
  analytic_point : AnalyticAt ℝ point p
  analytic_state :
    AnalyticAt ℝ (fun q : Param => q.1.frame.cut .past ρ 0 q.2 (point q)) p
  analytic_bridge : AnalyticAt ℝ bridge (p, point p)
  analytic_fee : AnalyticAt ℝ fee (p, point p)
  analytic_eqn (s) : AnalyticAt ℝ (eqn s) (p, point p)
  local_branches : ∀ᶠ z in 𝓝 (p, point p),
    let o := z.1.1.frame
    let j := z.1.2
    OnBranch o .past δ ρ j z.2 (eqn .past z) ∧
    OnBranch o .future δ ρ j (bridge z) (eqn .future z) ∧
    Function.Bijective (fderiv ℝ (fun x => bridge (z.1, x)) z.2) ∧
    0 < (fee z).1 ∧
    Hop o.m 0 (o.slice .past ρ 0 (j, z.2))
      (o.slice .future ρ 0 (j, bridge z)) (fee z)
  fold : ∀ᶠ q in 𝓝 p, q.1.frame.Good ∧ 0 < q.2 ∧
    (∀ s, eqn s (q, point q) = 0) ∧
    Fold (fun x => eqn side (q, x)) (fun x => eqn side.flip (q, x)) (point q)

end Scattering

/-- Verified-fold conclusion. Use end patches of any sufficiently small
width δ, then any sufficiently late cuts (large ρ). -/
def ScatteringFold : Prop :=
  ∀ (m : Wedge) (j : ℝ), m.Ordered → 0 < j →
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ᶠ ρ in atTop,
      ∃ side point bridge fee eqn,
        Scattering.Family (m, j) δ ρ side point bridge fee eqn

/-!
## Auxiliary interface: local Euler hypersurfaces

At sufficiently late Euler cuts we have, near zero in cut coordinates,
local analytic defining functions for the corresponding end. We include joint
analyticity in the masses and scalar angular momentum. There is a fixed
neighborhood of zero (independent of cut radius) on which this description
works around every cut point.
-/

open Scattering

structure BranchAt (D : Param × W → ℝ) (s : Side) (δ ρ : ℝ) (z : Param × W) : Prop where
  analytic : AnalyticAt ℝ D z
  submersion : fderiv ℝ (fun x => D (z.1, x)) z.2 ≠ 0
  branch : OnBranch z.1.1.frame s δ ρ z.1.2 z.2 (D z)

def StableSpec : Prop :=
  ∀ (m : Wedge) (j : ℝ), m.Ordered → 0 < j →
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∃ ε > 0,
      ∀ᶠ ρ in atTop, ∀ (s : Side) (x : W), ‖x‖ < ε →
        ∃ D, ∀ᶠ z in 𝓝 ((m, j), x), BranchAt D s δ ρ z

end OAI.MathematicalPhysics.NewtonianGravity.Two.VF
