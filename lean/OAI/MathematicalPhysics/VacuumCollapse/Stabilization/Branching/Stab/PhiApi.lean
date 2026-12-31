module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.PhiMessage
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Phi.Stack
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab

/-!
# The period-fitting map

See Hc4–5, Hg2, and Hf4 (where we vary the construction of the period
map, closer to Hg2).
We perform the fitting on the entire time line and in Eulerian coordinates.
Cusp matching for the field itself, not just the initial state, is used to
select a solution of the reset-modified equation. See `Phi.Cloth` and
`Phi.Message`. This also treats small-force problems.

`phi` is the period-fitting map. Besides its equation, we give uniform
cube estimates showing a regularity gain over the trial fields.
No global solvability statement for arbitrary data is required. For
example, the estimates of the map are formulated for licensed trials;
corrections (including any return to a calibrated locus) should be
made so that all trials in question are licensed.

`Basic` matters here even for a single trial: with rough settings one may
not be able to subtract and leave a remainder as high as the crown.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching

open SmoothBranching.Ultra Set Branching.EAlg SmoothBranching.EAlg

open scoped SmoothBranching.FastInstances SmoothBranching.Weyl.Fast

local notation "Field" => Ground (Ten ℝ)

namespace Phi

variable [Cusp.Engine] {θ : Turf}

def boost (θ : Turf) := θ.S + 6700 * θ.B

/-- Allowed force. -/
structure Charge (θ : Turf) (P : ℝ) (f : Field) : Prop where
  periodic : Function.Periodic f P
  per : f.Per univ
  boost : (Ground.Iso (Phi.boost θ) univ).mem f

/-- `Trial` with smooth settings and suitable tape. -/
structure Admits (p : Props) (τ : Take θ) : Prop where
  basic : τ.Basic
  check : Check p τ
  low : (Low θ θ.xlo univ).mem τ.u

theorem Admits.trial {p : Props} {τ : Take θ} (h : Admits p τ) :
    Trial p τ :=
  ⟨h.basic.toLive.of_le le_top, h.check, h.low⟩

/-- Fitting a source and a cusp model. -/
structure Landed (p : Props) (τ : Take θ) (k : ℕ) (f S w : Field) : Prop where
  smooth : w.Class 2 univ
  canon : Canon w
  wave : (Ground.Wave (mins θ k) univ).mem w
  plus : (Plus θ k univ).mem w
  crown : (Ground.Wave θ.crown univ).mem (w - S)
  fit (t : ℝ) : EqOn (τ.push p w t) (f t) Ha.ki

def phi (p : Props) (τ : Take θ) (f : Field) : Field :=
  Classical.epsilon (Landed p τ θ.xhi (τ.message p + f) τ.cusp)

structure Reception (p : Props) (τ : Take θ) (f w : Field) :
    Prop extends Landed p τ θ.xhi (τ.message p + f) τ.cusp w where
  periodic : Function.Periodic w τ.P
  eqn (t : ℝ) : EqOn (τ.push p w t) ((τ.push p τ.u - τ.F + f) t) Ha.ki

structure Charged (b : Budget) (B : Hy Box) (τ : HC (Take θ))
    (f : HC Field) : Prop where
  good : Ev (B.At (Charge θ τ.P f))
  size : f ≲g[b, (Ground.Iso (boost θ) univ).box B] 1

end Phi

open Phi

class PhiAPI [Cusp.Engine] : Prop where
  value {θ : Turf} {p : Props} {τ : Take θ} {f : Field} :
    Admits p τ → Charge θ τ.P f → Reception p τ f (phi p τ f)
  unique {θ : Turf} {p : Props} {τ : Take θ} {f w : Field} :
    Admits p τ → Charge θ τ.P f →
    Landed p τ θ.xhi (τ.message p + f) τ.cusp w → w = phi p τ f
  fixed {θ : Turf} {p : Props} {τ : Take θ} {f : Field} :
    Admits p τ → Charge θ τ.P f → (phi p τ f = τ.u ↔ τ.Playing f)
  golden {θ : Turf} {p : Props} {τ : Take θ} :
    Check p τ → τ.On → τ.Golden
  box {θ : Turf} {b : Budget} {B : Hy Box} {p : Hy Props}
    {τ : HC (Take θ)} {f : HC Field} :
    Stack b B p τ → Charged b B τ f →
    phi p τ f ≲g[b, (Plus θ θ.xhi univ).box B] 1 ∧
    phi p τ f - τ.cusp ≲g[b, (Ground.Wave θ.crown univ).box B] 1
  box_light {θ : Turf} {b : Budget} {B : Hy Box} {p : Hy Props}
    {τ : HC (Take θ)} {f : HC Field} :
    Stack b B p τ → Charged b B τ f → Ev (B.dim ≤ 16) →
    Ev (B.At (τ.Playing f)) →
    τ.image ≲g[b, (Take.brightness θ).box B] 1
  box_high {θ : Turf} {b : Budget} {B : Hy Box} {p : Hy Props}
    {τ : HC (Take θ)} :
    Stack b B p τ → Ev (B.At τ.On) →
    τ.rem ≲g[b, (Ground.Wave ((θ.S : ℝ) + 80000 * θ.B) univ).box B] 1
  continuity {θ : Turf} {p : Props} {τ : Take θ} {σ : Hy (Take θ)} {C : ℝ} :
    Admits p τ → Neighbor τ σ →
    Ev (CheckB p σ C) → Ev (σ.tape = τ.tape) → σ.k⁻¹ - τ.k⁻¹ ≺₀ 1 →
    phi p σ 0 - phi p τ 0 ≺₀g[Plus θ θ.xhi univ] 1

/-- Reset solver also for sources not coming from the nonlinear period
map itself. Here it's enough to formulate the estimate for single
vertices at a fixed base. -/
class LiftAPI [Cusp.Engine] : Prop where
  unique {θ : Turf} {p : Props} {τ : Take θ} {w : Field} :
    Admits p τ → Canon w → (Low θ θ.xlo univ).mem w →
    (Ground.Wave ((θ.S : ℝ) + 50) univ).mem w →
    (∀ t, EqOn (τ.push p w t) 0 Ha.ki) → w = 0
  shift {θ : Turf} {p : Props} {τ : Take θ} {k : ℕ} {f S w : Field} :
    Admits p τ → Level θ k → Landed p τ k f S w →
    Landed p τ k (fun t => f (t + τ.P)) (fun t => S (t + τ.P)) (fun t => w (t + τ.P))
  lands {θ : Turf} {p : Props} {τ : Take θ} {k : ℕ}
    {f S v g : Hy Field} {r : Hy ℝ} :
    Admits p τ → Level θ k →
    f ≲g[Good θ k univ] r →
    Ev (S.Class 2 univ ∧ Canon S) →
    S ≲g[Ground.Wave (mins θ k) univ] r →
    v ≲g[Ground.Wave 20 univ] r →
    Ev (∀ t, EqOn ((τ.push p v - g) t) (f t) Ha.shopI.out) →
    (τ.mach p).op (v - S) - g ≲g[Ha.shopI.force ((θ.crown : ℝ) + 20) univ] r →
    ∃ w : Hy Field, Ev (Landed p τ k f S w) ∧ w ≲g[Plus θ k univ] r

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab
