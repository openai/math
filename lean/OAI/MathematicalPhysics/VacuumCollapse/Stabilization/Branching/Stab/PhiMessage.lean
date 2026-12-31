module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabPhiCloth
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cx
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab

open scoped Names

open_stabilization_methods

/-!
# Tame estimates and low-order Taylor formula for period fitting

See `Phi.Cloth`, `Phi.Entry`. Uniform estimates for the reset-modified
wave operator, and the approximation of the nonlinear message by the
linear echo in a smoothing gauge. See Hg2, Hg6 and Hf4.3.

`MessageAPI` contains:
* message bound: the right side of the period equation is more regular
  than a trial field would suggest;
* boot: a wave with good source is rich;
* other push bounds, for differentiating/adapting solutions.

`TaylorAPI` packages results for rendering, including a first-order
expansion about a solution. Here it suffices to have a reference at
limited regularity, and there's no requirement that the reference
have a high-order decomposition.

We usually use the two levels for trial fields as follows:
* for the nonlinear message at either level, we estimate it in the
  corresponding Good gauge;
* for the linear echo, we can vary at the lower level if the base
  point has the upper level;
* at a more regular base point, we can vary at either level.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching

open SmoothBranching.Ultra Set Branching.EAlg SmoothBranching.EAlg

open scoped SmoothBranching.FastInstances

local notation "Field" => Ground (Ten ℝ)

variable {θ : Turf}

namespace Phi

def Level (θ : Turf) (k : ℕ) : Prop := k = θ.xlo ∨ k = θ.xhi

/-- For booting Rich take a slightly stronger gauge in space. -/
abbrev Plus (θ : Turf) (k : ℕ) (T : Set ℝ) : Gauge Field :=
  Ground.WS ((k : ℝ) + θ.cash / 4) (θ.xt + 1) T

end Phi

open Phi

class MessageAPI : Prop where
  send_message {θ : Turf} {b : Budget} {B : Hy Box} {p : Hy Props} {d : ℕ}
    {τ : HC (Take θ)} :
    PulseBoard b B p d τ →
    τ.message p ≲g[b, (Good θ θ.xhi univ).box B] 1
  boot {θ : Turf} {b : Budget} {B : Hy Box} {p : Hy Props} {d : ℕ}
    {τ : HC (Take θ)} {k : ℕ} {u f : HC Field} {r : Hy ℝ} :
    PulseBoard b B p d τ →
    Level θ k →
    Ev (B.At (u.Class 2 univ ∧ Ha.shopI.FitsOn univ u)) →
    Ev (B.At (∀ t, EqOn (τ.push p u t) (f t) Ha.shopI.out)) →
    u ≲g[b, (Ground.Wave (mins θ k) univ).box B] r →
    f ≲g[b, (Good θ k univ).box B] r →
    u ≲g[b, (Plus θ k univ).box B] r
  push_low {θ : Turf} {b : Budget} {B : Hy Box} {p : Hy Props} {d : ℕ}
    {τ : HC (Take θ)} {v : HC Field} {r : Hy ℝ} :
    PulseBoard b B p d τ →
    v ≲g[b, (Low θ θ.xlo univ).box B] r →
    τ.push p v ≲g[b, (Ground.Iso (θ.xt / 100) univ).box B] r
  push_high {θ : Turf} {b : Budget} {B : Hy Box} {p : Hy Props} {d : ℕ}
    {τ : HC (Take θ)} {v : HC Field} {r : Hy ℝ} :
    PulseBoard b B p d τ → 2 * θ.S ≤ d →
    τ.u ≲g[b, (Ground.Iso θ.sound univ).box B] 1 →
    Ev (B.At (v.Per univ)) →
    v ≲g[b, (Ground.Iso (θ.S + θ.B) univ).box B] r →
    τ.push p v ≲g[b, (Ground.WS ((θ.S : ℝ) + 500) 0 univ).box B] r ∧
    τ.push p v ≲g[b, (Ground.Iso (θ.pct 98) univ).box B] r
  echo {θ : Turf} {b : Budget} {B : Hy Box} {p : Hy Props} {d : ℕ}
    {τ : HC (Take θ)} {v : HC Field} {r : Hy ℝ} {k : ℕ} :
    PulseBoard b B p d τ →
    Level θ k →
    τ.u ≲g[b, (Low θ (k + 4 * θ.cash) univ).box B] 1 →
    v ≲g[b, (Low θ k univ).box B] r →
    τ.echo p v ≲g[b, (Good θ k univ).box B] r

namespace Phi

variable [Cusp.Engine]

/-- Licensed trial at the first level. -/
structure Trial (p : Props) (τ : Take θ) : Prop where
  live : τ.Live (θ.pct 90)
  check : Check p τ
  low : (Low θ θ.xlo univ).mem τ.u

structure Original (p : Props) (τ : Take θ) : Prop where
  live : τ.Live (θ.pct 90)
  check : Check p τ
  iso : (Ground.Iso (θ.pct 90) univ).mem τ.u

/-- For variation and Taylor estimates in the rendering regime. -/
structure Variant (p : Props) (τ : Take θ) (σ : Hy (Take θ)) : Prop where
  live : Ev (σ.Live (θ.pct 90))
  check : ∃ C : ℝ, Ev (CheckB p σ C)
  fixed : Ev (σ.P = τ.P ∧ σ.cut = τ.cut ∧ σ.damp = τ.damp ∧ σ.k = τ.k)
  setup : Ha.Setup.Approx (θ.pct 90) τ.setup σ.setup
  low : σ.u - τ.u ≺₀g[Low θ θ.xhi univ] 1

/-- On sufficiently regular trial fields `message` and `echo` read the
true residuals after subtraction from the reset operator. -/
structure Correct (p : Props) (τ : Take θ) : Prop where
  message (t : ℝ) :
    EqOn (τ.message p t) ((τ.push p τ.u - τ.F) t) Ha.ki
  send {v : Field} (h : (Low θ θ.xlo univ).mem v) (t : ℝ) :
    EqOn (τ.send p v t) (τ.push p v t) Ha.ki
  echo {v : Field} (h : (Low θ θ.xlo univ).mem v) (t : ℝ) :
    EqOn (τ.echo p v t) ((τ.push p v - τ.dF v) t) Ha.ki
  push_per {v : Field} (h : (Low θ θ.xlo univ).mem v) :
    (τ.push p v).Per univ
  push_smooth {v : Field} (h : (Low θ θ.xlo univ).mem v) :
    (τ.push p v).Class 2 univ
  push_shift {v : Field} (h : (Low θ θ.xlo univ).mem v) (t : ℝ) :
    τ.push p (fun a => v (a + τ.P)) t = τ.push p v (t + τ.P)
  message_periodic : Function.Periodic (τ.message p) τ.P
  message_out (t : ℝ) :
    EqOn (τ.message p t) ((τ.push p τ.u - τ.cF p) t) Ha.shopI.out
  echo_out {v : Field} (h : (Low θ θ.xlo univ).mem v) (t : ℝ) :
    EqOn (τ.echo p v t) ((τ.push p v - τ.clinF p true v) t) Ha.shopI.out
  send_canon {v : Field} (h : (Low θ θ.xlo univ).mem v) :
    Canon (τ.send p v)
  echo_canon {v : Field} (h : (Low θ θ.xlo univ).mem v) :
    Canon (τ.echo p v)
  twist {z : ℂ} {v : Cx Field} (h : (Low θ θ.xlo univ).cx.mem v)
    (hz : v.Twist τ.P z) :
    (Cx.map (τ.send p) v).Twist τ.P z ∧ (Cx.map (τ.echo p) v).Twist τ.P z

end Phi

class TaylorAPI [Cusp.Engine] : Prop where
  correct {θ : Turf} {p : Props} {τ : Take θ} :
    Trial p τ → Correct p τ
  send_good {θ : Turf} {p : Props} {τ : Take θ} {v : Field} :
    Trial p τ → v.Per univ → (Ground.Iso (θ.pct 72) univ).mem v →
    (Good θ θ.xhi univ).mem (τ.send p v)
  echo_good {θ : Turf} {p : Props} {τ : Take θ} {k : ℕ} :
    Original p τ → Level θ k →
    ∃ C, ∀ (v : Field) (r : ℝ), Low θ k univ v r →
      Good θ k univ (τ.echo p v) (C * r)
  echo_iso {θ : Turf} {p : Props} {τ : Take θ} {v : Field} :
    Original p τ → v.Per univ → (Ground.Iso (θ.pct 90) univ).mem v →
    (Ground.Iso (θ.pct 88) univ).mem (τ.echo p v)
  near_send {θ : Turf} {p : Props} {τ : Take θ} {σ : Hy (Take θ)}
    {v : Field} {w : Hy Field} {T : Set ℝ} :
    Original p τ → Variant p τ σ →
    (T = univ ∨ ∃ n : ℕ, 0 < n ∧ T = Icc 0 (n * τ.P)) →
    v.Per univ → (Ground.Iso (θ.pct 72) univ).mem v →
    Ev (w.Per univ ∧ (Ground.Iso (θ.pct 72) univ).mem w) →
    w - v ≺₀g[Ground.Iso (θ.pct 72) T] 1 →
    σ.send p w - τ.send p v ≺₀g[Good θ θ.xhi T] 1
  near_echo {θ : Turf} {p : Props} {τ : Take θ} {σ : Hy (Take θ)}
    {v : Field} {w : Hy Field} {T : Set ℝ} :
    Original p τ → Variant p τ σ →
    (T = univ ∨ ∃ n : ℕ, 0 < n ∧ T = Icc 0 (n * τ.P)) →
    (Low θ θ.xlo univ).mem v →
    Ev ((Low θ θ.xlo univ).mem w) →
    w - v ≺₀g[Low θ θ.xlo T] 1 →
    σ.echo p w - τ.echo p v ≺₀g[Good θ θ.xlo T] 1
  taylor {θ : Turf} {p : Props} {τ : Take θ} {σ : Hy (Take θ)} {δ : Hy ℝ} :
    Original p τ → Variant p τ σ →
    (∀ t, EqOn (τ.F t) 0 Ha.ki) →
    Ev (0 < δ) → δ ≺₀ 1 →
    σ.setup.wires - τ.setup.wires ≺₀g[Ha.Setup.iso (θ.pct 90)] δ →
    σ.u - τ.u ≲g[Low θ θ.xhi univ] δ →
    σ.message p - σ.send p τ.u - τ.echo p (σ.u - τ.u) ≺₀g[Good θ θ.xhi univ] δ

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab
