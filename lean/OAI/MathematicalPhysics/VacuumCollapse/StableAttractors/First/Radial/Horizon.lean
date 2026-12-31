module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Radial.Turn
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price

/-!
# Unified horizon solver

We use a single chart x∈ℝ through a horizon,
with the horizon at x=0 and q having the sign of x. The same solver
is used for both horizons, starting at x=−1 or at x=1 respectively.
Past the turns, we can use this formulation through the entire region
between the horizons (switching orientation before the second one).

Key device:
```
q = sign(x) h exp(−k w + R),  w = ρ (|x|−1/|x|),
dR = w dk,                     dy = q dw.
```
Here `−k` lies in `(ν,3κ)` near the horizon; `ρ=1/ν`. Use regularized
versions for all singular formulas; in fact everything is smooth
through the horizon in this variable.

At fixed squared energy m there are two wings of the gas, plus and
tail. We use intensities W on the plus wing and W exp(−w) on the
tail wing. Both evolve by regular scalar ODEs. For the tail it's
important we can take two data, left and right: W exp(−w) needn't
match across x=0. Thus besides the gas input at the starting state,
one tail datum is **free**, enabling the second shot. W matches
(it vanishes on the tail at the horizon), as do its quotients by
many powers of z.

* `glue`: essential smooth factor.
* `Horizon.st`, `rhs`: regularized states and evolution.
* Regularity, operator and past-dependence checks for Volterra.
* Exact formulas and evolution where `Active`, through `Valid.evol`.
* `Horizon.solve`: initialize from a family of states, and solve.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Radial

set_option autoImplicit false
open scoped Accelerate FastAdditive
@[expose] public section
noncomputable section

open scoped Est Price

open Set Filter Real
open scoped Topology

/-! ## Sampling paths -/

section
variable {P : Type} [TopologicalSpace P]

lemma continuous_sample {f : P → ℝ → ℝ} {n : ℕ∞} {x : P → ℝ}
    (hf : ∀ p y, Joint n f p y) (hx : Continuous x) :
    Continuous (fun p => f p (x p)) :=
  continuous_iff_continuousAt.mpr fun p =>
    (hf p (x p)).continuousAt.comp_of_eq (continuousAt_id.prodMk hx.continuousAt) rfl

@[elab_without_expected_type] lemma continuous_slice {f : P → ℝ → ℝ} {n : ℕ∞} {p : P}
    (hf : ∀ y, Joint n f p y) :
    Continuous (f p) :=
  continuous_iff_continuousAt.mpr fun y => (hf y).contDiffAt.continuousAt

end

/-! ## Exponential factor -/

section
open Volterra
variable {T V : Type} [TopologicalSpace T] [MetricSpace V]

/-- Smooth extension of x⁻⁴ exp(a(x−x⁻¹)), for positive x and a ≥ 1,
or for x ≥ 1/2. Idea: replace a by soften(a) in the singular part;
add the defect back using a smooth reciprocal exact for x ≥ 1/2. -/
def glue (a x : ℝ) : ℝ :=
  (recip a)^4 *
  (((x * recip a)⁻¹)^4 * expNegInvGlue (x * recip a)) *
  exp (a*x - (a - soften a) * 2 * recip (2*x))

lemma smooth_glue {n : ℕ∞} :
    ContDiff ℝ n (fun p : ℝ × ℝ => glue p.1 p.2) := by
  have h := expNegInvGlue.contDiff_polynomial_eval_inv_mul (n := n) (Polynomial.X ^ 4)
  simp only [Polynomial.eval_pow, Polynomial.eval_X] at h
  have r := smooth_recip (n := n)
  have := smooth_soften (n := n)
  unfold glue
  refine (ContDiff.mul ?_ (h.comp ?_)).mul ?_
  all_goals fun_prop

@[est] lemma joint_glue
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a x : T → E → ℝ} {t : T} {p : E} {n : ℕ∞}
    (ha : Joint n a t p) (hx : Joint n x t p) :
    Joint n (fun t y => glue (a t y) (x t y)) t p :=
  (ha.prodMk hx).post' smooth_glue

@[est] lemma good_glue {a x : C(ℝ, V) → T → ℝ}
    (ha : Good a) (hx : Good x) :
    Good (fun v t => glue (a v t) (x v t)) :=
  (ha.pair hx).smooth smooth_glue

lemma glue_pos (a) {x} (hx : 0 < x) : 0 < glue a x := by
  unfold glue
  have hr := recip_pos a
  have := expNegInvGlue.pos_of_pos (mul_pos hx hr)
  positivity

lemma glue_zero (a) {x} (hx : x ≤ 0) : glue a x = 0 := by
  unfold glue
  rw [expNegInvGlue.zero_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hx (recip_pos a).le),
    mul_zero, mul_zero, zero_mul]

lemma glue_eq {a x} (hx : 0 < x) (ha : 1 ≤ a ∨ 1/2 ≤ x) :
    x^4 * glue a x = exp (a*(x-x⁻¹)) := by
  unfold glue
  rw [expNegInvGlue, ite_eq_right (not_le.mpr (mul_pos hx (recip_pos a)))]
  have p : x^4 * (recip a)^4 * ((x * recip a)⁻¹)^4 = 1 := by
    rw [← mul_pow, ← mul_pow, mul_inv_cancel₀ (mul_pos hx (recip_pos a)).ne', one_pow]
  simp only [← mul_assoc]
  rw [p, one_mul, ← exp_add]
  congr 1
  have : (x * recip a)⁻¹ = soften a * x⁻¹ := by
    rw [mul_inv_rev, recip, inv_inv]
  rw [this]
  rcases ha with h | h
  · rw [soften_eq h]
    price only
  · rw [recip_eq (by price only [h])]
    price only

end

/-! ## The solver and its singularity-resolving factors -/

namespace Target

def ρ (t : Target) := t.ν⁻¹

lemma continuous_ρ : Continuous ρ := continuous_ν.inv₀ fun t => t.ν_pos.ne'

lemma ρ_large (t : Target) : 1 < t.ρ := by unfold ρ; price only [t.bounds]

lemma scales (t : Target) : t.ρ*t.ν = 1 ∧ t.h*t.ρ^4 = 1 := by
  have h : t.ρ*t.ν = 1 := inv_mul_cancel₀ t.ν_pos.ne'
  exact ⟨h, by rw [Target.h, mul_comm, ← mul_pow, h, one_pow]⟩

/-- Smallness of the target for working to depth n (division of W by zⁿ). -/
def Thin (t : Target) (n : ℕ) := 4*(n:ℝ)*t.κ ≤ 1

lemma Thin.lower {t : Target} {m n} (h : t.Thin n) (le : m ≤ n) : t.Thin m := by
  unfold Thin at *
  price only [h, t.κ_pos, Nat.cast_le (α := ℝ) |>.mpr le]

lemma thin_one (t : Target) : t.Thin 1 := by
  rw [Thin, Nat.cast_one]; price only [t.bounds]

lemma thin_zero (t : Target) : t.Thin 0 := t.thin_one.lower (Nat.zero_le _)

end Target

inductive Flank
  | left
  | right
  deriving DecidableEq

namespace Flank

def sign : Flank → ℝ
  | left => -1
  | right => 1

lemma signs (c : Flank) : c.sign = -1 ∨ c.sign = 1 := by cases c; exact .inl rfl; exact .inr rfl

lemma split (x : ℝ) : ∃ c : Flank, 0 ≤ c.sign*x := by
  rcases le_total x 0 with h | h
  · exact ⟨.left, by rw [sign]; price⟩
  · exact ⟨.right, by rw [sign]; price⟩

lemma abs {c : Flank} {x} (h : 0 ≤ c.sign*x) : |x| = c.sign*x := by price only [h, c.signs]

end Flank

/-- Gas data: one curve on the plus wing; for tail, a curve on each side. -/
inductive Wing
  | plus
  | tail (c : Flank)

def Wing.sign : Wing → ℝ
  | plus => 1
  | tail _ => -1

abbrev HorizonPath := C(ℝ, ℝ × ℝ × ℝ)

/-- Input data together with raw solution path.
`a` is the starting value of x for this piece, −1 or 1.
Path components are l, k, R before saturation. -/
structure Horizon where
  t : Target
  a : ℝ
  gas : Wing → ℝ → ℝ
  path : HorizonPath

namespace Horizon

open Volterra

variable (r : Horizon)

def reset (v : HorizonPath) : Horizon := { r with path := v }

/-! ### Metric part -/

def cap (x : ℝ) := 1000 * r.t.ρ^4 * (1+x^2)
def l (x : ℝ) := sat (r.cap x) (r.path x).1
def k (x : ℝ) := sat (r.cap x) (r.path x).2.1
def R (x : ℝ) := sat (r.cap x) (r.path x).2.2

def scale (c : Flank) (x : ℝ) :=
  r.t.h * glue (-r.k x * r.t.ρ) (c.sign*x) * exp (r.R x)

-- odd/even here refer to the combinations, not to parity in x.

def oddScale (x : ℝ) := r.scale .right x - r.scale .left x
def evenScale (x : ℝ) := r.scale .right x + r.scale .left x

-- Under exact evolution, speed = dy/dx. Always rSpeed = w * speed.

def q (x : ℝ) := x^4 * r.oddScale x
def speed (x : ℝ) := x^2 * (1+x^2) * r.t.ρ * r.evenScale x
def rSpeed (x : ℝ) := x * (x^4-1) * r.t.ρ^2 * r.oddScale x

def w (x : ℝ) := (|x| - |x|⁻¹)*r.t.ρ

/-! ### Gas part -/

def d (x m : ℝ) := sqr (m + 2*r.q x)
def coef (x m : ℝ) := recip (r.d x m * (sqr m + r.d x m))

def rate (i : Wing) (m x : ℝ) :=
  r.speed x * (i.sign * r.coef x m - r.l x)

/-- Regular packets at fixed squared energy m, with rate as for W
(plus) and W exp(−w) (tail). For tail `i = .tail c`, this is used
on the side c but still computed from a datum at `r.a`. -/
def packet (i : Wing) (m x : ℝ) :=
  r.gas i m * exp (∫ y in r.a..x, r.rate i m y)

/-- Regularized exp(w) / qⁿ on side c, zero on the other side. -/
def H (n : ℕ) (c : Flank) (x : ℝ) :=
  x^4 * glue ((1 + n*r.k x) * r.t.ρ) (c.sign*x) *
    (exp (-r.R x) * c.sign * r.t.ρ^4)^n

/-- Regularized tail intensity divided by qⁿ. -/
def T (n : ℕ) (m x : ℝ) :=
  r.packet (.tail .left) m x * r.H n .left x +
  r.packet (.tail .right) m x * r.H n .right x

/-- Regularized W divided by zⁿ. On-band and active:
* v > 1: v*coef is 1/z;
* v < -1: v - v*coef*q is q/z away from the horizon.

See `Active.wings`, `Valid.wave_succ`. -/
def wave (n : ℕ) (x v : ℝ) :=
  let m := v^2 - 2*r.q x
  smoothTransition v * r.packet .plus m x * (v * r.coef x m)^n
    + smoothTransition (-v) * r.T n m x * (v - v * r.coef x m * r.q x)^n

def st (x : ℝ) : State where
  q := r.q x
  l := r.l x
  k := r.k x
  B := r.wave 1 x

def rhs (x : ℝ) :=
  (r.speed x * (r.st x).dl, r.speed x * (r.st x).dk, r.rSpeed x * (r.st x).dk)

variable {r}
variable {P : Type} [TopologicalSpace P]

@[estimate s]
structure Data (s : P → Horizon) : Prop where
  t : Continuous (fun p => (s p).t)
  a : Continuous (fun p => (s p).a)
  gas (i p m) : Joint ⊤ (fun p y => (s p).gas i y) p m

@[estimate s]
structure Smooth (s : P → Horizon) (n : ℕ∞) : Prop extends Data s where
  path (p x) : Joint n (fun p y => (s p).path y) p x

/-- Nonnegative band data, regularity, and ODE. -/
structure Valid (r : Horizon) : Prop where
  support : ∀ i m, r.gas i m ≠ 0 → m ∈ Icc 2 441
  positive : ∀ i m, 0 ≤ r.gas i m
  nice : Smooth (fun _ : Unit => r) ⊤
  deriv (x) : HasDerivAt r.path (r.rhs x) x

/-! ### Regularity -/

variable {s : P → Horizon}

lemma Data.comp {P' : Type} [TopologicalSpace P'] {g : P' → P}
    (hs : Data s) (hg : Continuous g) :
    Data (fun p => s (g p)) where
  t := hs.t.comp hg
  a := hs.a.comp hg
  gas i p m := (hs.gas i (g p) m).param' hg

namespace Smooth

variable {n : ℕ∞}

lemma comp {P' : Type} [TopologicalSpace P'] {g : P' → P}
    (hs : Smooth s n) (hg : Continuous g) :
    Smooth (fun p => s (g p)) n where
  toData := hs.toData.comp hg
  path p x := (hs.path (g p) x).param' hg

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {p : P} {e : E} {x m : P → E → ℝ}

@[local est] lemma rho (hs : Smooth s n) : Joint n (fun p _ => (s p).t.ρ) p e :=
  JointEst.param (Target.continuous_ρ.comp hs.t)

@[est] lemma cap (hs : Smooth s n) (hx : Joint n x p e) :
    Joint n (fun p y => (s p).cap (x p y)) p e := by
  unfold Horizon.cap
  est_core

attribute [est] path

@[est] lemma l (hs : Smooth s n) (hx : Joint n x p e) :
    Joint n (fun p y => (s p).l (x p y)) p e := by
  unfold Horizon.l
  est_core

@[est] lemma k (hs : Smooth s n) (hx : Joint n x p e) :
    Joint n (fun p y => (s p).k (x p y)) p e := by
  unfold Horizon.k
  est_core

@[est] lemma R (hs : Smooth s n) (hx : Joint n x p e) :
    Joint n (fun p y => (s p).R (x p y)) p e := by
  unfold Horizon.R
  est_core

@[local est] lemma gas' (hs : Smooth s n) (hm : Joint n m p e) (i) :
    Joint n (fun p y => (s p).gas i (m p y)) p e :=
  ((hs.gas i p _).of_le le_top).comp hm

@[est] lemma scale (hs : Smooth s n) (c) (hx : Joint n x p e) :
    Joint n (fun p y => (s p).scale c (x p y)) p e := by
  unfold Horizon.scale
  est_core
  exact Target.continuous_h.comp hs.t

@[est] lemma q (hs : Smooth s n) (hx : Joint n x p e) :
    Joint n (fun p y => (s p).q (x p y)) p e := by
  unfold Horizon.q Horizon.oddScale
  est_core

@[est] lemma speed (hs : Smooth s n) (hx : Joint n x p e) :
    Joint n (fun p y => (s p).speed (x p y)) p e := by
  unfold Horizon.speed Horizon.evenScale
  est_core

@[est] lemma coef (hs : Smooth s n) (hx : Joint n x p e) (hm : Joint n m p e) :
    Joint n (fun p y => (s p).coef (x p y) (m p y)) p e := by
  unfold Horizon.coef Horizon.d
  est_core

@[est] lemma rate (hs : Smooth s n) (i) (hm : Joint n m p e) (hx : Joint n x p e) :
    Joint n (fun p y => (s p).rate i (m p y) (x p y)) p e := by
  unfold Horizon.rate
  est_core

@[est] lemma packet (hs : Smooth s n) (i) (hm : Joint n m p e) (hx : Joint n x p e) :
    Joint n (fun p y => (s p).packet i (m p y) (x p y)) p e := by
  unfold Horizon.packet
  est_core
  exact hs.a

@[est] lemma H (hs : Smooth s n) (j c) (hx : Joint n x p e) :
    Joint n (fun p y => (s p).H j c (x p y)) p e := by
  unfold Horizon.H
  est_core

@[est] lemma T (hs : Smooth s n) (i) (hm : Joint n m p e) (hx : Joint n x p e) :
    Joint n (fun p y => (s p).T i (m p y) (x p y)) p e := by
  unfold Horizon.T
  est_core

@[est] lemma wave (hs : Smooth s n) (j) (hx : Joint n x p e) (hm : Joint n m p e) :
    Joint n (fun p y => (s p).wave j (x p y) (m p y)) p e := by
  dsimp only [Horizon.wave]
  est_core

@[est] lemma st (hs : Smooth s n) (hx : Joint n x p e) :
    Reg n (fun p y => (s p).st (x p y)) p e := by
  constructor
  all_goals dsimp only [Horizon.st]
  all_goals est_core

lemma rhs (hs : Smooth s n) (p x) :
    Joint n (fun p y => (s p).rhs y) p x := by
  unfold Horizon.rhs Horizon.rSpeed Horizon.oddScale
  est_core

end Smooth

/-! ### Operator check

Same pathwise formulas as above, now checked in the algebra of
`Good` operators instead of that of `Joint`-regular families.
Require the same regularity `Data` of the input family, and vary
the paths (`reset`). The `est` rules allow dependence on parameters,
e.g. on a squared energy variable, but path evaluations have to
be saturated. Evaluate paths at arguments `x` here: continuous,
independent of the paths (important for the Lipschitz condition).
-/

namespace Data

attribute [local est low] comp

variable {x : P → ℝ} {m : HorizonPath → P → ℝ}

lemma cap (hs : Data s) (hx : Continuous x) :
    Continuous (fun p => (s p).cap (x p)) :=
  (continuous_const.mul ((Target.continuous_ρ.comp hs.t).pow 4)).mul
    (continuous_const.add (hx.pow 2))

@[local est] lemma l (hs : Data s) (hx : Continuous x) :
    Good (fun v p => ((s p).reset v).l (x p)) :=
  Good.eval_sat (hs.cap hx) LipschitzWith.prod_fst hx

@[local est] lemma k (hs : Data s) (hx : Continuous x) :
    Good (fun v p => ((s p).reset v).k (x p)) :=
  Good.eval_sat (proj := fun y : ℝ × ℝ × ℝ => y.2.1) (hs.cap hx)
    (by rw [← one_mul (1 : NNReal)]; exact LipschitzWith.prod_fst.comp LipschitzWith.prod_snd) hx

@[local est] lemma R (hs : Data s) (hx : Continuous x) :
    Good (fun v p => ((s p).reset v).R (x p)) :=
  Good.eval_sat (proj := fun y : ℝ × ℝ × ℝ => y.2.2) (hs.cap hx)
    (by rw [← one_mul (1 : NNReal)]; exact LipschitzWith.prod_snd.comp LipschitzWith.prod_snd) hx

lemma reset_a (r : Horizon) (v) : (r.reset v).a = r.a := rfl

@[local est] lemma rho (hs : Data s) :
    Good (fun v p => ((s p).reset v).t.ρ) :=
  Good.param (Target.continuous_ρ.comp hs.t)

@[local est] lemma h (hs : Data s) :
    Good (fun v p => ((s p).reset v).t.h) :=
  Good.param (Target.continuous_h.comp hs.t)

@[local est] lemma scale (hs : Data s) (c) (hx : Continuous x) :
    Good (fun v p => ((s p).reset v).scale c (x p)) := by
  dsimp only [Horizon.scale]
  est_core
  all_goals fun_prop

@[local est] lemma q (hs : Data s) (hx : Continuous x) :
    Good (fun v p => ((s p).reset v).q (x p)) := by
  dsimp only [Horizon.q, Horizon.oddScale]
  est_core
  all_goals fun_prop

@[local est] lemma speed (hs : Data s) (hx : Continuous x) :
    Good (fun v p => ((s p).reset v).speed (x p)) := by
  unfold Horizon.speed Horizon.evenScale
  est_core
  all_goals fun_prop

@[local est] lemma gas' (hs : Data s) (hm : Good m) (i) :
    Good (fun v p => ((s p).reset v).gas i (m v p)) :=
  hm.post (fun p x => (hs.gas i p x).of_le le_top)

@[local est] lemma packet (hs : Data s) (i) (hm : Good m) (hx : Continuous x) :
    Good (fun v p => ((s p).reset v).packet i (m v p) (x p)) := by
  dsimp only [Horizon.packet, Horizon.rate, Horizon.coef, Horizon.d, reset_a]
  have := hs.a
  est_core
  all_goals fun_prop

lemma wave (hs : Data s) (hx : Continuous x) {z} (hz : Continuous z) :
    Good (fun v p => ((s p).reset v).wave 1 (x p) (z p)) := by
  dsimp only [Horizon.wave, Horizon.T, Horizon.H, Horizon.coef, Horizon.d]
  est_core
  all_goals fun_prop

lemma rhs (hs : Data s) (hx : Continuous x) :
    Good (fun v p => ((s p).reset v).rhs (x p)) := by
  have h : Op (fun v p => ((s p).reset v).st (x p)) := by
    refine ⟨hs.q hx, hs.l hx, hs.k hx, ?_⟩
    exact (hs.comp continuous_fst).wave (hx.comp continuous_fst) continuous_snd
  obtain ⟨hk, hl⟩ := h.feedback
  unfold Horizon.rhs Horizon.rSpeed Horizon.oddScale
  est_core
  all_goals fun_prop

end Data

lemma Data.reset (hs : Data s) {v : P → HorizonPath} {n}
    (hv : ∀ p x, Joint n (fun p y => v p y) p x) :
    Smooth (fun p => (s p).reset (v p)) n :=
  ⟨⟨hs.t, hs.a, hs.gas⟩, hv⟩

/-! ### Past dependence -/

lemma past (r : Horizon) (x : ℝ) (u v : HorizonPath) (h : EqOn u v (uIcc r.a x)) :
    (r.reset u).rhs x = (r.reset v).rhs x := by
  have ep i m : (r.reset u).packet i m x = (r.reset v).packet i m x := by
    dsimp only [packet, reset]
    congr 2
    refine intervalIntegral.integral_congr (fun y hy => ?_)
    simp only [rate, coef, d, q, speed, evenScale, oddScale, scale, l, k, R, cap, h hy]
  have eb : (r.reset u).wave 1 x = (r.reset v).wave 1 x := by
    funext z
    simp only [wave, T, ep]
    simp only [coef, d, q, oddScale, scale, H, k, R, cap, reset, h right_mem_uIcc]
  simp only [rhs, st, eb]
  simp only [q, speed, rSpeed, evenScale, oddScale, scale, l, k, R, cap, reset, h right_mem_uIcc]

/-! ## Exact evolution -/

/-- Open region where the clips don't interfere. -/
structure Active (r : Horizon) (x : ℝ) : Prop where
  zone : 1/2 < |x| ∨ -r.k x ∈ Ioo r.t.ν (3*r.t.κ)
  q : r.q x ∈ Ioo (-1/4) 32
  l : |r.l x| < r.cap x
  k : |r.k x| < r.cap x
  R : |r.R x| < r.cap x

variable {x : ℝ}

lemma cap_large (r : Horizon) (x) : 100 < r.cap x := by
  unfold cap
  price only [r.t.ρ_large]

lemma cap_cont (r : Horizon) : Continuous r.cap :=
  continuous_const.mul (continuous_const.add (continuous_id'.pow _))

namespace Valid

variable (hr : r.Valid)
include hr

lemma speed_cont : Continuous r.speed :=
  continuous_slice (fun _ => hr.nice.speed (p := ()) joint_id)

lemma q_cont : Continuous r.q :=
  continuous_slice (fun _ => hr.nice.q (p := ()) joint_id)

lemma l_cont : Continuous r.l :=
  continuous_slice (fun _ => hr.nice.l (p := ()) joint_id)

lemma k_cont : Continuous r.k :=
  continuous_slice (fun _ => hr.nice.k (p := ()) joint_id)

lemma R_cont : Continuous r.R :=
  continuous_slice (fun _ => hr.nice.R (p := ()) joint_id)

lemma eventually_active (ha : r.Active x) : ∀ᶠ y in 𝓝 x, r.Active y := by
  have cap := (cap_cont r).continuousAt (x := x)
  have z : ∀ᶠ y in 𝓝 x, 1/2 < |y| ∨ -r.k y ∈ Ioo r.t.ν (3*r.t.κ) := by
    rcases ha.zone with h | h
    · exact (continuousAt_id.abs.eventually (lt_mem_nhds h)).mono fun _ => Or.inl
    · exact (hr.k_cont.continuousAt.neg.eventually (isOpen_Ioo.mem_nhds h)).mono fun _ => Or.inr
  filter_upwards [z, hr.q_cont.continuousAt.eventually (isOpen_Ioo.mem_nhds ha.q),
    hr.l_cont.continuousAt.abs.eventually_lt cap ha.l,
    hr.k_cont.continuousAt.abs.eventually_lt cap ha.k,
    hr.R_cont.continuousAt.abs.eventually_lt cap ha.R]
  exact fun _ => Active.mk

end Valid

/-! ### Factor formulas -/

variable {c : Flank}

lemma scale_on (r : Horizon) (hx : 0 ≤ c.sign*x) :
    r.oddScale x = c.sign * r.scale c x ∧ r.evenScale x = r.scale c x := by
  have h (d : Flank) (hd : d.sign*x ≤ 0) : r.scale d x = 0 := by
    rw [scale, glue_zero _ hd, mul_zero, zero_mul]
  unfold oddScale evenScale
  cases c
  · rw [h .right (by simp only [Flank.sign] at *; price)]
    simp [Flank.sign]
  · rw [h .left (by simp only [Flank.sign] at *; price)]
    simp [Flank.sign]

lemma q_zero (r : Horizon) : r.q 0 = 0 := by simp [q]

lemma q_sign (r : Horizon) (x) :
    (x < 0 ∧ r.q x < 0) ∨ (x = 0 ∧ r.q x = 0) ∨ (0 < x ∧ 0 < r.q x) := by
  by_cases h : x = 0
  · simp [h, q_zero]
  obtain ⟨c, hc⟩ := Flank.split x
  have p : 0 < r.scale c x :=
    mul_pos (mul_pos r.t.h_pos (glue_pos _ (by price only [c.signs, h, hc]))) (exp_pos _)
  rw [q, (r.scale_on hc).1]
  price only [p, c.signs, h, hc]

def wDer (r : Horizon) (x : ℝ) := (1+(x⁻¹)^2)*r.t.ρ

lemma wDer_ge (r : Horizon) (x) : 1 ≤ r.wDer x := by
  unfold wDer
  price only [r.t.ρ_large]

lemma speed_eq (r : Horizon) (hx : 0 ≤ c.sign*x) :
    r.speed x = r.q x * (c.sign * r.wDer x) := by
  rw [speed, q, (r.scale_on hx).1, (r.scale_on hx).2, wDer]
  by_cases h : x = 0
  · simp [h]
  rcases c.signs with h' | h' <;>
    rw [h'] <;> price +ideal only [h]

lemma speed_sign (r : Horizon) (x) :
    (x = 0 ∧ r.speed x = 0) ∨ (x ≠ 0 ∧ 0 < r.speed x) := by
  obtain ⟨c, hc⟩ := Flank.split x
  rw [r.speed_eq hc]
  price only [c.signs, hc, r.q_sign x, r.wDer_ge x]

lemma rSpeed_eq (r : Horizon) (x) : r.rSpeed x = r.w x * r.speed x := by
  obtain ⟨c, hc⟩ := Flank.split x
  rw [rSpeed, speed, (r.scale_on hc).1, (r.scale_on hc).2, w, Flank.abs hc]
  by_cases h : x = 0
  · simp [h]
  rcases c.signs with h' | h' <;>
    rw [h'] <;> price +ideal only [h]

lemma dw (r : Horizon) (hx : 0 < c.sign*x) :
    HasDerivAt r.w (c.sign * r.wDer x) x := by
  have d : HasDerivAt abs c.sign x := by
    have := (hasDerivAt_id' x).const_mul c.sign
    rw [mul_one] at this
    exact this.congr_of_eventuallyEq
      ((continuousAt_const.mul continuousAt_id).eventually
        (lt_mem_nhds hx) |>.mono fun _ h => Flank.abs h.le)
  have e := (d.sub (d.inv (by price only [hx]))).mul_const r.t.ρ
  exact e.congr_deriv (by rw [wDer, sq_abs]; price +ideal only)

lemma glue_w {a : ℝ} (hx : 0 < c.sign*x) (ha : 1/2 ≤ |x| ∨ r.t.ν ≤ a) :
    x^4 * glue (a*r.t.ρ) (c.sign*x) = exp (a * r.w x) := by
  rw [← Flank.abs hx.le, ← (by decide : Even 4).pow_abs x,
    glue_eq (by price only [hx]) (by price only [ha, r.t.scales, r.t.ρ_large]), w,
    mul_assoc, mul_comm r.t.ρ]

lemma q_exp (hx : 0 < c.sign*x) (ha : 1/2 ≤ |x| ∨ r.t.ν ≤ -r.k x) :
    r.q x = (c.sign * r.t.h) * exp (-r.k x * r.w x + r.R x) := by
  rw [q, (r.scale_on hx.le).1, scale, exp_add, ← glue_w hx ha]
  price only

lemma Active.q_exp (ha : r.Active x) (hx : 0 < c.sign*x) :
    r.q x = (c.sign * r.t.h) * exp (-r.k x * r.w x + r.R x) :=
  Horizon.q_exp hx (by price only [ha.zone])

lemma H_off (r : Horizon) (hx : c.sign*x ≤ 0) (n) : r.H n c x = 0 := by
  rw [H, glue_zero _ hx, mul_zero, zero_mul]

lemma H_base (r : Horizon) (hx : 0 < c.sign*x) : r.H 0 c x = exp (r.w x) := by
  rw [H, Nat.cast_zero, zero_mul, add_zero, pow_zero, mul_one,
    glue_w hx (by price only [r.t.bounds]), one_mul]

lemma H_nonneg (r : Horizon) (c x) : 0 ≤ r.H 0 c x := by
  rcases le_or_gt (c.sign*x) 0 with hx | hx
  · rw [H_off _ hx]
  · rw [H_base _ hx]
    exact (exp_pos _).le

lemma Active.H_succ (ha : r.Active x) {n} (hn : r.t.Thin n) (c) :
    r.q x * r.H (n+1) c x = r.H n c x := by
  rcases le_or_gt (c.sign*x) 0 with hx | hx
  · rw [H_off _ hx, H_off _ hx, mul_zero]
  unfold Target.Thin at hn
  rw [ha.q_exp hx, H, H, Nat.cast_succ, pow_succ _ n, glue_w hx, glue_w hx]
  · have e : exp (-r.k x * r.w x + r.R x) *
        exp ((1 + ((n:ℝ)+1)*r.k x) * r.w x) * exp (-r.R x) =
        exp ((1 + n*r.k x) * r.w x) := by
      rw [← exp_add, ← exp_add]
      congr 1
      price only
    price +ideal +defeq only [e, r.t.scales, c.signs]
  all_goals price only [ha.zone, hn, r.t.bounds, Nat.cast_nonneg (α := ℝ) n]

lemma T_side {c : Flank} (hx : 0 ≤ c.sign*x) (m) (n) :
    r.T n m x = r.packet (.tail c) m x * r.H n c x := by
  unfold T
  cases c
  · rw [r.H_off (c := .right) (by simp only [Flank.sign] at *; price), mul_zero, add_zero]
  · rw [r.H_off (c := .left) (by simp only [Flank.sign] at *; price), mul_zero, zero_add]

lemma w_sign (r : Horizon) (c : Flank) : r.w c.sign = 0 := by
  rcases c.signs with h | h <;> simp [w, h]

lemma H_sign (r : Horizon) (c : Flank) : r.H 0 c c.sign = 1 := by
  rw [H_base r (by price only [c.signs]), w_sign, exp_zero]

/-! ### Evolution of the metric and of H -/

namespace Valid

lemma dl (hr : r.Valid) (ha : r.Active x) :
    HasDerivAt r.l (r.speed x * (r.st x).dl) x :=
  sat_deriv ha.l (cap_cont _).continuousAt (hr.deriv x).fst

lemma dk (hr : r.Valid) (ha : r.Active x) :
    HasDerivAt r.k (r.speed x * (r.st x).dk) x :=
  sat_deriv ha.k (cap_cont _).continuousAt (hr.deriv x).snd.fst

lemma dR (hr : r.Valid) (ha : r.Active x) :
    HasDerivAt r.R (r.rSpeed x * (r.st x).dk) x :=
  sat_deriv ha.R (cap_cont _).continuousAt (hr.deriv x).snd.snd

lemma dq (hr : r.Valid) (ha : r.Active x) :
    HasDerivAt r.q (-r.speed x * r.k x) x := by
  by_cases hz : x = 0
  · subst x
    have g (c) := (hr.nice.scale c (p := ()) (joint_id (x := (0:ℝ)))).contDiffAt
    have d : DifferentiableAt ℝ r.oddScale 0 :=
      ((g .right).sub (g .left)).differentiableAt (by simp)
    have g' := (hasDerivAt_pow 4 (0 : ℝ)).mul d.hasDerivAt
    refine g'.congr_deriv ?_
    simp [speed]
  obtain ⟨c, hc⟩ := Flank.split x
  have hx : 0 < c.sign*x := by price only [hc, hz, c.signs]
  -- Cancellation: the dR exactly compensates the dk.
  have d := (((((hr.dk ha).neg.mul (dw r hx)).add (hr.dR ha)).exp).const_mul (c.sign * r.t.h))
  refine (d.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [hr.eventually_active ha,
      (continuousAt_const.mul continuousAt_id).eventually (lt_mem_nhds hx)] with y hy hy'
    exact hy.q_exp hy'
  · simp only [Pi.add_apply, Pi.mul_apply, Pi.neg_apply]
    rw [rSpeed_eq, speed_eq _ hc, ha.q_exp hx]
    price +defeq only

lemma dH (hr : r.Valid) (ha : r.Active x) (c) :
    HasDerivAt (r.H 0 c) (r.speed x * r.H 1 c x) x := by
  rcases le_or_gt (c.sign*x) 0 with hx | hx
  · rw [H_off _ hx, mul_zero]
    have hm : IsLocalMin (r.H 0 c) x :=
      Eventually.of_forall fun _ => (H_off r hx _).le.trans (r.H_nonneg ..)
    have hd : DifferentiableAt ℝ (r.H 0 c) x :=
      (hr.nice.H 0 c (p := ()) joint_id).contDiffAt.differentiableAt (by simp)
    exact hd.hasDerivAt.congr_deriv (hm.hasDerivAt_eq_zero hd.hasDerivAt)
  refine (((dw r hx).exp).congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [(continuousAt_const.mul continuousAt_id).eventually (lt_mem_nhds hx)]
      with y hy
    exact H_base r hy
  · rw [← H_base r hx, ← ha.H_succ r.t.thin_zero, speed_eq _ hx.le]
    exact mul_right_comm ..

end Valid

/-! ### Two wings -/

lemma μ_eq (r : Horizon) (x v) : (r.st x).μ v = v^2 - 2*r.q x := rfl

variable {v m : ℝ}

lemma Active.wings (ha : r.Active x) (h : 2 ≤ (r.st x).μ v) :
    let m := (r.st x).μ v
    (1 < v ∧ r.d x m = v ∧ (r.st x).z v * (v * r.coef x m) = 1) ∨
    (v < -1 ∧ r.d x m = -v ∧
      (r.st x).z v * (v - v * r.coef x m * r.q x) = r.q x) := by
  intro m
  change 2 ≤ m at h
  have v₂ : v^2 = m + 2*r.q x := by dsimp only [m, μ_eq]; price only
  have d₂ : (r.d x m)^2 = m + 2*r.q x := sqr_sq (by price only [h, ha.q])
  have e₂ : (sqr m)^2 = m := sqr_sq (by price only [h])
  have d₁ : 1 < r.d x m := by
    price only [show 0 < r.d x m from sqr_pos _, h, ha.q, d₂]
  have coeff : (r.d x m * (sqr m + r.d x m)) * r.coef x m = 1 := by
    rw [coef, recip_eq (by price only [d₁, sqr_pos m]), mul_inv_cancel₀]
    price only [d₁, sqr_pos m]
  have z : (r.st x).z v = v + sqr m := rfl
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (d₂.trans v₂.symm) with g | g
  · left
    price +ideal only [z, coeff, g, d₁]
  · right
    price +ideal only [z, coeff, g, d₁, e₂, v₂]

lemma wave_plus (r : Horizon) (x) (n) (hv : 1 < v) :
    r.wave n x v =
      r.packet .plus ((r.st x).μ v) x * (v * r.coef x ((r.st x).μ v))^n := by
  simp only [wave, smoothTransition.one_of_one_le hv.le,
    smoothTransition.zero_of_nonpos (show -v ≤ 0 by price), one_mul, zero_mul, add_zero, μ_eq]

lemma wave_tail (r : Horizon) (x) (n) (hv : v < -1) :
    r.wave n x v =
      r.T n ((r.st x).μ v) x * (v - v * r.coef x ((r.st x).μ v) * r.q x)^n := by
  simp only [wave, smoothTransition.zero_of_nonpos (show v ≤ 0 by price),
    smoothTransition.one_of_one_le (show 1 ≤ -v by price), one_mul, zero_mul, zero_add, μ_eq]

namespace Valid

lemma packet_nonneg (hr : r.Valid) (i m x) : 0 ≤ r.packet i m x :=
  mul_nonneg (hr.positive ..) (exp_pos _).le

lemma wave_zero (hr : r.Valid) (hv : (r.st x).μ v ∉ Icc 2 441) (n) :
    r.wave n x v = 0 := by
  have h i : r.gas i ((r.st x).μ v) = 0 :=
    by_contra fun hne => hv (hr.support i _ hne)
  simp only [wave, ← μ_eq, T, packet, h, zero_mul, mul_zero, add_zero]

lemma wave_succ (hr : r.Valid) (ha : r.Active x)
    {n} (hn : r.t.Thin n) (v) :
    (r.st x).z v * r.wave (n+1) x v = r.wave n x v := by
  by_cases h : (r.st x).μ v ∈ Icc 2 441
  · rcases ha.wings h.1 with ⟨hv, _, z⟩ | ⟨hv, _, z⟩
    · rw [wave_plus _ _ _ hv, wave_plus _ _ _ hv, pow_succ]
      price +ideal only [z]
    · rw [wave_tail _ _ _ hv, wave_tail _ _ _ hv, pow_succ]
      unfold T
      price +ideal only [z, ha.H_succ hn .left, ha.H_succ hn .right]
  · rw [hr.wave_zero h, hr.wave_zero h, mul_zero]

lemma wave_z_zero (hr : r.Valid) (ha : r.Active x) {n}
    (hz : (r.st x).z v = 0) (hn : r.t.Thin n) :
    r.wave n x v = 0 := by rw [← hr.wave_succ ha hn, hz, zero_mul]

lemma W_eq (hr : r.Valid) (ha : r.Active x) (v) :
    (r.st x).W v = r.wave 0 x v :=
  hr.wave_succ ha r.t.thin_zero v

lemma W_plus (hr : r.Valid) (ha : r.Active x) (hv : 1 < v) :
    (r.st x).W v = r.packet .plus ((r.st x).μ v) x := by
  rw [hr.W_eq ha, wave_plus _ _ _ hv, pow_zero, mul_one]

lemma W_tail (hr : r.Valid) (ha : r.Active x) (hv : v < -1) :
    (r.st x).W v = r.T 0 ((r.st x).μ v) x := by
  rw [hr.W_eq ha, wave_tail _ _ _ hv, pow_zero, mul_one]

lemma reg (hr : r.Valid) (x) : Reg ⊤ (fun _ : Unit => r.st) () x :=
  hr.nice.st joint_id

lemma physical (hr : r.Valid) (ha : r.Active x) : (r.st x).Physical := by
  have sup v (hv : (r.st x).B v ≠ 0) : (r.st x).μ v ∈ Icc 2 441 :=
    by_contra fun h => hv (hr.wave_zero h 1)
  refine ⟨(hr.reg x).contB, sup, fun v hv => lt_of_le_of_ne ?_ ?_⟩
  · rcases ha.wings (sup v hv).1 with h | h
    · rw [hr.W_plus ha h.1]
      exact hr.packet_nonneg ..
    · rw [hr.W_tail ha h.1]
      exact add_nonneg (mul_nonneg (hr.packet_nonneg ..) (r.H_nonneg ..))
        (mul_nonneg (hr.packet_nonneg ..) (r.H_nonneg ..))
  · exact Ne.symm (mul_ne_zero (fun hz => hv (hr.wave_z_zero ha hz r.t.thin_one)) hv)

/-! ### Transport

`T_move` is T₀ into T₁, using H₀ into H₁ (see `dH`). No division by q.
On v < −1 this gives `wave 0` into `wave 1` by their definitions;
on v > 1 use the packet directly.
-/

lemma rate_cont (hr : r.Valid) (i m) : Continuous (r.rate i m) :=
  continuous_slice (fun _ => hr.nice.rate i (p := ()) joint_const joint_id)

lemma packet_move (hr : r.Valid) (ha : r.Active x) (v i) :
    let m := (r.st x).μ v
    Moves (fun z : ℝ × ℝ => r.packet i ((r.st z.1).μ z.2) z.1)
      (x, v) (v, -r.speed x * r.k x) (r.packet i m x)
      (v * (r.packet i m x * r.rate i m x)) := by
  intro m
  exact ((move_μ (s := r.st) (hr.dq ha) v).pair (Moves.id _ _).fst).trans
    (move_snd
      ((hr.nice.packet i (p := ()) joint_id.fst joint_id.snd).contDiffAt.differentiableAt
        (by simp))
      (deriv_transport (hr.rate_cont i m) r.a (r.gas i m) x) v)

lemma T_move (hr : r.Valid) (ha : r.Active x) (v) :
    let m := (r.st x).μ v
    Moves (fun z : ℝ × ℝ => r.T 0 ((r.st z.1).μ z.2) z.1)
      (x, v) (v, -r.speed x * r.k x) (r.T 0 m x)
      (r.speed x *
        (r.T 1 m x * (v - v * r.coef x m * r.q x) - r.l x * v * r.T 0 m x)) := by
  intro m
  have h c := (hr.packet_move ha v (.tail c)).mul
    ((Moves.id _ _).fst.deriv (hr.dH ha c))
  refine ((h .left).add (h .right)).change rfl ?_
  simp only [smul_eq_mul, rate, Wing.sign, T, m]
  price +ideal +defeq only [ha.H_succ r.t.thin_zero .left, ha.H_succ r.t.thin_zero .right]

lemma tr (hr : r.Valid) (ha : r.Active x) : Transport r.st x (r.speed x) := by
  intro v
  have ae := (continuousAt_fst (p := (x, v))).eventually (hr.eventually_active ha)
  rcases lt_or_ge ((r.st x).μ v) 2 with h | h
  · have b : (r.st x).B v = 0 := hr.wave_zero (by price only [h]) 1
    rw [State.W, b, mul_zero, mul_zero, sub_zero, mul_zero]
    apply (Moves.const _ _ 0).congr
    have cm : ContinuousAt (fun z : ℝ × ℝ => (r.st z.1).μ z.2) (x, v) :=
      (move_μ (s := r.st) (hr.dq ha) v).diff.continuousAt
    filter_upwards [ae, cm.eventually (gt_mem_nhds h)] with z hz hz'
    rw [hr.W_eq hz, hr.wave_zero (by price only [hz'])]
  change Moves _ _ (v, -r.speed x * r.k x) _
    (r.speed x * (r.wave 1 x v - r.l x * v * (r.st x).W v))
  rcases ha.wings h with ⟨hv, _⟩ | ⟨hv, _⟩
  · rw [hr.W_plus ha hv, wave_plus _ _ _ hv, pow_one]
    refine ((hr.packet_move ha v .plus).change rfl ?_).congr ?_
    · rw [rate, Wing.sign]
      price only
    · filter_upwards [ae, continuousAt_snd.eventually (lt_mem_nhds hv)] with z hz hv'
      exact hr.W_plus hz hv'
  · rw [hr.W_tail ha hv, wave_tail _ _ _ hv, pow_one]
    apply (hr.T_move ha v).congr
    filter_upwards [ae, continuousAt_snd.eventually (gt_mem_nhds hv)] with z hz hv'
    exact hr.W_tail hz hv'

/-- Exact evolution. -/
lemma evol (hr : r.Valid) (ha : r.Active x) : Evol r.st x (r.speed x) :=
  ⟨hr.dq ha, hr.dl ha, hr.dk ha, hr.tr ha, hr.physical ha, ha.q.2.le,
    (hr.reg x).lower le_top⟩

end Valid

end Horizon

/-! ## Initialization from a family of states -/

variable {P P' : Type} [TopologicalSpace P] [TopologicalSpace P']

/-- Continuous dependence of states, with smooth topology for the gas. -/
structure Series (s : P → State) : Prop where
  q : Continuous (fun p => (s p).q)
  l : Continuous (fun p => (s p).l)
  k : Continuous (fun p => (s p).k)
  field (p v) : Joint ⊤ (fun p => (s p).B) p v

namespace Series

variable {s : P → State}

lemma comp (hs : Series s) {g : P' → P} (hg : Continuous g) :
    Series (fun p => s (g p)) :=
  ⟨hs.q.comp hg, hs.l.comp hg, hs.k.comp hg, fun p v => (hs.field (g p) v).param' hg⟩

lemma reg (hs : Series s) (p : P) (x : ℝ) :
    Reg ⊤ (fun p _ => s p) p x :=
  ⟨JointEst.param hs.q, JointEst.param hs.k, JointEst.param hs.l,
    fun v => (hs.field p v).comp joint_id.snd⟩

lemma test (hs : Series s) {F : State → ℝ}
    (test : ∀ (f : P → ℝ → State) (p x), Reg ⊤ f p x →
      Joint ⊤ (fun p y => F (f p y)) p x) :
    Continuous (fun p => F (s p)) :=
  continuous_sample (fun p y => test _ _ _ (hs.reg p y))
    (continuous_const (y := 0))

lemma p (hs : Series s) : Continuous (fun p => (s p).p) :=
  hs.test (fun _ _ _ h => h.p)

lemma rev (hs : Series s) (hq : ∀ p, 0 < (s p).q) : Series (fun p => (s p).rev) := by
  refine ⟨hs.q, hs.p.div hs.q (fun p => (hq p).ne'), hs.k.neg, fun p v => ?_⟩
  dsimp only [State.rev]
  have := hs.reg p v
  est_core
  price only [hq p]

lemma sample {f : P → ℝ → State} (hf : ∀ p x, Reg ⊤ f p x)
    {x : P → ℝ} (hx : Continuous x) :
    Series (fun p => f p (x p)) := by
  refine ⟨continuous_sample (fun p y => (hf p y).q) hx,
    continuous_sample (fun p y => (hf p y).l) hx,
    continuous_sample (fun p y => (hf p y).k) hx, fun p v => ?_⟩
  exact ((hf p (x p)).comp (JointEst.param hx (x := v))).B joint_id

end Series

lemma Horizon.Smooth.sample {r : P → Horizon} (hr : Smooth r ⊤)
    {x : P → ℝ} (hx : Continuous x) :
    Series (fun p => (r p).st (x p)) :=
  Series.sample (fun _ _ => hr.st joint_id) hx

namespace State

/-- Read out the gas intensity in the energy variable. -/
def wingData (s : State) (i : Wing) (m : ℝ) :=
  s.W (i.sign * sqr (m + 2*s.q))

/-- Thus the energy support of a state passes to its wing data. -/
lemma Physical.of_wingData {s : State} (h : s.Physical) (hq : -1/4 ≤ s.q)
    {i m} (hv : s.wingData i m ≠ 0) :
    ∃ v, s.B v ≠ 0 ∧ s.μ v = m := by
  let v := i.sign * sqr (m + 2*s.q)
  have hb : s.B v ≠ 0 := h.W_zero_iff.not.mp hv
  have i₂ : i.sign^2 = 1 := by cases i <;> rw [Wing.sign] <;> norm_num
  have e : s.μ v = soften (m + 2*s.q) - 2*s.q := by
    simp only [μ, v, mul_pow, i₂, sqr, sq_sqrt (soften_pos _).le, one_mul]
  refine ⟨v, hb, ?_⟩
  price only [e, soften_cases (m + 2*s.q), h.support _ hb, hq]

end State

namespace Horizon

open State

variable {r : Horizon} {x : ℝ}

/-- Starting bounds needed for the near-horizon bootstrap. -/
structure Primed (t : Target) (s : State) (c : Flank) : Prop where
  exact : s.Exact
  location : s.q = c.sign * t.h
  window : -s.k ∈ Icc (20*t.ν) (1.5*t.κ)
  pos : s.l ∈ Ioc 0 1

structure Start (r : Horizon) (c : Flank) : Prop extends
    r.Valid, Primed r.t (r.st c.sign) c where
  anchor : r.a = c.sign
  initial : r.R c.sign = 0

/-- Add the free datum to the data derived from a starting state. -/
def load (c : Flank) (s : State) (f : ℝ → ℝ) : Wing → ℝ → ℝ
  | .plus => s.wingData .plus
  | .tail d => if d = c then s.wingData (.tail c) else f

lemma Primed.q {t s c} (hs : Primed t s c) : s.q ∈ Ioo (-1/4) 32 := by
  price only [hs.location, c.signs, t.bounds]

private lemma match_gas (hr : r.Valid) {c s f}
    (hs : s.Physical) (hx : r.Active c.sign) (eq : r.q c.sign = s.q)
    (ha : r.a = c.sign) (eg : r.gas = load c s f) :
    (r.st c.sign).B = s.B := by
  have hp i m : r.packet i m c.sign = load c s f i m := by
    rw [packet, ha, eg, intervalIntegral.integral_same, exp_zero, mul_one]
  refine (hr.physical hx).B_unique hs eq (fun v => ?_)
  have hm : (r.st c.sign).μ v = s.μ v := by rw [Horizon.μ_eq, eq]; rfl
  rcases lt_or_ge ((r.st c.sign).μ v) 2 with h | h
  · rw [W, (hr.physical hx).dead h, W, hs.dead (hm ▸ h), mul_zero, mul_zero]
  rcases hx.wings h with ⟨hv, d, _⟩ | ⟨hv, d, _⟩
  · rw [hr.W_plus hx hv, hp, load, wingData, Wing.sign, one_mul, ← eq, ← Horizon.d, d]
  · rw [hr.W_tail hx hv, T_side (c := c) (by price only [c.signs]), hp, H_sign,
      mul_one, load, ite_eq_left rfl, wingData, Wing.sign, neg_one_mul, ← eq, ← Horizon.d, d, neg_neg]

private lemma match_start (hr : r.Valid) {c s f}
    (hs : Primed r.t s c) (ha : r.a = c.sign)
    (hi : r.path c.sign = (s.l, s.k, 0)) (eg : r.gas = load c s f) :
    r.Start c ∧ r.st c.sign = s := by
  have hc := cap_large r c.sign
  have hl : |s.l| < r.cap c.sign := by price only [hc, hs.pos]
  have hk : |s.k| < r.cap c.sign := by price only [hc, hs.window, r.t.bounds]
  have h0 : |(0:ℝ)| < r.cap c.sign := by price only [hc]
  have el : r.l c.sign = s.l := by rw [l, hi]; exact Volterra.sat_eq hl.le
  have ek : r.k c.sign = s.k := by rw [k, hi]; exact Volterra.sat_eq hk.le
  have eR : r.R c.sign = 0 := by rw [R, hi]; exact Volterra.sat_eq h0.le
  have hz : 1/2 < |c.sign| := by price only [c.signs]
  have eq : r.q c.sign = s.q := by
    rw [q_exp (c := c) (by price only [c.signs]) (.inl hz.le), w_sign, eR,
      mul_zero, add_zero, exp_zero, mul_one, hs.location]
  have hx : r.Active c.sign :=
    ⟨.inl hz, eq.symm ▸ hs.q, el.symm ▸ hl, ek.symm ▸ hk, by rw [eR]; exact h0⟩
  have he := State.ext eq el ek (match_gas hr hs.exact.toPhysical hx eq ha eg)
  exact ⟨⟨hr, he.symm ▸ hs, ha, eR⟩, he⟩

/-- The condition on the free datum. -/
structure Free (f : P → ℝ → ℝ) : Prop where
  reg (p m) : Joint ⊤ f p m
  support : ∀ p m, f p m ≠ 0 → m ∈ Icc 2 441
  positive : ∀ p m, 0 ≤ f p m

variable {s : P → State} {t : P → Target}

/-- Full solver from either anchor. `f` supplies the tail datum for the
opposite side to the anchor. A solution through the anchor data,
exact evolution wherever active, smooth in x, with joint regularity. -/
theorem solve [WeaklyLocallyCompactSpace P] (hs : Series s) (ht : Continuous t)
    {c} (prep : ∀ p, Primed (t p) (s p) c)
    {f} (hf : Free f) :
    ∃ g : P → Horizon, Smooth g ⊤ ∧ ∀ p,
      (g p).Start c ∧ (g p).st c.sign = s p ∧
      (g p).t = t p ∧ (g p).gas = load c (s p) (f p) := by
  have old i : Free (fun p => (s p).wingData i) := by
    constructor
    · intro p m
      have := hs.reg p m
      unfold wingData
      est_core
    · intro p m h
      have hp := (prep p).exact.toPhysical
      obtain ⟨v, hv, rfl⟩ := hp.of_wingData (prep p).q.1.le h
      exact hp.support v hv
    · exact fun p _ => (prep p).exact.toPhysical.nonneg _
  have gas i : Free (fun p => load c (s p) (f p) i) := by
    cases i with
    | plus => exact old _
    | tail d =>
      by_cases h : d = c
      · simp only [load, ite_eq_left h]
        exact old _
      · simp only [load, ite_eq_right h]
        exact hf

  let g (p : P) : Horizon := ⟨t p, c.sign, load c (s p) (f p), 0⟩
  have data : Data g := ⟨ht, continuous_const, fun i => (gas i).reg⟩
  obtain ⟨v, init, deriv, reg⟩ := Volterra.smooth_solve c.sign
    ((data.comp continuous_fst).rhs continuous_snd)
    (fun p => past (g p))
    (fun _ _ hv => (data.reset hv).rhs)
    (hs.l.prodMk (hs.k.prodMk (continuous_const (y := 0))))
  have nice := data.reset reg
  refine ⟨_, nice, fun p => ?_⟩
  have h : ((g p).reset (v p)).Valid :=
    ⟨fun i => (gas i).support p, fun i => (gas i).positive p,
      nice.comp continuous_const, deriv p⟩
  obtain ⟨start, eq⟩ := match_start h (prep p) rfl (init p) rfl
  exact ⟨start, eq, rfl, rfl⟩

end Horizon

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Radial
