module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Horn.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sheet.HorizonParameter
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sheet.HorizonBasic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManLinear
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Listen
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Horn.Route
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Toll.Cost
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Ray
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNormBounds
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNormOps
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Solving near a trial graph, even with degenerating poles

Provides `Horn.API`. What one needs, and how to get it:

* `API`: Take time-angle coordinates, but extend functions off the sphere,
  so we can use plain derivatives. x₂ = height,
  and both height extrema may degenerate. E (or Ω) is a squared distance
  to the poles with a positive floor tending to zero. The trial graph is
  round, radius R. μ is a time scale. Our scalar equation on graphs u is

      D_e u = H(q, jet u),       e = (1/μ, 0),

  with H = `ham`, and jet = (u, Du). The linearization (move RHS to left
  first) acts on v by

      h·v + D_{e−(0,w)} v.

  On the trial graph: H = speed, h = toll, w = wind. In particular
  `Test` requires speed (through four derivatives) tiny times a high
  power of Ω. We also test that toll is positive, at least Ω^n/C,
  and impose a dominance test, allowing credit for height drift.

* `Route`: We have continuation for this scalar equation in conjunction
  with strict bunching of rays. Use it for an artificial deformation

      H_s = H − s·speed,

  via a shear of cones, going from s=1 and the trial solution to s=0
  and a true solution. For this we need the decisive a priori estimates
  for the smooth solutions: a closed system of upper bounds on v=u−R
  and derivatives through four in which equality cannot occur, and
  bunching for each candidate solution satisfying even the lower-order
  bounds. Given these, `Route.finish` does much of the heavy lifting:
  lifting smooth solutions to invariant normalized conormals over the
  sphere, persistence, compactness (with loss of derivative), automatic
  high regularity via bunching.

* This file: three parts in namespace `Kit` (a Kit bundles the input;
  all estimates are non-asymptotic, no need for sequences converging
  to some limiting dynamics).

  1. Local estimates. We construct weights B_k(x) for the upper bounds:

         B_4 = veil · ρ,     B_k/B_{k+1} = ℓ  (k<4).

     Here ρ = ε Ω^b, ℓ = ε Ω^n, and veil is an exponential in height.
     Spiel: we can afford a loss of Ω^n per derivative (due to the
     expected size of the toll); weight variation costs are calculated
     via growth rate `gain` along −w. The margin for payment is
     Ω^n/(16C), and speed costs ≤ margin · B_k at each order k.
     We work out also the linearized coefficients h,w at *nearby* jets,
     their stability, variation, and cry `Funded` if the zeroth-order
     coefficient h still has enough margin, pays for bunching, and at
     each k

         h + gain ≥ (J+5) · allowance + 4 · margin.

     Allowance covers ‖Dw‖; uniformity over the nearby jets is convenient.

  2. Differentiated estimates: `Peak`, `exclude`. If D^k v saturates
     at q, use a dual test attaining equality. First variation of this
     saturation, in the transport direction e−(0,w), means D^k of the
     frozen linearized operator applied to v gives (h+gain) B_k under
     the test. On the other hand, interpolation in the jet
     variable and scalar mean value show this can't hold: all commutators
     combined can cost only

         (16 · allowance + 2 · margin) · B_k,

     and residual of the equation costs only margin · B_k. See this
     part for how we handle the high derivatives in the linearization
     step.

  3. The path of metrics and strict bunching. At the graph h,w give
     actual readings (up to the μ normalization). In particular
     along an orbit μh integrates to −Listen.cost,
     and (with a height correction) pays for angular variations at
     multiplicity J+5. So `Toll.jac_bound` (Gronwall) gives strict
     bunching. At this point we can solve, and at s=0 we prove finite
     past in the tube by radial convexity of H. This gives a strict
     intrinsic edge by `EdgeFacts`. As h,w are controlled through one
     derivative, this gives the desired reading accuracy.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Horn

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

section
open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix

open Set Filter SmoothBranching.Geometry SmoothBranching.Bichar Toll SmoothBranching.World
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed SmoothBranching.FastCLM
sb_fix_matrix

/-!
# Local estimates for the weighted solver

Construction of weights for values and derivatives through four. Linearized
transport coefficients at nearby jets, and payment estimates for
differentiated equations, variation of weights, and bunching.
-/

open SmoothBranching.Graph (place)

/-- The choice of small parameters. These inequalities are only for
proof convenience (avoid tracking sharp constants or sharing payments). -/
structure Tiny (J n b : ℕ) (C η ε τ : ℝ) : Prop where
  pos : 0 < ε
  small : ε ≤ 0.001
  radius : ε ≤ η
  faithful : 4 * (2 * C) * ε ≤ η
  toll : 2 * C * ε ≤ 1 / (16*C)
  drift : C * (2*C) * ε ≤ 1 / (16*C)
  jac : (J+5) * (2*C) * ε ≤ 1 / (16*C)
  weight : (b+5*n) * (2*C) * ε ≤ 1 / (16*C)
  product : (16 * (24*C)) * ε ≤ 1 / (16*C)
  error : τ = 1 / (16*C) * (Real.exp (-(2*C)) * ε^5)

structure Kit where
  g : Met
  μ : ℝ
  R : ℝ
  J : ℕ
  n : ℕ
  b : ℕ
  C : ℝ
  L : ℝ
  P : ℝ
  δ : ℝ
  η : ℝ
  ε : ℝ
  τ : ℝ
  hn : 0 < n
  hb : 5*n ≤ b
  cpos : 0 < C
  μpos : 0 < μ
  hR : R ∈ Icc 0.165 0.175
  hL : L ∈ Icc 0 C
  hδ : δ ∈ Ioc 0 1
  tiny : Tiny J n b C η ε τ
  setup : EdgeSetup g P rim stop J
  radial : ∀ r ∈ Icc rim 0.16 ∪ Icc 0.18 stop, Radial g r
  test (q : Base) : rad q.2 = 1 → Test g μ R J n b C L τ δ q

lemma tiny_exists (J n b : ℕ) {C η : ℝ} (hp : 0 < C) (hη : 0 < η) :
    ∃ ε τ, 0 < τ ∧ Tiny J n b C η ε τ := by
  have e (a : ℝ) {d : ℝ} (hd : 0 < d) : ∀ᶠ x in 𝓝 (0:ℝ), a * x ≤ d :=
    (continuousAt_const.mul continuousAt_id).eventually (eventually_le_nhds (by simpa))
  have p : 0 < 1 / (16*C) := by positivity
  apply ((frequently_gt_nhds (0:ℝ)).mp ?_).exists
  filter_upwards [eventually_le_nhds (by norm_num : (0:ℝ) < 0.001), eventually_le_nhds hη,
    e (4*(2*C)) hη, e (2*C) p, e (C*(2*C)) p,
    e ((J+5)*(2*C)) p, e ((b+5*n)*(2*C)) p, e (16*(24*C)) p]
    with ε s r f t d j w y pos
  exact ⟨_, by positivity, pos, s, r, f, t, d, j, w, y, rfl⟩

namespace Kit

variable (m : Kit) {x : V 3} {q : Base} {k : ℕ}

/-! ## Weights, payments and their algebra -/

def Ω : V 3 → ℝ := E m.δ
def margin (x : V 3) : ℝ := 1 / (16*m.C) * m.Ω x ^ m.n
def ρ (x : V 3) : ℝ := m.ε * m.Ω x ^ m.b
def ℓ (x : V 3) : ℝ := m.ε * m.Ω x ^ m.n
def veil (x : V 3) : ℝ := Real.exp (-m.L * (x 2 + 1))

/-- Weight at order k. For k≤4 geometric with ratio the inverse of the small quantity ℓ. -/
def B (k : ℕ) (x : V 3) : ℝ := m.veil x * m.ρ x * m.ℓ x ^ (4-k)

def slack (x : V 3) := 2 * m.C * m.ℓ x

/-- Angular general-purpose variation allowance; keeps the tests stable when
evaluating on true fronts, and also on interpolating jets. -/
def allowance (q : Base) := ‖fderiv ℝ (wind m.g m.μ m.R) q‖ + m.slack q.2

lemma level (hx : rad x = 1) : |x 2| ≤ 1 :=
  (norm_le_pi_norm x 2).trans ((norm_le_rad x).trans hx.le)

lemma Ω_le (x) : m.Ω x ≤ 1 := by
  unfold Ω E
  linarith only [pow_le_one₀ (n := 2) m.hδ.1.le m.hδ.2, sq_nonneg (x 2)]

lemma coeff_pos : 0 < 1 / (16*m.C) := by have := m.cpos; positivity

lemma continuous_B (k) : Continuous (m.B k) := by
  unfold B veil ρ ℓ Ω E; fun_prop

section
variable (hx : rad x = 1)
include hx

lemma Ω_floor : m.δ^2 / 2 ≤ m.Ω x := by
  unfold Ω E; linarith only [(sq_le_one_iff_abs_le_one _).mpr (level hx)]

lemma Ω_pos : 0 < m.Ω x :=
  lt_of_lt_of_le (half_pos (pow_pos m.hδ.1 _)) (m.Ω_floor hx)

lemma margin_pos : 0 < m.margin x :=
  mul_pos m.coeff_pos (pow_pos (m.Ω_pos hx) _)

lemma weight_small (j : ℕ) : m.ε * m.Ω x ^ j ≤ 0.001 :=
  (mul_le_of_le_one_right m.tiny.pos.le
    (pow_le_one₀ (m.Ω_pos hx).le (m.Ω_le x))).trans m.tiny.small

lemma ρ_pos : 0 < m.ρ x := mul_pos m.tiny.pos (pow_pos (m.Ω_pos hx) _)

lemma ρ_one : m.ρ x ≤ 1 := (m.weight_small hx _).trans (by norm_num)

lemma ρ_radius : m.ρ x ≤ m.η * E m.δ x ^ m.b :=
  mul_le_mul_of_nonneg_right m.tiny.radius (pow_nonneg (m.Ω_pos hx).le _)

lemma ρ_faithful : 4 * (2 * m.C * m.ρ x) ≤ m.η * E m.δ x ^ m.b := by
  rw [← mul_assoc, ρ, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right m.tiny.faithful (pow_nonneg (m.Ω_pos hx).le _)

lemma ℓ_pos : 0 < m.ℓ x := mul_pos m.tiny.pos (pow_pos (m.Ω_pos hx) _)

lemma ℓ_one : m.ℓ x ≤ 1 := (m.weight_small hx _).trans (by norm_num)

lemma exp_range : -(2*m.C) ≤ -m.L * (x 2 + 1) ∧ -m.L * (x 2 + 1) ≤ 0 := by
  obtain ⟨l,r⟩ := abs_le.mp (level hx)
  rw [neg_mul, neg_nonpos, neg_le_neg_iff, mul_comm 2]
  have a : 0 ≤ x 2 + 1 := by linarith
  exact ⟨mul_le_mul m.hL.2 (by linarith) a m.cpos.le, mul_nonneg m.hL.1 a⟩

lemma root_pos : 0 < m.veil x * m.ρ x :=
  mul_pos (Real.exp_pos _) (m.ρ_pos hx)

lemma B_pos (k) : 0 < m.B k x :=
  mul_pos (m.root_pos hx) (pow_pos (m.ℓ_pos hx) _)

lemma B_le (k) : m.B k x ≤ m.ρ x :=
  (mul_le_of_le_one_right (m.root_pos hx).le
    (pow_le_one₀ (m.ℓ_pos hx).le (m.ℓ_one hx))).trans
    (mul_le_of_le_one_left (m.ρ_pos hx).le (Real.exp_le_one_iff.mpr (m.exp_range hx).2))

lemma B_ratio (hk : k ≤ 4) {i : ℕ} (hi : i < k) :
    m.B i x ≤ m.ℓ x * m.B k x := by
  rw [B, B, mul_left_comm (m.ℓ x), ← pow_succ']
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (m.ℓ_pos hx).le (m.ℓ_one hx) (by omega)) (m.root_pos hx).le

lemma ρslack : m.ρ x ≤ m.ℓ x * m.Ω x := by
  rw [ρ, ℓ, mul_assoc, ← pow_succ]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (m.Ω_pos hx).le (m.Ω_le x)
    (by have := m.hn; have := m.hb; omega)) m.tiny.pos.le

lemma payment {c} (h : c * m.ε ≤ 1/(16*m.C)) :
    c * m.ℓ x ≤ m.margin x := by
  rw [ℓ, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right h (pow_nonneg (m.Ω_pos hx).le _)

lemma product : 16 * (24 * m.C * m.ℓ x) ≤ m.margin x := by
  rw [← mul_assoc]
  exact m.payment hx m.tiny.product

lemma speed_payment (k) :
    m.τ * m.Ω x ^ (m.b + 5*m.n) ≤ m.margin x * m.B k x := by
  have f : Real.exp (-(2*m.C)) ≤ m.veil x := Real.exp_le_exp.mpr (m.exp_range hx).1
  calc
    _ = m.margin x * (Real.exp (-(2*m.C)) * m.ρ x * m.ℓ x ^ 4) := by
      rw [m.tiny.error, margin, ρ, ℓ, pow_add, Nat.mul_comm 5, pow_mul]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul (mul_le_mul_of_nonneg_right f (m.ρ_pos hx).le)
        (pow_le_pow_of_le_one (m.ℓ_pos hx).le (m.ℓ_one hx) (Nat.sub_le _ _))
        (pow_nonneg (m.ℓ_pos hx).le _) (m.root_pos hx).le)
      (m.margin_pos hx).le

lemma slack_nonneg : 0 ≤ m.slack x :=
  mul_nonneg (by have := m.cpos; positivity) (m.ℓ_pos hx).le

end

lemma speed_bound (hx : rad q.2 = 1) (hk : k ≤ 4) :
    ‖iteratedFDeriv ℝ k (speed m.g m.μ m.R) q‖ ≤ m.margin q.2 * m.B k q.2 :=
  ((m.test q hx).error k hk).trans (m.speed_payment hx k)

lemma allowance_nonneg (hx : rad q.2 = 1) : 0 ≤ m.allowance q :=
  add_nonneg (norm_nonneg _) (m.slack_nonneg hx)

lemma uniform : ∃ σ > 0, ∀ x, rad x = 1 → σ ≤ m.margin x := by
  have a := half_pos (pow_pos m.hδ.1 2)
  exact ⟨_, mul_pos m.coeff_pos (pow_pos a m.n), fun x hx =>
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ a.le (m.Ω_floor hx) _) m.coeff_pos.le⟩

/-! ### Log derivative of the weight -/

def gain (k : ℕ) (x w : V 3) :=
  m.L * w 2 + (m.b + ((4-k : ℕ) : ℝ) * m.n) * ((x 2 * w 2) / m.Ω x)

def logD (f : ℝ → ℝ) (c : ℝ) := HasDerivAt f (c * f 0) 0

lemma logD.mul {f g : ℝ → ℝ} {c d} (h : logD f c) (l : logD g d) :
    logD (fun t => f t * g t) (c + d) := by
  unfold logD at *
  convert! h.fun_mul l using 1
  ring

lemma logD.scale {f : ℝ → ℝ} {c} (h : logD f c) (a : ℝ) :
    logD (fun t => a * f t) c := by
  unfold logD at *
  rw [mul_left_comm]
  exact h.const_mul _

lemma logD.pow {f : ℝ → ℝ} {c} (h : logD f c) (n : ℕ) :
    logD (fun t => f t ^ n) (n * c) := by
  induction n with
  | zero => simpa only [logD, pow_zero, Nat.cast_zero, zero_mul] using hasDerivAt_const (0:ℝ) 1
  | succ n ih =>
    simp only [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact ih.mul h

lemma deriv_B {x w : V 3} (hx : rad x = 1) {f : ℝ → V 3}
    (e : f 0 = x) (df : HasDerivAt f (-w) 0) (k) :
    HasDerivAt (fun t => m.B k (f t)) (m.gain k x w * m.B k x) 0 := by
  subst x
  have dz : HasDerivAt (fun t => f t 2) (-w 2) 0 :=
    (ContinuousLinearMap.proj 2 : V 3 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt 0 df
  have a : logD (fun t => m.veil (f t)) (m.L * w 2) := by
    exact (((dz.add_const 1).const_mul (-m.L)).exp.congr_deriv (by unfold veil; ring))
  have b : logD (fun t => m.Ω (f t)) (f 0 2 * w 2 / m.Ω (f 0)) := by
    unfold logD
    dsimp only
    rw [div_mul_cancel₀ _ (m.Ω_pos hx).ne']
    exact ((((dz.fun_pow 2).const_sub 1).const_add _).div_const _).congr_deriv (by ring)
  rw [gain, add_mul (m.b : ℝ), ← add_assoc, mul_assoc _ (m.n : ℝ)]
  exact (a.mul ((b.pow m.b).scale m.ε)).mul (((b.pow m.n).scale m.ε).pow (4-k))

/-! ### Stability of payment -/

open ContinuousLinearMap

/-- What the two peak arguments need (pointwise, no derivatives of coefficients
here — variation is paid for via a common allowance). -/
structure Funded (q : Base) (h : ℝ) (w : V 3) : Prop where
  lower : m.margin q.2 ≤ h
  bunch : (m.J+5)*m.allowance q + m.margin q.2 ≤ h + m.L * w 2
  peak (k : ℕ) : (m.J+5)*m.allowance q + 4*m.margin q.2 ≤ h + m.gain k q.2 w

def charge (x : V 3) (z : ℝ) := (m.b+5*m.n) * |z| / m.Ω x

lemma charge_nonneg (hx : rad x = 1) (z) : 0 ≤ m.charge x z := by
  have := m.Ω_pos hx; unfold charge; positivity

lemma gain_charge (hx : rad x = 1) (w k) :
    m.L * w 2 - m.charge x (w 2) ≤ m.gain k x w := by
  have e : - (x 2 * w 2) ≤ |w 2| := by
    refine (neg_le_abs _).trans ?_
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (level hx)
  rw [gain, sub_eq_add_neg, add_le_add_iff_left, neg_le, ← mul_div_assoc, ← neg_div,
    ← mul_neg]
  refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left e (by positivity) |>.trans ?_)
    (m.Ω_pos hx).le
  gcongr
  exact_mod_cast (show 4-k ≤ 5 by omega)

lemma charge_move (hx : rad x = 1) {z z'}
    (h : |z-z'| ≤ m.slack x * m.Ω x) :
    m.charge x z ≤ m.charge x z' + m.margin x := by
  unfold charge
  have s : |z| ≤ |z'| + m.slack x * m.Ω x :=
    sub_le_iff_le_add'.mp ((abs_sub_abs_le_abs_sub z z').trans h)
  calc
    _ ≤ (m.b+5*m.n) * (|z'| + m.slack x * m.Ω x) / m.Ω x :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left s (by positivity)) (m.Ω_pos hx).le
    _ ≤ _ := by
      rw [mul_add, add_div, add_le_add_iff_left, ← mul_assoc, mul_div_cancel_right₀ _ (m.Ω_pos hx).ne',
        slack, ← mul_assoc]
      exact m.payment hx m.tiny.weight

lemma near_slack (hx : rad x = 1) : 2*m.C*m.ρ x ≤ m.slack x * m.Ω x := by
  rw [slack, mul_assoc (2*m.C) (m.ℓ x)]
  exact mul_le_mul_of_nonneg_left (m.ρslack hx) (by have := m.cpos; positivity)

lemma near_slack' (hx : rad x = 1) : 2*m.C*m.ρ x ≤ m.slack x :=
  (m.near_slack hx).trans (mul_le_of_le_one_right (m.slack_nonneg hx) (m.Ω_le x))

lemma trial_lower (hx : rad q.2 = 1) :
    16*m.margin q.2 ≤ toll m.g m.μ m.R q := by
  refine le_trans ?_ (m.test q hx).lower
  unfold margin Ω
  rw [div_eq_mul_inv, mul_inv]
  apply le_of_eq
  ring

lemma funded (hx : rad q.2 = 1) {h : ℝ} {w : V 3}
    (th : |h - toll m.g m.μ m.R q| ≤ 2*m.C*m.ρ q.2)
    (tw : |w 2 - wind m.g m.μ m.R q 2| ≤ 2*m.C*m.ρ q.2) :
    m.Funded q h w := by
  let t := toll m.g m.μ m.R q
  let z := wind m.g m.μ m.R q 2
  have pays : (m.J+5) * ‖fderiv ℝ (wind m.g m.μ m.R) q‖ + m.charge q.2 z ≤
      t/2 + m.L*z := (m.test q hx).dominates
  have a : -(h-t) ≤ m.margin q.2 :=
    (((neg_le_abs _).trans th).trans (m.near_slack' hx)).trans (m.payment hx m.tiny.toll)
  have b : m.L * -(w 2 - z) ≤ m.margin q.2 := by
    have e := ((neg_le_abs _).trans tw).trans (m.near_slack' hx)
    refine (mul_le_mul_of_nonneg_left e m.hL.1).trans ?_
    refine (mul_le_mul_of_nonneg_right m.hL.2 (m.slack_nonneg hx)).trans ?_
    rw [slack, ← mul_assoc]
    exact m.payment hx m.tiny.drift
  have c : m.charge q.2 (w 2) ≤ m.charge q.2 z + m.margin q.2 :=
    m.charge_move hx (tw.trans (m.near_slack hx))
  have d : (m.J+5) * m.slack q.2 ≤ m.margin q.2 := by
    rw [slack, ← mul_assoc]
    exact m.payment hx m.tiny.jac
  have e : 16*m.margin q.2 ≤ t := m.trial_lower hx
  have res : (m.J+5) * m.allowance q + 4*m.margin q.2 ≤ h + (m.L*w 2 - m.charge q.2 (w 2)) := by
    unfold allowance
    linear_combination pays + a + b + c + d + e/2
  refine ⟨by linarith only [a,e,m.margin_pos hx], ?_,
    fun k => res.trans (by gcongr; exact m.gain_charge hx w k)⟩
  linear_combination res + 3 * (m.margin_pos hx).le + m.charge_nonneg hx (w 2)

/-! ## Geometry of the tube -/

variable {r : ℝ} {a : Jet}

lemma rim_le : rim ≤ 0.16 := by unfold rim; norm_num
lemma le_stop : 0.18 ≤ stop := by unfold stop; norm_num

lemma tube_shell : shell 0.16 0.18 ⊆ shell rim stop :=
  fun _ h => ⟨rim_le.trans h.1, h.2.trans le_stop⟩

lemma tube_pos (hr : r ∈ Icc 0.16 0.18) : 0 < r := lt_of_lt_of_le (by norm_num) hr.1

lemma tube (q) (hr : r ∈ Icc 0.16 0.18) : place q r ∈ shell rim stop := by
  apply tube_shell
  change rad (sp _) ∈ Icc 0.16 0.18
  rwa [Graph.rad_place _ (tube_pos hr)]

lemma tube_R : m.R ∈ Icc 0.16 0.18 :=
  ⟨le_trans (by norm_num) m.hR.1, m.hR.2.trans (by norm_num)⟩

lemma R_pos : 0 < m.R := tube_pos m.tube_R

lemma tube_near (hx : rad x = 1) (hr : |r-m.R| ≤ m.ρ x) : r ∈ Ioo 0.16 0.18 := by
  obtain ⟨l,u⟩ := abs_le.mp (hr.trans (m.weight_small hx _))
  exact ⟨by linarith only [l,m.hR.1], by linarith only [u,m.hR.2]⟩

lemma small (hx : rad x = 1) : m.B 0 x < m.R :=
  lt_of_le_of_lt ((m.B_le hx _).trans (m.weight_small hx _)) (by linarith only [m.hR.1])

lemma regular (q) (hr : r ∈ Icc 0.16 0.18) : Regular m.g (place q r) :=
  m.setup.setup.regular _ (tube q hr)

lemma high (hx : q.2 ≠ 0) (ha : a.1 ∈ Icc 0.16 0.18) :
    ContDiffAt ℝ (m.J+5 : ℕ) (ham m.g m.μ) (q,a) :=
  cd_ham hx (tube_pos ha).ne' (m.setup.high _ (tube q ha)) (m.regular q ha).sliced

lemma cd_H (hx : q.2 ≠ 0) (ha : a.1 ∈ Icc 0.16 0.18) :
    ContDiffAt ℝ 6 (ham m.g m.μ) (q,a) :=
  (m.high hx ha).of_le (by exact_mod_cast (show 6 ≤ m.J+5 by have := m.setup.large; omega))

lemma cd_speed (hx : q.2 ≠ 0) :
    ContDiffAt ℝ (m.J+5 : ℕ) (speed m.g m.μ m.R) q := by
  rw [funext (speed_eq m.g m.μ m.R)]
  exact (m.high (a := (m.R,0)) hx m.tube_R).comp q (contDiffAt_id.prodMk contDiffAt_const)

/-! ## Reading the linearization -/

def coord (i : Fin 3) : Base →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj i : V 3 →L[ℝ] ℝ).comp (snd ..)

def fetch : ((Base × Jet) →L[ℝ] ℝ) →L[ℝ] Base :=
  (ContinuousLinearMap.apply ℝ ℝ (0,-1,0)).prod
    (ContinuousLinearMap.pi (fun i => ContinuousLinearMap.apply ℝ ℝ (0,0,coord i)))

lemma fetch_bound : ‖fetch‖ ≤ 1 := by
  refine opNorm_le_bound _ zero_le_one fun D => ?_
  rw [one_mul, Prod.norm_def]
  have g (x) (h : ‖x‖ ≤ 1) : ‖D x‖ ≤ ‖D‖ :=
    (D.le_opNorm x).trans (mul_le_of_le_one_right (norm_nonneg _) h)
  refine max_le (g (0,-1,0) (by simp [Prod.norm_mk]))
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => g (0,0,coord i) ?_)
  have e : ‖coord i‖ ≤ 1 :=
    opNorm_le_bound _ zero_le_one fun x =>
      ((norm_le_pi_norm x.2 i).trans (norm_snd_le x)).trans_eq (one_mul _).symm
  simpa [Prod.norm_mk] using e

/-- Toll-wind pair, by linearization at a jet. We reuse the time-angle
space for the pair as it has the same type. -/
def bill : Base × Jet → Base := fetch ∘ fderiv ℝ (ham m.g m.μ)

lemma bill_eq {h : ℝ} {w : V 3}
    (d : ∀ a' : Jet, fderiv ℝ (ham m.g m.μ) (q,a) (0,a') =
      -h * a'.1 + a'.2 (0,w)) :
    m.bill (q,a) = (h,w) := by
  apply Prod.ext
  · change fderiv ℝ (ham m.g m.μ) (q,a) (0,-1,0) = h
    rw [d]
    simp
  · funext i
    change fderiv ℝ (ham m.g m.μ) (q,a) (0,0,coord i) = w i
    rw [d, mul_zero, zero_add]
    rfl

lemma vertical_bill (hx : q.2 ≠ 0) (ha : a.1 ∈ Icc 0.16 0.18) :
    (∀ a' : Jet, fderiv ℝ (ham m.g m.μ) (q,a) (0,a') =
      -(m.bill (q,a)).1 * a'.1 + a'.2 (0, (m.bill (q,a)).2)) ∧
    angle q.2 ⬝ᵥ (m.bill (q,a)).2 = 0 := by
  have hp := tube_pos ha
  have d (a' : Jet) := vertical (a := a) (μ := m.μ) hx hp (m.regular q ha) a'
  simp only [neg_div] at d
  rw [m.bill_eq d]
  refine ⟨d, ?_⟩
  simp [dotProduct_smul, tangent_perp _ hp]

def idle : Jet := (m.R,0)

def pair (i : Base → Jet) (q : Base) := m.bill (q,i q)
def tithe (i : Base → Jet) (q : Base) := (m.pair i q).1
def breeze (i : Base → Jet) (q : Base) := (m.pair i q).2

structure Near (k : ℕ) (q : Base) (i : Base → Jet) : Prop where
  lo : 1 ≤ k
  hi : k ≤ 4
  unit : rad q.2 = 1
  cd : ContDiffAt ℝ k i q
  bound : jnorm k (fun y => i y - m.idle) q ≤ m.ρ q.2

lemma trial (hx : q.2 ≠ 0) :
    m.pair (fun _ => m.idle) q = (toll m.g m.μ m.R q, wind m.g m.μ m.R q) :=
  m.bill_eq (trial_deriv hx m.R_pos (m.regular q m.tube_R))

lemma cd_bill (hx : q.2 ≠ 0) (ha : a.1 ∈ Icc 0.16 0.18) :
    ContDiffAt ℝ 5 m.bill (q,a) :=
  fetch.contDiff.contDiffAt.comp _ ((m.cd_H hx ha).fderiv_right (by decide))

lemma tube_near' (hx : rad q.2 = 1) (h : ‖a - m.idle‖ ≤ m.ρ q.2) :
    a.1 ∈ Ioo 0.16 0.18 ∧ ‖a.2‖ ≤ m.ρ q.2 := by
  refine ⟨m.tube_near hx ((norm_fst_le _).trans h), ?_⟩
  simpa [idle] using (norm_snd_le _).trans h

lemma paid (hx : rad q.2 = 1) (h : ‖a - m.idle‖ ≤ m.ρ q.2) :
    ContDiffAt ℝ 5 m.bill (q,a) ∧ jnorm 5 m.bill (q,a) ≤ m.C := by
  obtain ⟨L,S⟩ := m.tube_near' hx h
  have ha := Ioo_subset_Icc_self L
  have bulk := (m.test q hx).bulk a ha (S.trans (m.ρ_one hx))
  refine ⟨m.cd_bill (unit_ne hx) ha,
    (jnorm_clm_comp_of_le_one fetch ((m.cd_H (unit_ne hx) ha).fderiv_right (by decide))
      fetch_bound).trans (jnorm_fderiv_le.trans (jnorm_le_iff.mpr bulk.jet))⟩

lemma norm_iterated_sub_const {X Y : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (hk : 1 ≤ k) (f : X → Y) (c : Y) (z : X) :
    ‖iteratedFDeriv ℝ k (fun x => f x - c) z‖ = ‖iteratedFDeriv ℝ k f z‖ := by
  cases k with
  | zero => cases hk
  | succ k =>
    rw [← norm_iteratedFDeriv_fderiv, show fderiv ℝ (fun x => f x - c) = _ from
      funext fun x => fderiv_sub_const (x := x) (f := f) (𝕜 := ℝ) c,
      norm_iteratedFDeriv_fderiv]

lemma jself (q : Base) (k) : jnorm k (fun y => y - q) q ≤ 1 := by
  cases k with
  | zero => rw [jnorm_zero]; simp
  | succ k =>
    rw [jnorm_succ', show fderiv ℝ (fun y => y - q) = fun _ => ContinuousLinearMap.id .. from
      funext fun x => (fderiv_sub_const (f := fun z => z) q).trans (fderiv_id ..)]
    simp [jnorm_const]

/-! ### Pencils of nearby jets -/

variable {i : Base → Jet}

lemma near_const (lo : 1 ≤ k) (hi : k ≤ 4)
    (hx : rad q.2 = 1) (h : ‖a-m.idle‖ ≤ m.ρ q.2) :
    m.Near k q (fun _ => a) :=
  ⟨lo, hi, hx, contDiffAt_const, (jnorm_const ..).le.trans h⟩

lemma near_idle (lo : 1 ≤ k) (hi : k ≤ 4) (hx : rad q.2 = 1) :
    m.Near k q (fun _ => m.idle) :=
  m.near_const lo hi hx (by simpa using (m.ρ_pos hx).le)

namespace Near
variable {m} (h : m.Near k q i)
include h

lemma ne : q.2 ≠ 0 := unit_ne h.unit

lemma dist : ‖i q - m.idle‖ ≤ m.ρ q.2 :=
  (norm_le_jnorm k (fun y => i y - m.idle) q).trans h.bound

lemma deriv : ‖fderiv ℝ i q‖ ≤ m.ρ q.2 := by
  rw [← fderiv_sub_const m.idle]
  exact (fderiv_le_jnorm h.lo).trans h.bound

lemma open_tube : (i q).1 ∈ Ioo 0.16 0.18 := (m.tube_near' h.unit h.dist).1

lemma tube : (i q).1 ∈ Icc 0.16 0.18 := Ioo_subset_Icc_self h.open_tube

lemma slope : ‖(i q).2‖ ≤ 1 := (m.tube_near' h.unit h.dist).2.trans (m.ρ_one h.unit)

/-- Nearby class is convex (here in line-map form). -/
lemma mix {j : Base → Jet} (g : m.Near k q j) (hr : r ∈ Icc 0 1) :
    m.Near k q (fun y => i y + r • (j y - i y)) := by
  refine ⟨h.lo, h.hi, h.unit, h.cd.add ((g.cd.sub h.cd).const_smul _), ?_⟩
  have ci : ContDiffAt ℝ k (fun y => i y - m.idle) q := h.cd.sub contDiffAt_const
  have cj : ContDiffAt ℝ k (fun y => j y - m.idle) q := g.cd.sub contDiffAt_const
  have hp := sub_nonneg.mpr hr.2
  rw [show (fun y => i y + r • (j y - i y) - m.idle) =
    fun y => (1-r) • (i y - m.idle) + r • (j y - m.idle) by
      funext y; rw [sub_smul, one_smul, smul_sub, smul_sub, smul_sub]; abel]
  refine (jnorm_fun_add (ci.const_smul (1-r)) (cj.const_smul r)).trans ?_
  rw [jnorm_fun_const_smul _ ci, jnorm_fun_const_smul _ cj, Real.norm_of_nonneg hp,
    Real.norm_of_nonneg hr.1]
  exact (add_le_add (mul_le_mul_of_nonneg_left h.bound hp)
    (mul_le_mul_of_nonneg_left g.bound hr.1)).trans_eq (by ring)

lemma five : (k : ℕ∞ω) ≤ 5 := by exact_mod_cast (Nat.le_succ_of_le h.hi)

lemma smooth {l : ℕ∞ω} (hl : l ≤ 5) (c : ContDiffAt ℝ l i q) :
    ContDiffAt ℝ l (m.pair i) q :=
  ((m.cd_bill h.ne h.tube).of_le hl).comp q (contDiffAt_id.prodMk c)

lemma one : ContDiffAt ℝ 1 (m.pair i) q :=
  (h.smooth h.five h.cd).of_le (by exact_mod_cast h.lo)

lemma high : jnorm k (m.tithe i) q ≤ 24*m.C ∧ jnorm k (m.breeze i) q ≤ 24*m.C := by
  apply max_le_iff.mp
  change max (jnorm k (fun y => (m.pair i y).1) q) (jnorm k (fun y => (m.pair i y).2) q) ≤ _
  rw [← jnorm_prod (h.smooth h.five h.cd)]
  obtain ⟨c,p⟩ := m.paid h.unit h.dist
  have high (j) (lo : 1 ≤ j) (hi : j ≤ k) :
      ‖iteratedFDeriv ℝ j (fun y => (y, i y)) q‖ ≤ (1:ℝ)^j := by
    have a : jnorm k (fun y => (y-q, i y-m.idle)) q ≤ 1 := by
      rw [jnorm_prodMk (f := fun y => y-q) (contDiffAt_id.sub contDiffAt_const)
        (h.cd.sub contDiffAt_const)]
      exact max_le (jself q k) (h.bound.trans (m.ρ_one h.unit))
    rw [← norm_iterated_sub_const lo _ (q,m.idle), one_pow]
    exact jnorm_le_iff.mp a j hi
  refine (jnorm_comp' (f := fun y => (y, i y)) (c.of_le h.five)
    (contDiffAt_id.prodMk h.cd) le_rfl high).trans ?_
  rw [one_pow, mul_one]
  exact mul_le_mul (by exact_mod_cast Nat.factorial_le h.hi)
    ((jnorm_mono (Nat.le_succ_of_le h.hi)).trans p) (jnorm_nonneg ..) (by norm_num)

end Near

/-! ### First order comparison (for variation and accuracy) -/

lemma graph_change {X Y Z : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {f : X × Y → Z} {j : X → Y} {x : X} {y : Y} {C r : ℝ}
    (hi : DifferentiableAt ℝ j x) (v : ‖j x - y‖ ≤ r) (d : ‖fderiv ℝ j x‖ ≤ r)
    (h : ∀ z, ‖z-y‖ ≤ r → ContDiffAt ℝ 2 f (x,z) ∧ jnorm 2 f (x,z) ≤ C) :
    jnorm 1 (fun u => f (u,j u) - f (u,y)) x ≤ 2*C*r := by
  have p := (norm_nonneg _).trans v
  have k := (jnorm_nonneg ..).trans (h _ v).2
  let s := {x} ×ˢ Metric.closedBall y r
  have cs : Convex ℝ s := (convex_singleton x).prod (convex_closedBall ..)
  have a : (x,y) ∈ s := ⟨rfl,Metric.mem_closedBall_self p⟩
  have b : (x,j x) ∈ s := ⟨rfl, mem_closedBall_iff_norm.mpr v⟩
  have good : ∀ z ∈ s, ContDiffAt ℝ 2 f z ∧ jnorm 2 f z ≤ C := by
    rintro ⟨_,z⟩ ⟨rfl,hz⟩
    exact h z (mem_closedBall_iff_norm.mp hz)
  have reg z hz := (good z hz).1.differentiableAt (by decide)
  have cost z hz := (fderiv_le_jnorm (by decide : 1 ≤ 2)).trans (good z hz).2
  have dist : C * ‖(x,j x)-(x,y)‖ ≤ C*r :=
    mul_le_mul_of_nonneg_left (by simpa [Prod.norm_def] using v) k
  rw [jnorm_succ' (k := 0), jnorm_zero, mul_assoc, two_mul]
  refine max_le ((cs.norm_image_sub_le_of_norm_fderiv_le reg cost a b).trans
    (dist.trans (le_add_of_nonneg_right (mul_nonneg k p)))) ?_
  let D := fderiv ℝ f
  have lip : ‖D (x,j x)-D (x,y)‖ ≤ C*r :=
    (cs.norm_image_sub_le_of_norm_fderiv_le
      (fun z hz => ((good z hz).1.fderiv_right (m := 1) (by decide)).differentiableAt_one)
      (fun z hz => (fderiv_le_jnorm le_rfl).trans (jnorm_fderiv_le.trans (good z hz).2))
      a b).trans dist
  have der := ((reg _ b).hasFDerivAt.comp x ((hasFDerivAt_id x).prodMk hi.hasFDerivAt)).sub
    ((reg _ a).hasFDerivAt.comp x ((hasFDerivAt_id x).prodMk (hasFDerivAt_const y x)))
  refine le_trans (le_of_eq (congrArg _ der.fderiv)) ?_
  refine opNorm_le_bound _ (by positivity) fun u => ?_
  rw [add_mul]
  change ‖D (x,j x) (u,fderiv ℝ j x u) - D (x,y) (u,0)‖ ≤ _
  refine (norm_sub_le_norm_sub_add_norm_sub _ (D (x,j x) (u,0)) _).trans (add_le_add ?_ ?_)
  · rw [← map_sub, mul_assoc]
    refine ((D _).le_of_opNorm_le (cost _ b) _).trans (mul_le_mul_of_nonneg_left ?_ k)
    simpa [Prod.norm_def] using le_of_opNorm_le _ d u
  · simpa [Prod.norm_def] using le_of_opNorm_le _ lip (u,0)

namespace Near
variable {m} (h : m.Near k q i)
include h

lemma compare :
    jnorm 1 (fun y => m.pair i y - m.pair (fun _ => m.idle) y) q ≤ 2*m.C*m.ρ q.2 := by
  refine graph_change (f := m.bill)
    (h.cd.differentiableAt (by exact_mod_cast (Nat.ne_zero_of_lt h.lo)))
    h.dist h.deriv (fun z hz => ?_)
  obtain ⟨c,p⟩ := m.paid h.unit hz
  exact ⟨c.of_le (by decide), (jnorm_mono (by decide)).trans p⟩

lemma funded : m.Funded q (m.tithe i q) (m.breeze i q) := by
  have d := (norm_le_jnorm _ _ _).trans h.compare
  rw [m.trial h.ne] at d
  exact m.funded h.unit ((norm_fst_le _).trans d)
    (((norm_le_pi_norm _ _).trans (norm_snd_le _)).trans d)

lemma variation : ‖fderiv ℝ (m.breeze i) q‖ ≤ m.allowance q := by
  let j : Base → Jet := fun _ => m.idle
  have c := h.one
  have d : ContDiffAt ℝ 1 (m.pair j) q := (m.near_idle h.lo h.hi h.unit).one
  have eq : wind m.g m.μ m.R =ᶠ[𝓝 q] m.breeze j := by
    filter_upwards [continuousAt_snd.eventually_ne h.ne] with y hy using
      (congrArg Prod.snd (m.trial hy)).symm
  rw [allowance, eq.fderiv_eq, add_comm]
  refine (norm_le_norm_sub_add _ _).trans (add_le_add_left ?_ _)
  rw [← fderiv_sub]
  · refine (fderiv_le_jnorm le_rfl).trans (le_trans ?_ (m.near_slack' h.unit))
    exact ((le_max_right _ _).trans (jnorm_prod (c.sub d)).ge).trans h.compare
  · exact c.snd.differentiableAt_one
  · exact d.snd.differentiableAt_one

lemma tangent : q.2 ⬝ᵥ m.breeze i q = 0 := by
  simpa only [angle_eq h.unit] using! (m.vertical_bill h.ne h.tube).2

end Near

lemma smooth_jet {u : Base → ℝ} {l n : ℕ∞ω} (c : ContDiffAt ℝ n u q)
    (hl : l+1 ≤ n) :
    ContDiffAt ℝ l (jet u) q :=
  (c.of_le ((le_self_add).trans hl)).prodMk (c.fderiv_right hl)

lemma near_jet {u : Base → ℝ} (hx : rad q.2 = 1)
    (lo : 1 ≤ k) (hi : k ≤ 4)
    (c : ContDiffAt ℝ (k+1) u q) (b : Bounds m.B m.R u (k+1)) :
    m.Near k q (jet u) := by
  have w : jnorm (k+1) (offset m.R u) q ≤ m.ρ q.2 :=
    jnorm_le_iff.mpr fun i h => (b hx i h).trans (m.B_le hx i)
  have s := smooth_jet c le_rfl
  refine ⟨lo, hi, hx, s, ?_⟩
  rw [jnorm_prod (s.sub contDiffAt_const)]
  refine max_le ((jnorm_mono (Nat.le_succ k)).trans w) ?_
  simpa [jet, idle, funext (d_offset m.R u)] using (jnorm_fderiv_le.trans w)

end Kit

/-!
# Differentiating through the degeneracy

A priori fourth order estimates for HJ solutions, by a peak argument.

We use mean value along interpolations in the jet variable. One must avoid
charging an uncontrolled derivative in the resulting commutators. Thus first
interpolate between jets that agree to order zero, and separately between
jets constant in the base. More precisely, do both interpolations in tandem,
and use scalar mean value after testing (so the resulting transport operator
is a genuine linearization).

Here is the interpolation (`pen`). Write a(y) = jet u y, j for the trial
jet, and at each y let

    i₁(r) = a(q) + r (a(y) − a(q)),       i₀(r) = a(q) + r (j − a(q)),

and

    pen(r,y) = F(y,i₁(r)) − F(y,i₀(r)),

where F = the operator (time part minus H) at a jet. Thus
pen(0,y) = 0 and pen(1,y) = (1−s) speed(y). Differentiating in r gives

    P(v,h) + P(Dv,V),

where h and V=e−(0,w) are the coefficients read at these intermediate
jets, and P uses the appropriate pairing (multiplication or evaluation):

    P(f,b)(y) = ⟨f(y) − f(q), b₁(y)⟩ + ⟨f(q), b₀(y)⟩.

Taking k derivatives at q, we split P into the leading part with frozen
b (b₁ at q if k>0; else b₀) and a `remainder`. Every term of the latter
differentiates b at least once, and if all derivatives hit b, it's b₀,
coming from i₀ (constant in y). Thus no uncontrolled derivatives enter!
After the generic Leibniz estimate, we estimate these errors (`low_cost`,
`high_cost`); note also that in the second remainder, when one derivative
hits the coefficient and the rest hit Dv, we must use first-order variation,
not a coarse uniform bound. For all other costs we benefit from an extra factor
of ℓ for using a lower derivative of v than k.

We apply this to the scalar `reading` (k-th derivative of pen at q, tested
by the norming functional). Thus its r-derivative consists of the leading
term whose price we know from peak contact, plus the controlled errors; now
it's enough to use scalar mean value on the unit interval.
-/

namespace Kit

open ContinuousLinearMap

variable {X Y Z : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {x : X} {k : ℕ}

/-! ## Commuting derivatives -/

lemma schwarz {f : X → Y} (c : ContDiffAt ℝ 2 f x) (v : X) :
    fderiv ℝ (fun y => fderiv ℝ f y v) x = fderiv ℝ (fderiv ℝ f) x v := by
  have d := (c.fderiv_right (by decide : (1:ℕ∞ω)+1 ≤ 2)).differentiableAt_one
  apply ContinuousLinearMap.ext
  intro w
  have h := ((ContinuousLinearMap.apply ℝ Y v).hasFDerivAt.comp x d.hasFDerivAt).fderiv
  exact (DFunLike.congr_fun h w).trans (c.isSymmSndFDerivAt (by simp) w v)

lemma commute {f : X → Y} (c : ContDiffAt ℝ (k+1) f x) (v : X) :
    iteratedFDeriv ℝ k (fun y => fderiv ℝ f y v) x =
      fderiv ℝ (iteratedFDeriv ℝ k f) x v := by
  induction k generalizing x with
  | zero =>
    simp only [iteratedFDeriv_zero_eq_comp, LinearIsometryEquiv.comp_fderiv]
    rfl
  | succ k ih =>
    have a : ContDiffAt ℝ (k+1) f x := c.of_le (by exact_mod_cast (Nat.le_succ _))
    have e := (a.eventually (by simp)).mono fun y hy => ih hy
    simp only [iteratedFDeriv_succ_eq_comp_left, LinearIsometryEquiv.comp_fderiv, Function.comp_apply]
    rw [EventuallyEq.fderiv_eq e, schwarz (c.iteratedFDeriv_right (by
      simp only [Nat.cast_succ]; apply le_of_eq; ring))]
    rfl

lemma pullback (L : X →L[ℝ] Y) {f : Y → Z} (c : ContDiffAt ℝ k f (L x)) :
    iteratedFDeriv ℝ k (f ∘ L) x =
    ContinuousMultilinearMap.compContinuousLinearMapL (fun _ => L) (iteratedFDeriv ℝ k f (L x)) := by
  exact iteratedFDeriv_comp_clm L c

variable {F : ℝ × X → Y} {r : ℝ}

lemma fiber (c : ContDiffAt ℝ k F (r,x)) :
    iteratedFDeriv ℝ k (fun y => F (r,y)) x =
    ContinuousMultilinearMap.compContinuousLinearMapL (fun _ => inr ..)
      (iteratedFDeriv ℝ k F (r,x)) := by
  have e (y : X) : ((r,0) : ℝ × X) + inr ℝ ℝ X y = (r,y) := by simp
  have d : ContDiffAt ℝ k (fun z => F ((r,0)+z)) (inr ℝ ℝ X x) :=
    (show ContDiffAt ℝ k F ((r,0)+inr ℝ ℝ X x) from (e x).symm ▸ c).comp _
    (contDiffAt_const.add contDiffAt_id)
  rw [show (fun y => F (r,y)) = (fun z => F ((r,0)+z)) ∘ inr ℝ ℝ X by simp [Function.comp_def],
    pullback _ d, iteratedFDeriv_comp_add_left, e]

/-- Differentiate an iterated derivative in a parameter. -/
lemma param (c : ContDiffAt ℝ (k+1) F (r,x)) {D : X → Y}
    (d : ∀ᶠ y in 𝓝 x, HasDerivAt (fun s => F (s,y)) (D y) r) :
    HasDerivAt (fun s => iteratedFDeriv ℝ k (fun y => F (s,y)) x)
      (iteratedFDeriv ℝ k D x) r := by
  have h (y : X) : HasDerivAt (fun s => (s,y)) (1,0) r := (hasDerivAt_id' r).prodMk (hasDerivAt_const r y)
  have a := c.eventually (by simp)
  have e : D =ᶠ[𝓝 x] (fun y => fderiv ℝ F (r,y) (1,0)) := by
    filter_upwards [d, (continuousAt_const.prodMk_nhds continuousAt_id).eventually a]
      with y dy cy using dy.unique ((cy.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt r (h y))
  rw [(e.iteratedFDeriv ℝ k).eq_of_nhds,
    fiber ((c.fderiv_right le_rfl).clm_apply contDiffAt_const), commute c]
  refine (ContinuousLinearMap.hasFDerivAt _ |>.comp_hasDerivAt r (((c.iteratedFDeriv_right
    (add_comm 1 (k:ℕ∞ω)).le).differentiableAt_one.hasFDerivAt).comp_hasDerivAt r (h x))).congr_of_eventuallyEq ?_
  filter_upwards [(h x).continuousAt.eventually a] with s cs using fiber (cs.of_le le_self_add)

/-! ## Two-piece operator error

True labels the piece with vanishing input value; false the piece with constant input.
The leading coefficient comes from true for positive order and false for order zero.
-/

def piece : ℕ → Bool
  | 0 => false
  | _+1 => true

def remainder (L : Y →L[ℝ] Z →L[ℝ] ℝ) (f : X → Y) (b : Bool → X → Z)
    (x : X) (k : ℕ) : X → ℝ :=
  (fun y => L (f y - f x) (b true y - b (piece k) x)) +
  (fun y => L (f x) (b false y - b (piece k) x))

lemma disjoint (f : X → Y) (i : ℕ) (m : Bool → ℝ) :
    ‖iteratedFDeriv ℝ i (fun y => f y - f x) x‖ * m true +
    ‖iteratedFDeriv ℝ i (fun _ => f x) x‖ * m false =
    ‖iteratedFDeriv ℝ i f x‖ * m (piece i) := by
  cases i with
  | zero => simp [piece]
  | succ i =>
    rw [norm_iterated_sub_const (Nat.succ_pos i)]
    simp [piece, iteratedFDeriv_succ_const]

structure LimitAt (k : ℕ) (x : X) (f : X → ℝ) (p : ℝ) : Prop where
  cd : ContDiffAt ℝ k f x
  cost : ‖iteratedFDeriv ℝ k f x‖ ≤ p

lemma remainder_bound {L : Y →L[ℝ] Z →L[ℝ] ℝ} {f : X → Y} {b : Bool → X → Z} {p : ℝ}
    (hk : k ≤ 4) (hp : 0 ≤ p) (hL : ‖L‖ ≤ 1) (cf : ContDiffAt ℝ k f x)
    (cb : ∀ i, ContDiffAt ℝ k (b i) x)
    (cost : ∀ i j : ℕ, i+j=k → 0 < j →
      ‖iteratedFDeriv ℝ i f x‖ * ‖iteratedFDeriv ℝ j (b (piece i)) x‖ ≤ p) :
    LimitAt k x (remainder L f b x k) (16 * p) := by
  have d (n) : ContDiffAt ℝ k (fun y => b n y - b (piece k) x) x :=
    (cb n).sub contDiffAt_const
  have t : ContDiffAt ℝ k (fun y => f y - f x) x := cf.sub contDiffAt_const
  have s : ContDiffAt ℝ k (fun _ => f x) x := contDiffAt_const
  have op {g : X → Y} {w : X → Z} (a : ContDiffAt ℝ k g x) (c : ContDiffAt ℝ k w x) :
      ContDiffAt ℝ k (fun y => L (g y) (w y)) x :=
    (L.contDiff.contDiffAt.comp _ a).clm_apply c
  refine ⟨(op t (d true)).add (op s (d false)), ?_⟩
  rw [remainder, iteratedFDeriv_add_apply (op t (d true)) (op s (d false))]
  refine ((norm_add_le ..).trans (add_le_add
    (norm_iteratedFDeriv_bilinear_le L t (d true))
    (norm_iteratedFDeriv_bilinear_le L s (d false)))).trans ?_
  rw [← mul_add, ← Finset.sum_add_distrib]
  refine (mul_le_of_le_one_left (by positivity) hL).trans ?_
  have e : ∑ i ∈ Finset.range (k+1), (k.choose i : ℝ) ≤ 16 := by
    exact_mod_cast (Nat.sum_range_choose k).le.trans (Nat.pow_le_pow_right (by decide) hk)
  apply le_trans _ (mul_le_mul_of_nonneg_right e hp)
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [mul_assoc, mul_assoc, ← mul_add, disjoint f i (fun n =>
    ‖iteratedFDeriv ℝ (k-i) (fun y => b n y - b (piece k) x) x‖)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rcases (Nat.le_of_lt_succ (Finset.mem_range.mp hi)).eq_or_lt with rfl|hlt
  · rw [Nat.sub_self, norm_iteratedFDeriv_zero, sub_self, norm_zero, mul_zero]; exact hp
  · rw [norm_iterated_sub_const (show 0 < k-i by omega)]
    exact cost i (k-i) (by omega) (by omega)

/-! ## The peak -/

variable (m : Kit)

def time : Base := (m.μ⁻¹,0)
def along (w : V 3) : Base := m.time - (0,w)

structure Peak where
  u : Base → ℝ
  q : Base
  k : ℕ
  φ : (Base [×k]→L[ℝ] ℝ) →L[ℝ] ℝ
  smooth : ContDiffAt ℝ 6 u q
  bounds : Bounds m.B m.R u 4
  unit : rad q.2 = 1
  hk : k ≤ 4
  norm : ‖φ‖ ≤ 1
  hit : φ (iteratedFDeriv ℝ k (offset m.R u) q) = m.B k q.2

namespace Peak
variable {m} (p : Peak m)

def v := offset m.R p.u
def slope := fderiv ℝ p.v
def bar := m.B p.k p.q.2
def allowance := m.allowance p.q
def margin := m.margin p.q.2

lemma bar_pos : 0 < p.bar := m.B_pos p.unit _
lemma margin_pos : 0 < p.margin := m.margin_pos p.unit
lemma allowed : 0 ≤ p.allowance := m.allowance_nonneg p.unit

lemma four : (p.k : ℕ∞ω) ≤ 4 := by exact_mod_cast p.hk
lemma five : (p.k : ℕ∞ω) + 1 ≤ 5 :=
  (add_le_add_left p.four 1).trans (by decide)

lemma cd : ContDiffAt ℝ (p.k+1) p.v p.q :=
  cd_offset (p.smooth.of_le (p.five.trans (by decide))) _

lemma cd_slope : ContDiffAt ℝ 5 p.slope p.q :=
  (cd_offset p.smooth _).fderiv_right (by decide)

lemma lower {i} (hi : i < p.k) :
    ‖iteratedFDeriv ℝ i p.v p.q‖ ≤ m.ℓ p.q.2 * p.bar :=
  (p.bounds p.unit i (hi.le.trans p.hk)).trans (m.B_ratio p.unit p.hk hi)

lemma test_le (z) : |p.φ z| ≤ ‖z‖ :=
  (p.φ.le_opNorm z).trans (mul_le_of_le_one_left (norm_nonneg _) p.norm)

def leading (h : ℝ) (w : V 3) : Base → ℝ :=
  h • p.v + fun y => p.slope y (m.along w)

lemma cd_flow (w : V 3) :
    ContDiffAt ℝ p.k (fun y => p.slope y (m.along w)) p.q :=
  (p.cd.fderiv_right le_rfl).clm_apply contDiffAt_const

lemma cd_leading (h w) : ContDiffAt ℝ p.k (p.leading h w) p.q :=
  ((p.cd.of_le le_self_add).const_smul h).add (p.cd_flow w)

lemma ne : p.q.2 ≠ 0 := unit_ne p.unit

lemma curve {w} (ortho : p.q.2 ⬝ᵥ w = 0) :
    ∃ y : ℝ → Base, y 0 = p.q ∧ (∀ t, rad (y t).2 = 1) ∧ HasDerivAt y (m.along w) 0 := by
  have line {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T] (a b : T) :
      HasDerivAt (fun t => a + t • b) b (0:ℝ) := by
    simpa only [one_smul] using! ((hasDerivAt_id' (0:ℝ)).smul_const b).const_add a
  have der : HasDerivAt (fun t => angle (p.q.2 + t • -w)) (-w) (0:ℝ) := by
    refine ((contDiffAt_angle ?_).differentiableAt_one.hasFDerivAt.comp_hasDerivAt 0
      (line p.q.2 (-w))).congr_deriv ?_
    · simpa using p.ne
    simp [fderiv_angle p.ne, p.unit, angle_eq p.unit, ortho]
  have e : m.along w = (m.μ⁻¹,-w) := by simp [along, time]
  rw [e]
  exact ⟨_, by simp [angle_eq p.unit], fun _ => rad_angle _,
    (line p.q.1 m.μ⁻¹).prodMk der⟩

lemma contact {w} (ortho : p.q.2 ⬝ᵥ w = 0) :
    p.φ (fderiv ℝ (iteratedFDeriv ℝ p.k p.v) p.q (m.along w)) = m.gain p.k p.q.2 w * p.bar := by
  obtain ⟨y,e,unit,dy⟩ := p.curve ortho
  let gap := fun t => p.φ (iteratedFDeriv ℝ p.k p.v (y t)) - m.B p.k (y t).2
  have g : IsLocalMax gap 0 := by
    refine Eventually.of_forall fun t => ?_
    unfold gap v
    rw [e, p.hit, sub_self, sub_nonpos]
    exact ((le_abs_self _).trans (p.test_le _)).trans (p.bounds (unit t) _ p.hk)
  have hd := (p.cd.iteratedFDeriv_right (add_comm 1 (p.k:ℕ∞ω)).le).differentiableAt_one.hasFDerivAt
  have hd' : HasDerivAt (fun t => (y t).2) (-w) 0 :=
    ((snd ℝ ℝ (V 3)).hasFDerivAt.comp_hasDerivAt 0 dy).congr_deriv (by simp [along, time])
  apply sub_eq_zero.mp
  apply g.hasDerivAt_eq_zero
  exact (p.φ.hasFDerivAt.comp_hasDerivAt 0
    ((show HasFDerivAt _ _ (y 0) by rw [e]; exact hd).comp_hasDerivAt 0 dy)).sub
    (m.deriv_B p.unit (congrArg Prod.snd e) hd' p.k)

def probe (f : Base → ℝ) := p.φ (iteratedFDeriv ℝ p.k f p.q)

lemma leading_price {h w} (paid : m.Funded p.q h w) (ortho : p.q.2 ⬝ᵥ w = 0) :
    (16 * p.allowance + 4 * p.margin) * p.bar ≤ p.probe (p.leading h w) := by
  have j : (16:ℝ) ≤ m.J + 5 := by
    exact_mod_cast (show 16 ≤ m.J+5 by have := m.setup.large; omega)
  have hpay : 16 * p.allowance + 4 * p.margin ≤ h + m.gain p.k p.q.2 w :=
    (add_le_add_left (mul_le_mul_of_nonneg_right j p.allowed) _).trans (paid.peak p.k)
  apply (mul_le_mul_of_nonneg_right hpay p.bar_pos.le).trans_eq
  have c := p.cd.of_le le_self_add
  have cm : ContDiffAt ℝ p.k (h • p.v) p.q := c.const_smul h
  rw [probe, leading, iteratedFDeriv_add_apply cm (p.cd_flow w), map_add, slope, commute p.cd,
    iteratedFDeriv_const_smul_apply c, map_smul, p.contact ortho, add_mul, v, p.hit]
  rfl

/-! ## Pencils -/

def tip : Bool → Base → Jet
  | true => jet p.u
  | false => fun _ => m.idle

def rank : Bool → ℕ
  | true => 3
  | false => 4

def path (r : ℝ) (b : Bool) (y : Base) :=
  jet p.u p.q + r • (p.tip b y - jet p.u p.q)

def h (r : ℝ) (b : Bool) := m.tithe (p.path r b)
def w (r : ℝ) (b : Bool) := m.breeze (p.path r b)

lemma cd_path (b : Bool) (r : ℝ) :
    ContDiffAt ℝ 5 (fun z => p.path z.1 b z.2) (r,p.q) := by
  have c : ContDiffAt ℝ 5 (p.tip b) p.q := by
    cases b
    · exact contDiffAt_const
    · exact smooth_jet p.smooth (by decide)
  exact contDiffAt_const.add (contDiffAt_fst.smul ((c.comp (r,p.q) contDiffAt_snd).sub contDiffAt_const))

lemma rank_ok {i j : ℕ} (e : i+j=p.k) : j ≤ rank (piece i) := by
  have := p.hk
  cases i
  · change j ≤ 4; omega
  · change j ≤ 3; omega

section
variable (hr : r ∈ Icc 0 1)
include hr

lemma near (b : Bool) : m.Near (rank b) p.q (p.path r b) := by
  have n := m.near_jet (k := 3) p.unit (by decide) (by decide)
    (p.smooth.of_le (by decide)) p.bounds
  have t : m.Near (rank b) p.q (p.tip b) := by
    cases b
    · exact m.near_idle (by decide) (by decide) p.unit
    · exact n
  exact (m.near_const t.lo t.hi p.unit n.dist).mix t hr

lemma cd_pair (b : Bool) :
    ContDiffAt ℝ p.k (m.pair (p.path r b)) p.q :=
  ((p.near hr b).smooth le_rfl
    ((p.cd_path b r).comp p.q (contDiffAt_const.prodMk contDiffAt_id))).of_le
      (p.four.trans (by decide))

end

/-! ## Estimating the errors -/

def eval : (Base →L[ℝ] ℝ) →L[ℝ] V 3 →L[ℝ] ℝ :=
  (compL ℝ _ _ _).flip (inr ..)

lemma eval_norm : ‖eval‖ ≤ 1 := by
  refine opNorm_le_bound _ zero_le_one fun l => ?_
  rw [one_mul]
  refine opNorm_le_bound _ (norm_nonneg _) fun x => ?_
  simpa using! l.le_opNorm (0,x)

def low (r : ℝ) := remainder (mul ℝ ℝ) p.v (p.h r) p.q p.k
def high (r : ℝ) := remainder eval p.slope (p.w r) p.q p.k

def small := m.ℓ p.q.2 * p.bar * (24*m.C)

lemma floor_nonneg : 0 ≤ m.ℓ p.q.2 * p.bar :=
  mul_nonneg (m.ℓ_pos p.unit).le p.bar_pos.le

lemma small_nonneg : 0 ≤ p.small :=
  mul_nonneg p.floor_nonneg (by have := m.cpos; positivity)

lemma small_cost : 16 * p.small ≤ p.margin * p.bar :=
  (le_of_eq (by unfold small; ring)).trans
    (mul_le_mul_of_nonneg_right (m.product p.unit) p.bar_pos.le)

lemma low_cost (hr : r ∈ Icc 0 1) : LimitAt p.k p.q (p.low r) (16*p.small) := by
  refine remainder_bound p.hk p.small_nonneg (opNorm_mul_le ..) (p.cd.of_le le_self_add)
    (fun b => (p.cd_pair hr b).fst) fun i j e pos => ?_
  exact mul_le_mul (p.lower (by omega))
    (jnorm_le_iff.mp (p.near hr (piece i)).high.1 j (p.rank_ok e))
    (norm_nonneg _) p.floor_nonneg

lemma high_cost (hr : r ∈ Icc 0 1) :
    LimitAt p.k p.q (p.high r) (16*(p.small + p.bar*p.allowance)) := by
  have pay := mul_nonneg p.bar_pos.le p.allowed
  refine remainder_bound p.hk (add_nonneg p.small_nonneg pay) eval_norm
    (p.cd.fderiv_right le_rfl) (fun b => (p.cd_pair hr b).snd) fun i j e pos => ?_
  have n := p.near hr (piece i)
  rw [slope, norm_iteratedFDeriv_fderiv]
  by_cases hj : j = 1
  · subst j
    rw [norm_iteratedFDeriv_one, e]
    exact (mul_le_mul (p.bounds p.unit _ p.hk) n.variation (norm_nonneg _) p.bar_pos.le).trans
      (le_add_of_nonneg_left p.small_nonneg)
  · apply le_trans _ (le_add_of_nonneg_right pay)
    exact mul_le_mul (p.lower (by omega))
      (jnorm_le_iff.mp n.high.2 j (p.rank_ok e)) (norm_nonneg _) p.floor_nonneg

def main (r : ℝ) := p.leading (p.h r (piece p.k) p.q) (p.w r (piece p.k) p.q)

def rate (r : ℝ) := p.main r + p.low r - p.high r

lemma rate_price (hr : r ∈ Icc 0 1) :
    p.margin * p.bar < p.probe (p.rate r) := by
  have n := p.near hr (piece p.k)
  have a : (16 * p.allowance + 4 * p.margin) * p.bar ≤ p.probe (p.main r) :=
    p.leading_price n.funded n.tangent
  have l := p.low_cost hr
  have h := p.high_cost hr
  have b := neg_le_abs _ |>.trans ((p.test_le _).trans l.cost)
  have c := le_abs_self _ |>.trans ((p.test_le _).trans h.cost)
  have d : ContDiffAt ℝ p.k (p.main r) p.q := p.cd_leading _ _
  have e : ContDiffAt ℝ p.k (p.main r + p.low r) p.q := d.add l.cd
  rw [rate, probe, iteratedFDeriv_sub_apply e h.cd, iteratedFDeriv_add_apply d l.cd,
    map_sub, map_add]
  rw [probe] at a
  linear_combination a + b + c + 2 * p.small_cost + mul_pos p.margin_pos p.bar_pos

/-! ## Mean value -/

def sample (b : Bool) (z : ℝ × Base) := ham m.g m.μ (z.2, p.path z.1 b z.2)
def pen (z : ℝ × Base) :=
  z.1 * p.slope z.2 m.time + p.sample false z - p.sample true z

lemma cd_pen (hr : r ∈ Icc 0 1) :
    ContDiffAt ℝ (p.k+1) p.pen (r,p.q) := by
  apply ContDiffAt.of_le _ p.five
  have s (b) : ContDiffAt ℝ 5 (p.sample b) (r,p.q) :=
    ((m.cd_H p.ne (p.near hr b).tube).of_le (by decide)).comp (r,p.q)
      (contDiffAt_snd.prodMk (p.cd_path b r))
  exact ((contDiffAt_fst.mul
    ((p.cd_slope.comp (r,p.q) contDiffAt_snd).clm_apply contDiffAt_const)).add (s _)).sub (s _)

def flow (r : ℝ) (b : Bool) (y : Base) (a : Jet) :=
  -p.h r b y * a.1 + a.2 (0,p.w r b y)

lemma der_sample (hr : r ∈ Icc 0 1) (b) :
    ∀ᶠ y in 𝓝 p.q, HasDerivAt (fun t => p.sample b (t,y))
      (p.flow r b y (p.tip b y - jet p.u p.q)) r := by
  have n := p.near hr b
  filter_upwards [continuousAt_snd.eventually_ne p.ne,
    n.cd.continuousAt.fst (Ioo_mem_nhds n.open_tube.1 n.open_tube.2)] with y ne tube
  have z : (p.path r b y).1 ∈ Icc 0.16 0.18 := Ioo_subset_Icc_self tube
  have d : HasDerivAt (fun t => p.path t b y) (p.tip b y - jet p.u p.q) r :=
    (((hasDerivAt_id' r).smul_const _).const_add _).congr_deriv (one_smul ..)
  have e : HasDerivAt (fun t => (y,p.path t b y)) (0,p.tip b y - jet p.u p.q) r :=
    (hasDerivAt_const r y).prodMk d
  exact (((m.cd_H ne z).differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt r
    e).congr_deriv ((m.vertical_bill ne z).1 _)

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
lemma expand (L : Y →L[ℝ] Z →L[ℝ] ℝ) (f : X → Y) (b : Bool → X → Z)
    (x y : X) (k : ℕ) :
    remainder L f b x k y =
      L (f y - f x) (b true y) + L (f x) (b false y) - L (f y) (b (piece k) x) := by
  simp only [remainder, Pi.add_apply, map_sub, sub_apply]
  abel

lemma rate_eq (y : Base) :
    p.slope y m.time + p.flow r false y (p.tip false y - jet p.u p.q) -
      p.flow r true y (p.tip true y - jet p.u p.q) = p.rate r y := by
  have e (x) : jet p.u x - m.idle = (p.v x, p.slope x) := by
    rw [slope, v, d_offset, jet, idle, Prod.mk_sub_mk, sub_zero]
    rfl
  have ev (l x) : eval l x = l (0,x) := rfl
  rw [tip, tip, ← neg_sub _ m.idle, ← sub_sub_sub_cancel_right (jet p.u y) _ m.idle, e, e,
    rate, Pi.sub_apply, Pi.add_apply, low, high, expand, expand, main, leading, Pi.add_apply,
    Pi.smul_apply, along, map_sub]
  simp only [ev, mul_apply', flow, Prod.fst_neg, Prod.snd_neg, Prod.fst_sub, Prod.snd_sub, neg_apply,
    smul_eq_mul]
  ring

def reading (r : ℝ) := p.probe (fun y => p.pen (r,y))

lemma mean (hr : r ∈ Icc 0 1) : HasDerivAt p.reading (p.probe (p.rate r)) r := by
  apply p.φ.hasFDerivAt.comp_hasDerivAt r
  refine param (p.cd_pen hr) ?_
  filter_upwards [p.der_sample hr false, p.der_sample hr true] with y f t
  rw [← p.rate_eq, ← one_mul (p.slope y m.time)]
  exact (((hasDerivAt_id' r).mul_const (p.slope y m.time)).add f).sub t

lemma reading_lower : p.margin * p.bar < p.reading 1 := by
  have e : p.reading 0 = 0 := by
    simp [reading, pen, probe, sample, path]
  obtain ⟨r,hr,d⟩ := exists_hasDerivAt_eq_slope p.reading (fun r => p.probe (p.rate r))
    zero_lt_one (fun _ h => (p.mean h).continuousAt.continuousWithinAt)
    (fun _ h => p.mean (Ioo_subset_Icc_self h))
  rw [e, sub_zero, sub_zero, div_one] at d
  exact (p.rate_price (Ioo_subset_Icc_self hr)).trans_eq d

lemma impossible {s : ℝ} (hs : s ∈ Icc 0 1)
    (eqn : ∀ ⦃y : Base⦄, y.2 ≠ 0 → fderiv ℝ p.u y m.time =
      ham m.g m.μ (y, jet p.u y) - s * speed m.g m.μ m.R y) : False := by
  have e : (fun y => p.pen (1,y)) =ᶠ[𝓝 p.q] (1-s) • speed m.g m.μ m.R := by
    filter_upwards [continuousAt_snd.eventually_ne p.ne] with y ne
    simp only [pen, one_mul, sample, path, one_smul, add_sub_cancel, tip, idle, slope, v,
      d_offset, eqn ne, Pi.smul_apply, smul_eq_mul, speed_eq]
    ring
  have c : ContDiffAt ℝ p.k _ _ := (m.cd_speed p.ne).of_le
    (by exact_mod_cast (show p.k ≤ m.J + 5 by have := p.hk; omega))
  apply p.reading_lower.not_ge
  rw [reading, probe, (e.iteratedFDeriv ℝ p.k).eq_of_nhds, iteratedFDeriv_const_smul_apply c]
  refine ((le_abs_self _).trans (p.test_le _)).trans ?_
  rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hs.2)]
  exact (mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ hs.1)).trans
    (m.speed_bound p.unit p.hk)

end Peak

theorem exclude {u : Base → ℝ} {s : ℝ} (hs : s ∈ Icc 0 1)
    (c : Smooth 6 u) (b : Bounds m.B m.R u 4)
    (eqn : ∀ ⦃y : Base⦄, y.2 ≠ 0 → fderiv ℝ u y (m.μ⁻¹,0) =
      ham m.g m.μ (y, jet u y) - s * speed m.g m.μ m.R y)
    {q : Base} (unit : rad q.2 = 1) (k) (hk : k ≤ 4) :
    ‖iteratedFDeriv ℝ k (offset m.R u) q‖ < m.B k q.2 := by
  apply lt_of_le_of_ne (b unit k hk)
  intro hit
  obtain ⟨φ,n,e⟩ := exists_dual_vector'' ℝ (iteratedFDeriv ℝ k (offset m.R u) q)
  let p : m.Peak := ⟨u,q,k,φ,c (unit_ne unit),b,unit,hk,n,e.trans hit⟩
  exact p.impossible hs eqn

end Kit

/-!
# Strict bunching and solving
-/

namespace Kit
open SmoothBranching.Extensions

open Function (Periodic)

variable (m : Kit) {q : Base} {s r : ℝ} {a : Jet}

/-! ## The artificial deformation -/

open _root_.Matrix

def shear (x : V 3) : Mat 4 4 :=
  1 + vecMulVec (tx 0 x) (Pi.single 0 1)

lemma shear_time (x v) : (shear x *ᵥ v) 0 = v 0 := by
  simp [shear, add_mulVec, vecMulVec_mulVec]

lemma shear_det (x) : (shear x).det ≠ 0 := by
  apply mulVec_injective_iff_det_ne.mp
  intro u v h
  have e : u 0 = v 0 := by simpa only [shear_time] using congrFun h 0
  simpa [shear, add_mulVec, vecMulVec_mulVec, e] using h

lemma shear_sliced {g} (h : Sliced g) (x) : Sliced (pull g (shear x)) :=
  h.pull_of_zero (shear_det x) (fun v hv => (shear_time x v).trans hv)

lemma shear_ham {g} (h : Sliced g) (x n) :
    Bichar.ham (pull g (shear x)) n = Bichar.ham g n - n ⬝ᵥ x := by
  have e (v) : (shear x)ᵀ *ᵥ v = v + (tx 0 x ⬝ᵥ v) • Pi.single 0 1 := by
    rw [shear, transpose_add, transpose_one, transpose_vecMulVec, add_mulVec, one_mulVec,
      vecMulVec_mulVec, op_smul_eq_smul]
  have d := minSpeed_pull (shear_det x) g (Pi.single 0 1) (tx 0 n)
  rw [e, dotProduct_single_one, e, dotProduct_comm (tx 0 x), dot_tx_zero, sp_tx,
    show tx 0 x 0 = 0 from rfl, zero_smul, add_zero,
    (shear_sliced h x).speedMetric.minSpeed_shift] at d
  exact eq_sub_of_add_eq d

lemma cd_shear (k : ℕ∞ω) (x) : ContDiffAt ℝ k shear x := by
  unfold shear
  refine contDiffAt_matrix.mpr fun i j => ?_
  exact contDiffAt_const.add ((contDiffAt_pi.mp (contDiffAt_const.tx contDiffAt_id) i).mul contDiffAt_const)

def screw (s : ℝ) (z : V 4) : V 3 :=
  (s * m.μ * speed m.g m.μ m.R (z 0, sp z)) • angle (sp z)

def path (s : ℝ) : Met :=
  fun z => pull (m.g z) (shear (m.screw s z))

lemma path_zero : m.path 0 = m.g := by
  funext z
  simp [path, screw, shear, pull_one]

lemma path_shift (s) : Bichar.shift m.P (m.path s) = m.path s := by
  have e (z) : m.g (z + tx m.P 0) = m.g z := congrFun m.setup.period z
  funext z
  unfold Bichar.shift path screw
  simp only [e, sp_add, sp_tx, add_zero, Pi.add_apply, speed_eq, ham]
  simp only [show tx m.P (0 : V 3) 0 = m.P from rfl, ← Bichar.tx_shift, e]

lemma path_ham (s q) (ha : a.1 ∈ Icc 0.16 0.18) :
    ham (m.path s) m.μ (q,a) =
      ham m.g m.μ (q,a) - s * speed m.g m.μ m.R q := by
  have e : m.screw s (place q a.1) =
      (s * m.μ * speed m.g m.μ m.R q) • angle q.2 := by
    simp [screw, Graph.place, speed, angle_smul (tube_pos ha)]
  change Bichar.ham (m.path s (place q a.1)) _ / m.μ = Bichar.ham _ _ / _ - _
  rw [path, shear_ham (m.regular q ha).sliced, e, dotProduct_smul, normal_radial, smul_eq_mul,
    mul_one, sub_div, mul_right_comm, mul_div_cancel_right₀ _ m.μpos.ne']
  rfl

lemma path_high (s q) (hr : r ∈ Icc 0.16 0.18) :
    ContDiffAt ℝ (m.J+5 : ℕ) (fun v => m.path v.1 v.2) (s, place q r) ∧
    ∀ᶠ v in 𝓝 (s, place q r), Sliced (m.path v.1 v.2) := by
  have ne : sp (place q r) ≠ 0 := rad_pos_iff.mp (by rw [Graph.rad_place _ (tube_pos hr)]; exact tube_pos hr)
  have c := (m.setup.high _ (tube q hr)).comp (s,place q r) contDiffAt_snd
  refine ⟨c.pull ?_, (continuousAt_snd.eventually (m.regular q hr).sliced_near).mono
    fun _ h => shear_sliced h _⟩
  have u := (m.cd_speed (q := (place q r 0, sp (place q r))) ne).comp (s,place q r)
    ((contDiffAt_pi.mp contDiffAt_snd 0).prodMk contDiffAt_snd.sp)
  exact (cd_shear _ _).comp _ (((contDiffAt_fst.mul contDiffAt_const).mul u).smul
    ((contDiffAt_angle ne).comp (s,place q r) contDiffAt_snd.sp))

lemma round : Solves (m.path 1) m.μ (fun _ => m.R) where
  pos _ := m.R_pos
  can _ _ := rfl
  cd _ _ := contDiffAt_const
  scale := m.μpos
  reg t x := by
    let z := place (t,x) m.R
    obtain ⟨c,h⟩ := m.path_high 1 (t,x) m.tube_R
    exact ⟨(c.comp z (contDiffAt_const.prodMk contDiffAt_id)).of_le
      (by exact_mod_cast (show 2 ≤ m.J+5 by omega)),
      (continuousAt_const.prodMk_nhds continuousAt_id).eventually h⟩
  eqn := by
    intro q _
    rw [jet, fderiv_fun_const, m.path_ham 1 q m.tube_R, one_mul, speed_eq, Pi.zero_apply, sub_self]
    rfl

lemma path_vertical (hx : q.2 ≠ 0) (ha : a.1 ∈ Ioo 0.16 0.18)
    (reg : Regular (m.path s) (place q a.1)) (b : Jet) :
    fderiv ℝ (ham m.g m.μ) (q,a) (0,b) =
    fderiv ℝ (ham (m.path s) m.μ) (q,a) (0,b) := by
  have e : (fun j => ham (m.path s) m.μ (q,j)) =ᶠ[𝓝 a]
      (fun j => ham m.g m.μ (q,j) - s * speed m.g m.μ m.R q) := by
    filter_upwards [continuousAt_fst (isOpen_Ioo.mem_nhds ha)] with j hj
    exact m.path_ham s q (Ioo_subset_Icc_self hj)
  have t := Ioo_subset_Icc_self ha
  have d := (hasFDerivAt_const q a).prodMk (hasFDerivAt_id (𝕜 := ℝ) a)
  have l := ((m.cd_H hx t).differentiableAt (by decide)).hasFDerivAt.comp a d
  have r := ((cd_ham (μ := m.μ) hx (tube_pos t).ne' reg.cd reg.sliced).differentiableAt
    (by decide)).hasFDerivAt.comp a d
  exact DFunLike.congr_fun (((l.sub_const _).congr_of_eventuallyEq e).unique r) b

/-! ## Strict bunching from a pointwise balance -/

section
open Listen

variable {g : Met} {h : Sheet} {P : ℝ}

def note (h : Sheet) (L : ℝ) (q : Base) :=
  Real.log (h.facing q.1 q.2) - L * q.2 2

lemma note_bound (hv : h.Valid g) (hp : 0 < P) (per : h.shift P = h) (L) :
    ∃ C, ∀ s x, rad x = 1 → |note h L (s,x)| ≤ C := by
  have cont : ContinuousOn (note h L) (Icc 0 P ×ˢ {x | rad x = 1}) := by
    intro q hq
    have d := ((hv.reg q.1 hq.2).snd.dotProduct
      ((contDiffAt_angle (unit_ne hq.2)).comp q contDiffAt_snd)).continuousAt
    have a : ContinuousAt (fun y => Real.log (h.facing y.1 y.2)) q := d.log (hv.facing_ne q.1 q.2)
    have b : ContinuousAt (fun y => L * y.2 2) q := by fun_prop
    exact (a.sub b).continuousWithinAt
  obtain ⟨C,b⟩ := (isCompact_Icc.prod (isCompact_rad_eq 1)).exists_bound_of_continuousOn cont
  refine ⟨C, fun s x hx => all_time (q := (s,x)) (Z := fun y => |note h L y| ≤ C) ?_ hp b hx⟩
  intro y
  simp only [note, Prod.fst_add, Prod.snd_add, add_zero]
  rw [show h.facing (y.1+P) y.2 = (h.shift P).facing y.1 y.2 from rfl, per]

lemma small_score {M a F ε : ℝ} {i n : ℕ} (hi : i ≤ n)
    (mp : 0 < M) (ap : 0 ≤ a) (ep : 0 < ε) (fp : 0 ≤ F)
    (bound : a ≤ 4 * Real.exp F)
    (score : Real.log M + n * F ≤ Real.log ε - n * 4) :
    M * a^i ≤ ε := by
  have four : 4 ≤ Real.exp 4 := (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp 4)
  have ac : a ≤ Real.exp (4+F) := by
    rw [Real.exp_add]
    exact bound.trans (mul_le_mul_of_nonneg_right four (Real.exp_pos F).le)
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ap ac _) mp.le).trans ?_
  rw [← Real.exp_nat_mul, ← Real.exp_log mp, ← Real.exp_add, ← Real.le_log_iff_exp_le ep]
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (Nat.cast_le (α := ℝ) |>.mpr hi) (by positivity))).trans ?_
  linear_combination score

lemma bunch [Sheet.RayAPI] (hv : h.Valid g) (hp : 0 < P) (per : h.shift P = h)
    (W : Base → V 3) (eq : ∀ t x, rad x = 1 → W (t,x) = (actual g h t x).2)
    (cd : ∀ q, rad q.2 = 1 → ContDiffAt ℝ 1 W q)
    {n : ℕ} (hn : 0 < n) (L : ℝ) {d : ℝ} (hd : 0 < d)
    (pay : ∀ t x, rad x = 1 → n * ‖fderiv ℝ W (t,x)‖ + d ≤
      (actual g h t x).1 + L * (actual g h t x).2 2) :
    h.Strict g 1 n := by
  obtain ⟨C,c⟩ := note_bound hv hp per L
  have np : (0:ℝ) < n := by exact_mod_cast hn
  intro i hi ε pos
  refine ⟨max 0 ((2*C - (Real.log ε - n*4))/d), ?_⟩
  intro s x t hx ht
  rw [one_mul, max_le_iff, sub_nonneg, div_le_iff₀ hd] at ht
  let y := h.step g s x
  let F u := (-cost g h s u x - L * y u 2 - u*d) / n
  have der (u) : ∃ f, HasDerivAt F f u ∧ ‖fderiv ℝ W (u,y u)‖ ≤ f := by
    obtain ⟨a,b⟩ := rates hv s u x
    have proj : HasDerivAt (fun t => y t 2) (-(actual g h u (y u)).2 2) u :=
      (ContinuousLinearMap.proj 2 : V 3 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt u b
    refine ⟨_, (((a.neg.sub (proj.const_mul L)).sub ((hasDerivAt_id' u).mul_const d)).div_const n), ?_⟩
    rw [le_div_iff₀ np, one_mul, neg_neg, mul_neg, sub_neg_eq_add, le_sub_iff_add_le, mul_comm]
    exact pay _ _ (h.rad_step ..)
  have mono : Monotone F := by
    choose f df bound using der
    exact monotone_of_hasDerivAt_nonneg df (fun u => (norm_nonneg _).trans (bound u))
  have pos' := sub_nonneg.mpr (mono ht.1)
  have jac := (jac_bound hv W eq cd s t hx F (fun u _ => der u)).2
  rw [abs_of_nonneg pos'] at jac
  simp only [Pi.mul_apply, Pi.pow_apply]
  refine small_score hi (hv.raw.m_pos s x t) (norm_nonneg _) pos pos' jac ?_
  unfold F y
  rw [← sub_div, mul_div_cancel₀ _ np.ne', cost_self hv s hx, cost_formula hv, hv.raw.step_self, angle_eq hx]
  have a := (abs_le.mp (c s x hx)).1
  have b := (abs_le.mp (c t _ (h.rad_step g s x t))).2
  unfold note at a b
  linear_combination a + b + ht.2

end

/-! ## Coefficients evaluated on an actual front -/

structure Candidate (s : ℝ) (u : Base → ℝ) : Prop extends Solves (m.path s) m.μ u where
  period : Periodic u (m.P,0)
  bounds : Bounds m.B m.R u 2

variable {u : Base → ℝ}

namespace Candidate
variable {m} (h : m.Candidate s u)
include h

lemma radius (q) : |u q - m.R| ≤ m.ρ (angle q.2) :=
  (h.bounds.radius h.can q).trans (m.B_le (rad_angle _) _)

lemma inside (q) : u q ∈ Ioo 0.16 0.18 :=
  m.tube_near (rad_angle _) (h.radius q)

lemma pde (hx : q.2 ≠ 0) :
    fderiv ℝ u q (m.μ⁻¹,0) = ham m.g m.μ (q,jet u q) - s * speed m.g m.μ m.R q :=
  (h.eqn hx).trans (m.path_ham s q (Ioo_subset_Icc_self (h.inside q)))

lemma near (hx : rad q.2 = 1) : m.Near 1 q (jet u) :=
  m.near_jet hx le_rfl (by decide) ((h.cd (unit_ne hx)).of_le (by decide)) h.bounds

/-- At the graph, coefficients of the linearized equation give exactly
the actual readings (divided by μ). -/
lemma record (hx : rad q.2 = 1) :
    actual (m.path s) (roof u) q.1 q.2 = m.μ • m.pair (jet u) q := by
  have reg := h.reg q.1 q.2
  have hp : 0 < (jet u q).1 := h.pos q
  have ne := unit_ne hx
  have v := vertical (μ := m.μ) ne hp reg
  simp only [neg_div, hx, one_div] at v
  rw [pair, m.bill_eq (fun b =>
    (m.path_vertical ne (h.inside q) reg b).trans (v b))]
  have f := h.toFront.face q.1 q.2
  dsimp only [actual]
  rw [h.toFront.p_normal ne, vel_smul _ _ f, force_smul _ _ _ f.le, dotProduct_smul,
    dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_add, mul_div_cancel_left₀ _ f.ne',
    Prod.smul_mk, smul_eq_mul, mul_div_cancel₀ _ m.μpos.ne', smul_inv_smul₀ m.μpos.ne',
    dotProduct_comm (angle q.2)]
  rfl

lemma strict [Sheet.RayAPI] : (roof u).Strict (m.path s) 1 (m.J+5) := by
  obtain ⟨σ,pos,below⟩ := m.uniform
  have c (q : Base) (hx : rad q.2 = 1) : ContDiffAt ℝ 1 (m.breeze (jet u)) q :=
    (h.near hx).one.snd
  refine bunch h.toSolves.valid m.setup.pos (roof_period h.period)
    (fun y => m.μ • m.breeze (jet u) y)
    (fun t x hx => (congrArg Prod.snd (h.record (q := (t,x)) hx)).symm)
    (fun q hx => (c q hx).const_smul _) (by omega) m.L (mul_pos m.μpos pos) ?_
  intro t x hx
  have n := h.near (q := (t,x)) hx
  rw [fderiv_fun_const_smul (c _ hx).differentiableAt_one, norm_smul,
    Real.norm_of_nonneg m.μpos.le, Nat.cast_add, Nat.cast_ofNat,
    mul_left_comm _ m.μ, ← mul_add]
  have e : actual (m.path s) (roof u) t x = _ := h.record (q := (t,x)) hx
  rw [e, Prod.smul_fst, smul_eq_mul, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
    mul_left_comm m.L, ← mul_add]
  exact mul_le_mul_of_nonneg_left
    ((add_le_add (mul_le_mul_of_nonneg_left n.variation (by positivity))
      (below x hx)).trans n.funded.bunch) m.μpos.le

end Candidate

/-- Continuation package is now paid for. -/
lemma route [Sheet.RayAPI] : Route m.path m.μ m.R m.P m.J m.B where
  period := m.setup.pos
  large := le_trans (by decide) m.setup.large
  pos _ hx k _ := m.B_pos hx k
  small _ := m.small
  cont := m.continuous_B
  trial := m.round
  shifts := m.path_shift
  regular _ q _ hr := m.path_high _ q (Ioo_subset_Icc_self (m.tube_near (rad_angle _)
    (hr.trans (m.B_le (rad_angle _) _))))
  strict _ h p b := Candidate.strict ⟨h,p,b⟩
  exclude {s u} hs h c p b _ hx k hk :=
    m.exclude hs c b (fun _ ne => Candidate.pde ⟨h,p,b.mono (by decide)⟩ ne) hx k hk

/-! ## Finite past

Inside the solved graph at smaller radii the gap defect is strictly positive.
This gives an elementary causal test for finite past in the tube: a causal
path ending with negative gap stayed at least as negative; with this known,
one can test with gap minus a fixed multiple of time.
-/

lemma stay {f : ℝ → ℝ} (endpt : f 1 < 0) (cont : ContinuousOn f (Icc 0 1))
    (step : ∀ a ∈ Icc (0:ℝ) 1, (∀ t ∈ Icc a 1, f t ≤ 0) → f a ≤ f 1) :
    ∀ a ∈ Icc (0:ℝ) 1, f a ≤ f 1 := by
  have no : ∀ a ∈ Icc (0:ℝ) 1, f a ≤ 0 := by
    by_contra! h
    have zero (a : ℝ) (ha : a ∈ Icc (0:ℝ) 1) (pos : 0 < f a) :
        ∃ z ∈ Icc (0:ℝ) 1, f z = 0 ∧ a < z := by
      obtain ⟨z,hz,e⟩ := intermediate_value_Ioo' ha.2
        (cont.mono (Icc_subset_Icc_left ha.1)) ⟨endpt,pos⟩
      exact ⟨z, ⟨ha.1.trans hz.1.le, hz.2.le⟩, e, hz.1⟩
    obtain ⟨a,ha,p⟩ := h
    obtain ⟨z,hz,e,-⟩ := zero a ha p
    have k : IsCompact (Icc (0:ℝ) 1 ∩ f ⁻¹' {0}) :=
      isCompact_Icc.of_isClosed_subset
        (cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
    obtain ⟨b,⟨hb,eq⟩,last⟩ := k.exists_isMaxOn ⟨z,hz,e⟩ continuousOn_id
    apply endpt.not_ge
    refine (show f b = 0 from eq).ge.trans (step _ hb fun t ht => ?_)
    by_contra! pos
    obtain ⟨c,hc,d,l⟩ := zero t (Icc_subset_Icc_left hb.1 ht) pos
    exact l.not_ge ((show c ≤ b from last ⟨hc,d⟩).trans ht.1)
  exact fun a ha => step a ha (fun t ht => no t (Icc_subset_Icc_left ha.1 ht))

def testGap (h : Sheet) (d : ℝ) (z : V 4) := h.gap z - d * z 0

lemma finite {h : Sheet} {g : Met} {σ : ℝ} (pos : 0 < σ)
    (cont : ContinuousOn h.gap (shell 0.16 0.18))
    (lower : ∀ z ∈ shell 0.16 0.18, -1 ≤ h.gap z)
    (test : ∀ z ∈ shell 0.16 0.18, h.gap z ≤ 0 → ∀ d ≤ σ * -h.gap z,
      (Lor.ofSlice g).WTimeAt (testGap h d) z) :
    h.FinitePast g 0.16 0.18 := by
  intro y neg
  let d := σ * -h.gap y
  refine ⟨(-1 - testGap h d y) / d, ?_⟩
  rintro z ⟨p,c,m,e,b⟩
  subst y z
  have step (a) (ha : a ∈ Icc (0:ℝ) 1) (pre : ∀ t ∈ Icc a 1, h.gap (p t) ≤ 0) :
      h.gap (p a) ≤ h.gap (p 1) := by
    have sub : Icc a 1 ⊆ Icc 0 1 := Icc_subset_Icc_left ha.1
    simpa [testGap] using c.test_le (testGap h 0) ha.2 sub
      (fun t ht => test _ (m (sub ht)) (pre t ht) _
        (mul_nonneg pos.le (neg_nonneg.mpr (pre t ht))))
  have hle := stay neg (cont.comp c.continuousOn m) step
  have result := c.test_le (testGap h d) zero_le_one Subset.rfl
    (fun t ht => test _ (m ht) ((hle t ht).trans neg.le) d
      (mul_le_mul_of_nonneg_left (neg_le_neg (hle t ht)) pos.le))
  rw [div_le_iff₀ (mul_pos pos (neg_pos.mpr neg)), sub_le_iff_le_add, mul_comm]
  exact (lower _ (m (left_mem_Icc.mpr zero_le_one))).trans (sub_le_iff_le_add'.mp result)

lemma mvt_le {f g : ℝ → ℝ} {x y b : ℝ} (h : x ≤ y)
    (der : ∀ t ∈ Icc x y, HasDerivAt f (g t) t)
    (bound : ∀ t ∈ Icc x y, g t ≤ b) :
    f y - f x ≤ b * (y-x) := by
  rcases h.eq_or_lt with rfl|lt
  · simp
  obtain ⟨t,ht,e⟩ := exists_hasDerivAt_eq_slope f g lt
    (fun t ht => (der t ht).continuousAt.continuousWithinAt)
    (fun t ht => der t (Ioo_subset_Icc_self ht))
  rw [← div_le_iff₀ (sub_pos.mpr lt), ← e]
  exact bound t (Ioo_subset_Icc_self ht)

lemma tangent {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : X → ℝ} {z : ℝ → X} {v : X} {x y b : ℝ} (h : x ≤ y)
    (line : ∀ t, HasDerivAt z v t)
    (cd : ∀ t ∈ Icc x y, ContDiffAt ℝ 2 f (z t))
    (convex : ∀ t ∈ Icc x y, 0 ≤ iteratedFDeriv ℝ 2 f (z t) (fun _ => v))
    (slope : fderiv ℝ f (z y) v ≤ -b) :
    b * (y-x) ≤ f (z x) - f (z y) := by
  let g t := fderiv ℝ f (z t) v
  have d (t) (ht : t ∈ Icc x y) : HasDerivAt g (iteratedFDeriv ℝ 2 f (z t) (fun _ => v)) t := by
    rw [iteratedFDeriv_two_apply]
    exact (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp_hasDerivAt t
      (((cd t ht).fderiv_right (by decide)).differentiableAt_one.hasFDerivAt.comp_hasDerivAt t (line t))
  have mono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc x y)
    (fun t ht => (d t ht).continuousAt.continuousWithinAt)
    (fun t ht => (d t (interior_subset ht)).hasDerivWithinAt)
    (fun t ht => convex t (interior_subset ht))
  rw [← neg_le_neg_iff, neg_sub, ← neg_mul]
  exact mvt_le (f := f ∘ z) (g := g) h
    (fun t ht => ((cd t ht).differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt t (line t))
    (fun _ ht => (mono ht (right_mem_Icc.mpr h) ht.2).trans slope)

namespace Candidate

/-! ### Defect controls the pre side -/

variable {m} (h : m.Candidate 0 u) {z : V 4}
include h

lemma target : Solves m.g m.μ u := m.path_zero ▸ h.toSolves

lemma pre (hx : rad q.2 = 1) (hr : r ∈ Icc 0.16 0.18) (le : r ≤ u q) :
    m.margin q.2 * (u q - r) ≤
      ham m.g m.μ (q,r,fderiv ℝ u q) - fderiv ℝ u q (m.μ⁻¹,0) := by
  have n := h.near hx
  have sub := Icc_subset_Icc hr.1 n.tube.2
  rw [h.target.eqn n.ne]
  refine tangent (z := fun t => (q,t,fderiv ℝ u q)) (v := (0,1,0)) le
    (fun t => (hasDerivAt_const ..).prodMk ((hasDerivAt_id' t).prodMk (hasDerivAt_const ..)))
    (fun t ht => (m.cd_H (a := (t,fderiv ℝ u q)) n.ne (sub ht)).of_le (by decide))
    (fun t ht => ((m.test q hx).bulk (t,fderiv ℝ u q) (sub ht) n.slope).convex.le) ?_
  exact le_trans (le_of_eq ((m.vertical_bill n.ne n.tube).1 _)) (by
    simp only [mul_one, _root_.zero_apply, add_zero]
    exact neg_le_neg n.funded.lower)

lemma cd_gap (hz : z ∈ shell 0.16 0.18) : ContDiffAt ℝ 1 (roof u).gap z :=
  (h.toFront.radGraph.cd_gap (mem_univ _) (rad_pos_iff.mp (tube_pos hz))).of_le (by decide)

lemma test (hz : z ∈ shell 0.16 0.18) (neg : (roof u).gap z ≤ 0) {d}
    (low : d ≤ m.μ * m.margin (angle (sp z)) * -(roof u).gap z) :
    (Lor.ofSlice m.g).WTimeAt (testGap (roof u) d) z := by
  let q := RadGraph.base z
  let r := rad (sp z)
  have hx : rad q.2 = 1 := rad_angle _
  have e : place q r = z := by simp [Graph.place, q, RadGraph.base, r]
  let n := normal q.2 (r,fderiv ℝ u q)
  let t := fderiv ℝ u q (1,0)
  have slice := (m.setup.setup.regular z (tube_shell hz)).sliced
  have slack : d ≤ Bichar.ham (m.g z) n - t := by
    have v := h.pre (q := q) (r := r) hx hz (sub_nonpos.mp neg)
    apply le_trans low
    change m.μ * m.margin q.2 * -(r-u q) ≤ _
    rw [neg_sub, mul_assoc, ← le_div_iff₀' m.μpos, sub_div, div_eq_inv_mul t]
    have a : fderiv ℝ u q (m.μ⁻¹, 0) = m.μ⁻¹ * t := by
      simpa using (fderiv ℝ u q).map_smul m.μ⁻¹ ((1,0):Base)
    rw [← e, ← a]
    exact v
  have mono : (Cone.ofSlice (m.g z)).mono (tx (-t-d) n) := by
    rw [slice.mono_iff_minSpeed, slice.minSpeed_tx]
    unfold Bichar.ham at slack
    linear_combination slack
  refine ⟨(cdAt_iff_contDiffAt (flat 4) line).mpr ?_, fun v hv => ?_⟩
  · exact (h.cd_gap hz).sub (contDiffAt_const.mul (contDiff_apply ℝ ℝ 0).contDiffAt)
  rw [jac_mulVec]
  change 0 ≤ fderiv ℝ (testGap (roof u) d) z v
  have der : HasFDerivAt (testGap (roof u) d) _ z :=
    (h.cd_gap hz).differentiableAt_one.hasFDerivAt.sub ((hasFDerivAt_apply 0 z).const_mul d)
  rw [der.fderiv]
  change 0 ≤ fderiv ℝ (roof u).gap z v - d * v 0
  refine (mono v hv).trans_eq ?_
  rw [← tx_sp v, dot_tx, sp_tx, ← e, h.toFront.gap_formula (unit_ne hx) (tube_pos hz)]
  change (-t-d) * v 0 + n ⬝ᵥ sp v = n ⬝ᵥ sp v - v 0 * t - d * v 0
  ring

lemma finitePast : (roof u).FinitePast m.g 0.16 0.18 := by
  obtain ⟨σ,pos,below⟩ := m.uniform
  refine finite (mul_pos m.μpos pos) (fun _ hz => (h.cd_gap hz).continuousAt.continuousWithinAt)
    (fun z hz => ?_) (fun z hz neg _ low => h.test hz neg (low.trans ?_))
  · change -1 ≤ rad (sp z) - u (RadGraph.base z)
    exact (show (-1:ℝ) ≤ 0.16 - 0.18 by norm_num).trans
      (sub_le_sub hz.1 (h.inside _).2.le)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (below _ (rad_angle _)) m.μpos.le)
    (neg_nonneg.mpr neg)

lemma intrinsic [EdgeFacts] : (roof u).Edge m.g rim stop :=
  EdgeFacts.enlarge
    { toValid := h.target.valid
      bounds := fun t x => h.inside (t,x)
      face := h.toFront.face
      finite := h.finitePast }
    m.setup.setup m.setup.inner m.setup.pos m.setup.period rim_le le_stop m.radial

/-! ## Conclusion -/

omit h in
lemma trial_record (hx : rad q.2 = 1) :
    (read m.g q.1 m.R q.2).2 = m.μ • m.pair (fun _ => m.idle) q := by
  rw [m.trial (unit_ne hx), toll, wind, angle_eq hx, hx, one_div, Prod.smul_mk, smul_eq_mul,
    mul_div_cancel₀ _ m.μpos.ne', smul_inv_smul₀ m.μpos.ne']

def project (q : Base) : Base := (q.1, angle q.2)

omit h in
lemma projection (hx : rad q.2 = 1) :
    DifferentiableAt ℝ project q ∧ ‖fderiv ℝ project q‖ ≤ 4 := by
  have d : HasFDerivAt project _ q :=
    hasFDerivAt_fst.prodMk ((contDiffAt_angle (unit_ne hx)).differentiableAt_one.hasFDerivAt.comp q
      hasFDerivAt_snd)
  refine ⟨d.differentiableAt, ?_⟩
  rw [d.fderiv]
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro v
  rw [Prod.norm_def]
  refine max_le ((norm_fst_le v).trans (le_mul_of_one_le_left (norm_nonneg _) (by norm_num))) ?_
  exact (ContinuousLinearMap.le_of_opNorm_le _ (proj_bound hx) v.2).trans
    (mul_le_mul_of_nonneg_left (norm_snd_le v) (by norm_num))

lemma faith [EdgeFacts] (hx : rad q.2 = 1) :
    jnorm 1 (error m.g m.R) q ≤ m.μ * m.η * E m.δ q.2 ^ m.b := by
  let f y := m.pair (jet u) y - m.pair (fun _ => m.idle) y
  have e : error m.g m.R = m.μ • (f ∘ project) := by
    funext y
    let z := project y
    have hz : rad z.2 = 1 := rad_angle _
    change actual m.g (edge ..) z.1 z.2 - (read _ z.1 _ z.2).2 = m.μ • (_ - _)
    have a := h.record hz
    rw [m.path_zero, h.intrinsic.eq_edge] at a
    rw [a, trial_record hz, smul_sub]
  have n := h.near hx
  have fixed : project q = q := by simp [project, angle_eq hx]
  have d : DifferentiableAt ℝ f (project q) := by
    rw [fixed]
    exact (n.one.sub (m.near_idle n.lo n.hi hx).one).differentiableAt_one
  have b : jnorm 1 f q ≤ _ := n.compare
  rw [jnorm_succ' (k := 0), jnorm_zero, max_le_iff] at b
  rw [e, mul_assoc]
  apply le_trans _ (mul_le_mul_of_nonneg_left (m.ρ_faithful hx) m.μpos.le)
  rw [jnorm_succ' (k := 0), jnorm_zero,
    ((d.hasFDerivAt.comp _ (projection hx).1.hasFDerivAt).const_smul _).fderiv,
    Pi.smul_apply, Function.comp_apply, fixed, norm_smul, norm_smul, Real.norm_of_nonneg m.μpos.le]
  have pos := (norm_nonneg _).trans b.1
  refine max_le (mul_le_mul_of_nonneg_left (b.1.trans
    (le_mul_of_one_le_left pos (by norm_num))) m.μpos.le)
    (mul_le_mul_of_nonneg_left ((ContinuousLinearMap.opNorm_comp_le ..).trans ?_) m.μpos.le)
  exact (mul_le_mul b.2 (projection hx).2 (norm_nonneg _) pos).trans_eq (mul_comm _ _)

lemma sound [Sheet.RayAPI] [EdgeFacts] (high : (roof u).Reg (m.J+2 : ℕ)) :
    Sound m.g m.μ m.R m.J m.b m.η m.δ where
  strict :=
    { toEdge := h.intrinsic.eq_edge ▸ h.intrinsic
      high := by
        rw [← h.intrinsic.eq_edge]
        exact fun t x hx => (high t hx).of_le (by exact_mod_cast (show m.J ≤ m.J+2 by omega))
      strict := by
        have s := h.strict
        rwa [m.path_zero, h.intrinsic.eq_edge] at s }
  radius t x hx := by
    rw [← h.intrinsic.eq_edge]
    refine (h.radius (t,x)).trans ?_
    simpa only [angle_eq hx] using m.ρ_radius hx
  faithful _ hx := jnorm_le_iff.mp (h.faith hx)

end Candidate

theorem done [Sheet.ParameterAPI] [Sheet.RayAPI] [EdgeFacts] :
    Sound m.g m.μ m.R m.J m.b m.η m.δ := by
  obtain ⟨u,h,p,b,c⟩ := m.route.finish
  exact Candidate.sound ⟨h,p,b.mono (by decide)⟩ c

end Kit

public theorem solver [Sheet.ParameterAPI] [Sheet.RayAPI] [EdgeFacts] : API where
  solve J n b C η hn hb hc he := by
    have pos := zero_lt_one.trans_le hc
    obtain ⟨ε,τ,hp,small⟩ := tiny_exists J n b pos he
    exact ⟨τ,hp,fun g μ R L δ P hp hr hl hd setup radial test =>
      Kit.done ⟨g,μ,R,J,n,b,C,L,P,δ,η,ε,τ, hn,hb,pos,hp,hr,hl,hd,small,setup,radial,test⟩⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Assembly.Core] attribute [instance] BlackHoleFormation.Core.Horn.solver

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Horn
