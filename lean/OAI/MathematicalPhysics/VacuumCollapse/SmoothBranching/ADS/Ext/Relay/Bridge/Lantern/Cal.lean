module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge.Lantern.Calibration
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationGenericAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge.Measure.LanternMeasureSolver
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.KTrigBox
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ExteriorRGeometryHyperLip
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.Fast
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith

/-!
# Bridge lens calibration

Assembly contract: `Bridge.Lantern.CalTheory`. Cf. ADS.

Our `t` is affine time. We orient the nearly-round screen oscillator
clock to increase with `t`: the oriented time is `τ = |lam| * t`,
where the screen time would be `lam * t`. Write U, N, V for the
screen Jacobi columns (i.e., `xu`, `xn`, `xv`).

Use two position readings to find the launch velocities, rather
than calculate them from the chart data. Besides those readings
we have three exact Wronskians. N and V start at the *same* value,
but the Wronskian with U sees the twist only for N.

We give quantitative error estimates by a simultaneous bootstrap.
A single scale `B.q⁻¹ ≥ 1` suffices as allowance factor for the
unknown velocities in all the inequalities.

Then track both position and velocity to the target time. There:

* the central and leaf bases are nonsingular with positive
  determinant ratio;
* V gives a robust torque effect with controlled sign. For the sign,
  the launch twist being **positive** matters;
* obtain all the desired prices, separation and calibration margins
  via the geodesic lens formulas, using our fixed chirp.

In particular we really use leaf variations for the shear derivative
calculation; our H (change of columns) puts V first so that the
torque formula measures the turning of just that column.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge.Lantern.Cal

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

section

open DSL Ultra ZoomCalc Set
open Stave Lens Geod
open scoped Matrix ZoomCalc.Fast.Table ZoomCalc.Fast Measure
open ZoomCalc.Cart (size)
open Geod.Round (osc cosh sinh)
open Measure (Basis)
open ZoomCalc.K (cos sin)

-- Local variant of `viaWeights`.
-- The interval solver takes conjunctions; explicitly expose the
-- conjunctions (e.g. set membership) first.

namespace Weigh
meta section
open Lean Meta Elab Tactic

partial def peel (p : Expr) : MetaM Expr := withIncRecDepth do
  let p := p.consumeMData
  if (Measure.rel? p).isSome then return p
  let_expr And x y ← (← whnf p) | return p
  return mkApp2 (.const ``And []) (← peel x) (← peel y)

end
end Weigh

local syntax "weigh " term:max (" [" term,* "]")? (" with " "[" term,* "]")? : tactic

open Lean Lean.Elab.Tactic.Lean Meta Elab Tactic in
local elab_rules : tactic
| `(tactic| weigh $B $[[$hints,*]]? $[with [$links,*]]?) =>
  closeMainGoalUsing `weigh fun p _ => do
    let hints := hints.map (·.getElems) |>.getD #[]
    let links := links.map (·.getElems) |>.getD #[]
    let b ← elabTerm B none
    let z ← synthInstance (mkConst ``Zoom)
    let hs ← hints.mapM (elabTerm · none)
    let ls ← links.mapM (elabTerm · (some (mkApp (mkConst ``K) z)))
    let hs ← hs.mapM fun h => do
      let a ← instantiateMVars h
      let q ← Weigh.peel (← instantiateMVars (← inferType a))
      return mkApp2 (.const ``id [.zero]) q a
    Measure.prove { quickPower := fun _ _ => false } z (← instantiateMVars b)
      (← Weigh.peel (← instantiateMVars p)) hs (← ls.mapM instantiateMVars)

noncomputable section
section
open scoped ZoomCalc.KTrigBox KArith
variable [Zoom]

/-! ## Weights -/

-- For checking the inequalities by interval arithmetic. We need no
-- unit variables; use a dummy infinite ladder of scales.

def ladder : ℕ → K
  | 0 => Measure.gap
  | i + 1 => Measure.gap * ladder i ^ Measure.cap

theorem g_one : 1 ≤ (Measure.gap : K) := Nat.one_le_cast.mpr (by decide)

theorem lad_ge (i) : (Measure.gap : K) ≤ ladder i := by
  induction i with
  | zero => rw [ladder]
  | succ i hi =>
    rw [ladder]
    exact le_mul_of_one_le_right (zero_le_one.trans g_one) (one_le_pow₀ (g_one.trans hi))

theorem lad_inc : Monotone ladder := by
  refine monotone_nat_of_le_succ fun i => ?_
  rw [ladder]
  have h := g_one.trans (lad_ge i)
  exact (le_self_pow₀ h (by decide : Measure.cap ≠ 0)).trans
    (le_mul_of_one_le_left (pow_nonneg (zero_le_one.trans h) _) g_one)

def chooseWeights {q : K} (h : q ∈ Ioc 0 1) : Basis where
  u := ladder
  one i := g_one.trans (lad_ge i)
  start := lad_ge
  sep i _ hij := (show _ ≤ ladder (i + 1) by rw [ladder]).trans (lad_inc hij)
  q := q
  pos := h.1
  le := h.2

/-- Default for ordinary interval arithmetic. -/
def weights : Basis := chooseWeights (q := 1) ⟨zero_lt_one, le_rfl⟩

/-! ## Two-component estimates -/

-- Use pairs of scalar inequalities. Convenience predicates also
-- understood as such by `weigh`.

def short (x : Vec2 K) (b : K) : Prop :=
  |x 0| ≤ b ∧ |x 1| ≤ b

def near (x : Vec2 K) (r a b : K) : Prop :=
  |x 0 - r| ≤ b ∧ |x 1 - a| ≤ b

def small (m : Mat2 K) (b : K) : Prop :=
  short (m 0) b ∧ short (m 1) b

def almost (m : Mat2 K) (b : K) : Prop :=
  |m 0 0 - 1| ≤ b ∧ |m 0 1| ≤ b ∧ |m 1 0| ≤ b ∧ |m 1 1 - 1| ≤ b

section
variable [GenericTheory] {x : Vec2 K} {m : Mat2 K} {b : K}

lemma short_iff : short x b ↔ size x ≤ b := by
  rw [Cart.size_le_iff]
  constructor
  · intro h
    refine ⟨(abs_nonneg _).trans h.1, ?_⟩
    rintro ⟨i, _⟩
    fin_cases i
    · exact h.1
    · exact h.2
  · exact fun h => ⟨h.2 ⟨0, ()⟩, h.2 ⟨1, ()⟩⟩

lemma near_iff {r a : K} : near x r a b ↔ size (x - ![r, a]) ≤ b := short_iff (x := x - ![r, a])

lemma small_iff : small m b ↔ size m ≤ b := by
  rw [Cart.size_le_iff]
  constructor
  · intro h
    refine ⟨(abs_nonneg _).trans h.1.1, ?_⟩
    rintro ⟨i, j, _⟩
    fin_cases i <;> fin_cases j
    · exact h.1.1
    · exact h.1.2
    · exact h.2.1
    · exact h.2.2
  · exact fun h => ⟨⟨h.2 ⟨0, 0, ()⟩, h.2 ⟨0, 1, ()⟩⟩, h.2 ⟨1, 0, ()⟩, h.2 ⟨1, 1, ()⟩⟩

lemma almost_iff : almost m b ↔ size (m - 1) ≤ b := by
  rw [← small_iff]
  change _ ↔ ((|m 0 0 - 1| ≤ b ∧ |m 0 1 - 0| ≤ b) ∧
    |m 1 0 - 0| ≤ b ∧ |m 1 1 - 1| ≤ b)
  rw [sub_zero, sub_zero, and_assoc]
  rfl
end

/-! ## Oriented oscillator clock -/

def hand (lam : K) : K := if lam < 0 then -1 else 1

lemma hand_abs (lam : K) : |hand lam| = 1 := by
  unfold hand; split <;> simp

lemma hand_mul (lam : K) : hand lam * |lam| = lam := by
  unfold hand
  split
  next h => rw [abs_of_neg h, neg_one_mul, neg_neg]
  next h => rw [abs_of_nonneg (le_of_not_gt h), one_mul]

/-- The velocity, in oriented round time units. -/
def vel (lam : K) (x : K → Vec2 K) (s : K) : Vec2 K :=
  hand lam • difZ x s 1

lemma size_vel [GenericTheory] (lam : K) (x : K → Vec2 K) (s : K) :
    size (vel lam x s) = size (difZ x s 1) := by
  rw [vel, Cart.size_smul, hand_abs, one_mul]

def dot (x v : Vec2 K) (s : K) : Vec2 K :=
  ![x 0 * sinh s + v 0 * cosh s, x 1 * -sin s + v 1 * cos s]

lemma dif_half {s a : K} {f : K → K} (h : HasDifZ f s 1 a) :
    HasDifZ (fun u => f u / 2) s 1 (a / 2) := by
  simpa only [smul_eq_mul, div_eq_inv_mul] using h.const_smul 2⁻¹

lemma dif_dot [ElemTheory] {s : K} (hs : |s| ≤ 4) (x v : Vec2 K) :
    HasDifZ (osc x v) s 1 (dot x v s) := by
  have h : HasDifZ (fun r => r) s 1 1 := .id
  have h₄ : ExpOK 4 := by simpa only [map_ofNat] using ExpOK.real 4
  have hp := h.exp (h₄.of_le ((le_abs_self s).trans hs))
  have hn := h.neg.exp (h₄.of_le ((neg_le_abs s).trans hs))
  have cp : HasDifZ cosh s 1 (sinh s) := by
    simpa only [mul_one, mul_neg, sinh, sub_eq_add_neg] using! dif_half (hp.add hn)
  have sp : HasDifZ sinh s 1 (cosh s) := by
    simpa only [mul_one, mul_neg, cosh, sub_neg_eq_add] using! dif_half (hp.sub hn)
  have cq : HasDifZ cos s 1 (-sin s) := by simpa only [mul_one] using h.cos
  have sq : HasDifZ sin s 1 (cos s) := by simpa only [mul_one] using h.sin
  apply hasDifZ_pi_iff.mpr
  intro i
  fin_cases i
  · exact (cp.const_smul (x 0)).add (sp.const_smul (v 0))
  · exact (cq.const_smul (x 1)).add (sq.const_smul (v 1))

lemma osc_clock (x v : Vec2 K) (lam t : K) :
    osc x (hand lam • v) (|lam| * t) = osc x v (lam * t) ∧
    dot x (hand lam • v) (|lam| * t) = hand lam • dot x v (lam * t) := by
  unfold hand
  split
  next h =>
    have hp (s : K) : cosh (-s) = cosh s := by
      rw [cosh, cosh, neg_neg, add_comm]
    have hn (s : K) : sinh (-s) = -sinh s := by
      rw [sinh, sinh, neg_neg, ← neg_div, neg_sub]
    rw [abs_of_neg h, neg_mul, neg_one_smul, neg_one_smul, osc, osc, dot, dot,
      hp, hn, K.sin_neg, K.cos_neg]
    constructor
    · simp only [Pi.neg_apply, neg_mul, mul_neg, neg_neg]
    · ext i
      fin_cases i <;> simp [add_comm]
  next h => rw [abs_of_nonneg (le_of_not_gt h), one_smul, one_smul]; exact ⟨rfl, rfl⟩

/-- Round oscillator propagation of position and velocity. -/
def Tracks (x w : Vec2 K) (τ : K) (y v : Vec2 K) (b : K) : Prop :=
  near y (x 0 * cosh τ + w 0 * sinh τ) (x 1 * cos τ + w 1 * sin τ) b ∧
  near v (x 0 * sinh τ + w 0 * cosh τ) (x 1 * -sin τ + w 1 * cos τ) b

lemma tracks [ArcTheory] [ElemTheory] [GenericTheory] {lam t e M : K} {x : K → Vec2 K}
    (hf : Round.follows (lam * t) e x) (hh : HolAt x (lam * t))
    (ht : |lam * t| ≤ 4)
    (he : e ∈ Icc 0 1e-30)
    (hx : short (x 0) M) (hw : short (vel lam x 0) M) :
    Tracks (x 0) (vel lam x 0) (|lam| * t) (x (lam * t)) (vel lam x (lam * t)) (1e-30 * M) := by
  rw [short_iff] at hx hw
  rw [size_vel] at hw
  have budget := mul_le_mul he.2 (max_le hx hw)
    ((Cart.size_nonneg _).trans (le_max_left ..)) (he.1.trans he.2)
  obtain ⟨hx', hv'⟩ := hf
  rw [((hh.hasDifZ 1).sub (dif_dot ht _ _)).difZ] at hv'
  rw [Tracks, near_iff, near_iff, vel]
  constructor
  · change size (_ - osc _ _ _) ≤ _
    rw [(osc_clock ..).1]
    exact hx'.trans budget
  · change size (vel lam x (lam * t) - dot _ _ _) ≤ _
    rw [(osc_clock ..).2, vel, ← smul_sub, Cart.size_smul, hand_abs, one_mul]
    exact hv'.trans budget

/-! ## Screen momenta -/

/-- Momentum in the oriented variable. -/
def momentum (o : Screen) (lam : K) (x : K → Vec2 K) (s : K) : Vec2 K :=
  hand lam • o.y x s

/-- Covariant momentum in the oriented variable. -/
def covMomentum (o : Screen) (lam : K) (x : K → Vec2 K) (s : K) : Vec2 K :=
  hand lam • o.cov x s

section
variable {o : Screen} {s e lam : K}

lemma Station.facts [ScreenAPI] (h : Station o e s) : o.Facts s := by
  obtain ⟨_, _, r⟩ := h.ready
  exact h.placed.facts r

lemma Station.coeff [GenericTheory] (h : Station o e s) (he : e ∈ Icc 0 1e-30) :
    almost (o.A s) 1e-30 ∧ small (o.D s) 1e-30 ∧ small (difZ o.A s 1) 1e-30 :=
  ⟨almost_iff.mpr (h.metric.trans he.2), small_iff.mpr (h.cross.trans he.2),
    small_iff.mpr (h.rate.trans he.2)⟩

lemma momentum_err [GenericTheory] (h : Station o e s) (he : e ∈ Icc 0 1e-30)
    (B : Basis) {M : K} (hM : M = 100 * B.q⁻¹)
    {x : K → Vec2 K} (hx : short (x s) M) (hw : short (vel lam x s) M) :
    near (momentum o lam x s) (vel lam x s 0) (vel lam x s 1) (1e-29 * M) := by
  have eqn : momentum o lam x s - vel lam x s =
      (o.A s - 1) *ᵥ vel lam x s + hand lam • (o.D s *ᵥ x s) := by
    rw [momentum, Screen.y, smul_add, add_sub_right_comm, Matrix.sub_mulVec,
      vel, Matrix.one_mulVec, Matrix.mulVec_smul]
  obtain ⟨ha, hd, _⟩ := h.coeff he
  change short (momentum o lam x s - vel lam x s) _
  rw [eqn, short]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two, Matrix.sub_apply, Matrix.one_apply, ite_true,
    ite_eq_right (show (0 : Fin 2) ≠ 1 by decide), ite_eq_right (show (1 : Fin 2) ≠ 0 by decide),
    sub_zero]
  weigh B [ha, hd, hx, hw, hand_abs lam, hM]

lemma Station.covMomentum_err [GenericTheory] (h : Station o e s) (he : e ∈ Icc 0 1e-30)
    {x : K → Vec2 K} (hx : short (x s) 100) (hw : short (vel lam x s) 100) :
    near (covMomentum o lam x s) (vel lam x s 0) (vel lam x s 1) 1e-25 := by
  let B := chooseWeights (q := 1) ⟨zero_lt_one, le_rfl⟩
  have hM : (100 : K) = 100 * B.q⁻¹ := by
    rw [show B.q = 1 by rfl, inv_one, mul_one]
  have ih := momentum_err h he B hM hx hw
  have eqn : covMomentum o lam x s - vel lam x s =
      (momentum o lam x s - vel lam x s) +
        hand lam • (2⁻¹ : K) • ((difZ o.A s 1 - o.D s - (o.D s)ᵀ) *ᵥ x s) := by
    rw [covMomentum, Screen.cov, smul_add, add_sub_right_comm, momentum]
  obtain ⟨_, hd, hd'⟩ := h.coeff he
  change short (covMomentum o lam x s - vel lam x s) _
  rw [eqn, short]
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Matrix.mulVec,
    dotProduct, Fin.sum_univ_two, Matrix.sub_apply, Matrix.transpose_apply]
  weigh weights [hd, hd', ih, hx, hand_abs lam]

/-- Read a rescaled Wronskian in terms of velocities and *reference*
position components `r, a, R, A`. -/
lemma wronskian [GenericTheory] (h : Station o e s) (he : e ∈ Icc 0 1e-30)
    (B : Basis) {M : K} (hM : M = 100 * B.q⁻¹)
    {x y : K → Vec2 K} {r a R A k : K}
    (hk : hand lam * bracket (o.state x s) (o.state y s) = k)
    (hx : near (x s) r a 1e-30 ∧ |r| ≤ 1 ∧ |a| ≤ 1)
    (hy : near (y s) R A 1e-30 ∧ |R| ≤ 1 ∧ |A| ≤ 1)
    (hv : short (vel lam x s) M)
    (hw : short (vel lam y s) M) :
    |k - ((r * vel lam y s 0 + a * vel lam y s 1) -
      (R * vel lam x s 0 + A * vel lam x s 1))| ≤ 1e-26 * M := by
  obtain ⟨xp, yp⟩ : short (x s) M ∧ short (y s) M := by weigh B [hx, hy, hM]
  have ex := momentum_err h he B hM xp hv
  have ey := momentum_err h he B hM yp hw
  have eqn : k = x s ⬝ᵥ momentum o lam y s - y s ⬝ᵥ momentum o lam x s := by
    rw [momentum, momentum, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      ← mul_sub, ← hk]
    rfl
  rw [eqn, dotProduct, dotProduct, Fin.sum_univ_two, Fin.sum_univ_two]
  weigh B [hM, hx, hy, hv, hw, ex, ey]

end

/-! ## Initial readings -/

structure Test (o : Screen) (t p lam amp y e : K) : Prop extends Signal o t p lam amp y e where
  tiny : p ∈ Ioc 0 1e-30

def beta (o : Screen) (lam : K) := o.twist / (9 * |lam|)

namespace Test
variable {o : Screen} {t p lam amp y e : K} (h : Test o t p lam amp y e)

local notation "U" => o.xu
local notation "N" => o.xn
local notation "V" => o.xv
local notation "wu" => vel lam U 0
local notation "wn" => vel lam N 0
local notation "wv" => vel lam V 0
local notation "g₀" => (amp * cos y)
local notation "g₁" => (amp * -sin y)
local notation "β" => beta o lam
local notation "ξ" => (|lam| * peek)

include h

lemma err : e ∈ Icc 0 1e-30 := ⟨h.error.1, h.error.2.trans h.tiny.2⟩

lemma pace : |lam| ∈ Icc 0.999 1.001 := by weigh weights [h.scale, h.tiny]

lemma nonzero : lam ≠ 0 := abs_pos.mp (by weigh weights [h.pace.1])

lemma twist_rate : β ∈ Icc 0.00001 0.000023 := by
  rw [beta]
  weigh weights [h.pace, h.twist]

-- g₀ and g₁ are the reference launch angular component and its rate for N and V.

lemma longitude :
    |g₀| ∈ Icc 0.4 1 ∧ |g₀⁻¹| ≤ 3 ∧ |g₁| ≤ 1 := by
  have cy : 0.6 ≤ cos y := by ktrigbox [h.start_ok]
  weigh weights [cy, h.amp_ok, abs_mul amp (cos y), abs_inv g₀]

lemma lon_ne : g₀ ≠ 0 :=
  abs_pos.mp (by weigh weights [h.longitude.1.1])

/-- Position components at launch with references. -/
lemma initial [GenericTheory] [ScreenAPI] :
    near (U 0) 1 0 1e-30 ∧ near (N 0) 0 g₀ 1e-30 ∧ near (V 0) 0 g₀ 1e-30 := by
  rw [h.zero.facts.at_launch (by simp only [h.time, zero_div])]
  have n := near_iff.mpr (h.n₀.trans h.tiny.2)
  exact ⟨near_iff.mpr (h.u₀.trans h.tiny.2), n, n⟩

lemma initial_short [GenericTheory] [ScreenAPI] {M : K} (hM : 100 ≤ M) :
    short (U 0) M ∧ short (N 0) M ∧ short (V 0) M := by
  weigh weights [hM, h.initial, h.longitude]

omit h in
/-- Exact oscillator at round time s, angular column. -/
lemma angle (amp y s : K) :
    amp * cos y * cos s + amp * -sin y * sin s = amp * cos (y + s) ∧
    amp * cos y * -sin s + amp * -sin y * cos s = amp * -sin (y + s) := by
  rw [K.cos_add, K.sin_add]
  constructor <;> karith

lemma phase :
    |ξ - peek| ≤ 1e-30 ∧ |lam * peek| ≤ 4 ∧ |ξ| ≤ 4 ∧ |peek| ≤ 4 ∧
    ξ ∈ Icc 0.29 0.31 := by
  rw [show ξ - peek = (|lam| - 1) * peek by rw [sub_mul, one_mul], peek]
  weigh weights [h.scale, h.tiny]

lemma probe_pos [GenericTheory] :
    |U (lam * peek) 0 - (1 * cosh ξ + 0 * sinh ξ)| ≤ 1e-27 ∧
    near (N (lam * peek)) (0 * cosh ξ + 0 * sinh ξ) (g₀ * cos ξ + g₁ * sin ξ) 1e-27 := by
  obtain ⟨dx, _, bx, bp, _⟩ := h.phase
  rw [(angle ..).1, one_mul, zero_mul, add_zero, zero_mul, add_zero]
  weigh weights [dx, h.radial, h.tiny, h.amp_ok, near_iff.mpr h.n₁, Round.cosh_lip bx bp]
    with [amp * cos (y + ξ) - amp * cos (y + peek)]

lemma probe_box :
    |cosh ξ| ≤ 2 ∧ sinh ξ ∈ Icc 0.2 0.4 ∧ sin ξ ∈ Icc 0.2 0.4 := by
  ktrigbox [h.phase.2.2.2.2]

/-! ## Recovering the velocities -/

section
variable (B : Basis) {M : K} (hM : M = 100 * B.q⁻¹)
include hM

omit h in
/-- Scalar inversion from a probe (sine not small). -/
lemma recover {x v r w z c s : K}
    (hx : |x - r| ≤ 1e-30)
    (hz : |z - (x * c + v * s)| ≤ 1e-30 * M)
    (hz' : |z - (r * c + w * s)| ≤ 1e-27)
    (hc : |c| ≤ 2) (hs : s ∈ Icc 0.2 0.4) :
    |v - w| ≤ 1e-25 * M := by
  have sn : s ≠ 0 := by weigh weights [hs.1]
  have e' : v - w = ((z - (r * c + w * s)) - (z - (x * c + v * s)) - (x - r) * c) / s := by
    rw [eq_div_iff sn]
    karith
  rw [e']
  weigh B [hM, hx, hz, hz', hc, hs]

lemma from_probe [ArcTheory] [ElemTheory] [GenericTheory] [ScreenAPI]
    (u : short wu M) (n : short wn M) :
    |wu 0 - 0| ≤ 1e-25 * M ∧ near wn 0 g₁ (1e-25 * M) := by
  obtain ⟨xu, xn, _⟩ := h.initial_short (M := M) (by weigh B [hM])
  obtain ⟨pu, pn⟩ := h.probe_pos
  have ht := h.phase.2.1
  have f := h.probe.facts
  have ru := (tracks h.probe.col_u f.u.hol_x ht h.err xu u).1
  have rn := (tracks h.probe.col_n f.n.hol_x ht h.err xn n).1
  obtain ⟨bu, bn, _⟩ := h.initial
  obtain ⟨c, s, k⟩ := h.probe_box
  exact ⟨recover B hM bu.1 ru.1 pu c s,
    recover B hM bn.1 rn.1 pn.1 c s,
    recover B hM bn.2 rn.2 pn.2 (by weigh weights) k⟩

lemma from_twist [GenericTheory] [ScreenAPI]
    (u : short wu M) (n : short wn M) (v : short wv M) :
    |β - (wn 0 - g₀ * wu 1)| ≤ 1e-26 * M ∧
    |0 - (wv 0 - g₀ * wu 1)| ≤ 1e-26 * M ∧
    |0 - (g₀ * wv 1 - g₀ * wn 1)| ≤ 1e-26 * M := by
  have f := h.zero.facts
  have un : hand lam * bracket (o.state U 0) (o.state N 0) = β := by
    rw [f.wr_un, h.factor, beta]
    have e' : hand lam * lam⁻¹ = |lam|⁻¹ := by
      unfold hand
      split
      next neg => rw [abs_of_neg neg, inv_neg, neg_one_mul]
      next pos => rw [abs_of_nonneg (le_of_not_gt pos), one_mul]
    rw [← div_div]
    karith [e' * o.twist]
  have uv : hand lam * bracket (o.state U 0) (o.state V 0) = 0 := by
    rw [f.wr_uv, mul_zero]
  have nv : hand lam * bracket (o.state N 0) (o.state V 0) = 0 := by
    rw [f.wr_nv, h.kappa, mul_zero, neg_zero, mul_zero]
  obtain ⟨hu, hn, hv⟩ := h.initial
  have z : |(0 : K)| ≤ 1 := by simp
  have g := h.longitude.1.2
  have cu := And.intro hu (And.intro (show |(1 : K)| ≤ 1 from abs_one.le) z)
  have cn := And.intro hn (And.intro z g)
  have cv := And.intro hv (And.intro z g)
  simpa only [zero_mul, one_mul, zero_add, add_zero] using
    And.intro (wronskian h.zero h.err B hM un cu cn u n)
      (And.intro (wronskian h.zero h.err B hM uv cu cv u v)
        (wronskian h.zero h.err B hM nv cn cv n v))

variable [ArcTheory] [ElemTheory] [GenericTheory] [ScreenAPI]

/-- The linear system: probe readings control `wu 0` and `wn`. Then
Wronskians give `wu 1` and `wv`. -/
lemma combine (u : short wu M) (n : short wn M) (v : short wv M) :
    near wu 0 (-β * g₀⁻¹) (1e-23 * M) ∧
    near wn 0 g₁ (1e-23 * M) ∧
    near wv (-β) g₁ (1e-23 * M) := by
  have eu : wu 1 - -β * g₀⁻¹ =
      ((β - (wn 0 - g₀ * wu 1)) + (wn 0 - 0)) * g₀⁻¹ := by
    karith [mul_inv_cancel₀ h.lon_ne * (wu 1)]
  have er : wv 0 - -β =
      (β - (wn 0 - g₀ * wu 1)) + (wn 0 - 0) - (0 - (wv 0 - g₀ * wu 1)) := by
    karith
  have ea : wv 1 - g₁ =
      (wn 1 - g₁) - (0 - (g₀ * wv 1 - g₀ * wn 1)) * g₀⁻¹ := by
    karith [mul_inv_cancel₀ h.lon_ne * (wv 1 - wn 1)]
  unfold near
  rw [eu, er, ea]
  weigh B [hM, h.longitude.2.1, h.from_probe B hM u n, h.from_twist B hM u n v]

lemma improve (u : short wu M) (n : short wn M) (v : short wv M) :
    size wu < M ∧ size wn < M ∧ size wv < M := by
  obtain ⟨ui, ni, vi⟩ : short wu (M / 2) ∧ short wn (M / 2) ∧ short wv (M / 2) := by
    weigh B [hM, h.combine B hM u n v, h.twist_rate, h.longitude]
  have hm : M / 2 < M := by weigh B [hM]
  exact ⟨(short_iff.mp ui).trans_lt hm, (short_iff.mp ni).trans_lt hm,
    (short_iff.mp vi).trans_lt hm⟩

end

omit h in
lemma pick {M : K} (hM : 100 ≤ M) : ∃ B : Basis, M = 100 * B.q⁻¹ := by
  have hc : (0 : K) < 100 := by norm_num
  have hm := hc.trans_le hM
  refine ⟨chooseWeights ⟨div_pos hc hm, (div_le_one hm).mpr hM⟩, ?_⟩
  change M = 100 * (100 / M)⁻¹
  rw [inv_div, mul_div_cancel₀ _ hc.ne']

variable [ArcTheory] [ElemTheory] [GenericTheory] [ScreenAPI]

-- Bootstrap with allowance the largest size, if too large.

lemma bounded :
    short wu 100 ∧ short wn 100 ∧ short wv 100 := by
  let M := max (size wu) (max (size wn) (size wv))
  simp only [short_iff]
  suffices M ≤ 100 from
    ⟨(le_max_left ..).trans this, max_le_iff.mp ((le_max_right ..).trans this)⟩
  by_contra! g
  obtain ⟨B, hM⟩ := pick g.le
  have u : short wu M := short_iff.mpr (le_max_left ..)
  have nv : max (size wn) (size wv) ≤ M := le_max_right ..
  obtain ⟨ui, ni, vi⟩ := h.improve B hM u (short_iff.mpr (max_le_iff.mp nv).1)
    (short_iff.mpr (max_le_iff.mp nv).2)
  exact (lt_irrefl M) (max_lt ui (max_lt ni vi))

lemma launch :
    near wu 0 (-β * g₀⁻¹) 1e-21 ∧
    near wn 0 g₁ 1e-21 ∧
    near wv (-β) g₁ 1e-21 := by
  obtain ⟨B, hM⟩ := pick le_rfl
  obtain ⟨u, n, v⟩ := h.bounded
  rw [show (1e-21 : K) = 1e-23 * 100 by karith]
  exact h.combine B hM u n v

end Test

/-! ## Gram geometry near diagonal -/

-- The U column points roughly along the radial axis. Both N and V point
-- roughly along the angular axis, positively or negatively according to amp.

def upright (x : Vec2 K) : Prop :=
  x 0 ∈ Icc 0.9 5 ∧ |x 1| ≤ 0.001

def wide (a : K) (y : Vec2 K) : Prop :=
  |y 0| ≤ 0.001 ∧ |y 1| ∈ Icc 0.2 1.1 ∧ 0.14 ≤ a * y 1

lemma oriented {x y : Vec2 K} {a : K} (hx : upright x) (hy : wide a y)
    (ha : |a| ∈ Icc 0.7 1) :
    a * (cols x y).det ∈ Icc 0.1 6 := by
  rw [Matrix.det_fin_two]
  change a * (x 0 * y 1 - y 0 * x 1) ∈ _
  rw [mul_sub, mul_left_comm a (x 0)]
  weigh weights [hx, hy, ha]

def sturdy (G : Mat2 K) : Prop :=
  G 0 0 ∈ Icc 1 300 ∧ G 1 1 ∈ Icc 0.2 30 ∧
  |G 0 1| ≤ 0.1 ∧ |G 1 0| ≤ 0.1

lemma sturdy.det {G : Mat2 K} (h : sturdy G) : G.det ∈ Icc 0.1 1e4 := by
  rw [Matrix.det_fin_two]
  weigh weights [h]

lemma sturdy_gram {G A : Mat2 K} {x y : Vec2 K} {a : K}
    (hx : upright x) (hy : wide a y) (ha : almost A 1e-30)
    (hg : mix (cols x y) A = (1 / 9 : K) • G) :
    sturdy G := by
  have diag : ((y 0 * A 0 1 + y 1 * A 1 1) * y 1) =
      y 0 * A 0 1 * y 1 + |y 1| ^ 2 * A 1 1 := by
    rw [sq_abs]
    karith
  have eqn : G = (9 : K) • mix (cols x y) A := by
    rw [hg, smul_smul, show (9 : K) * (1 / 9) = 1 by karith, one_smul]
  rw [eqn, sturdy, mix]
  simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Fin.sum_univ_two, cols, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.of_apply,
    smul_eq_mul]
  weigh weights [hx, hy, ha, diag]

/-! ## Target estimates -/

-- Track the launch estimates to the target, including covariant momenta.

def flies (s : K) : Prop := cosh s ∈ Icc 0.99 4.9 ∧ |sinh s| ≤ 5

lemma adjust {a b x v c s z : K}
    (hx : |x - a| ≤ 1e-30)
    (hv : |v - b| ≤ 1e-21)
    (hc : |c| ≤ 5)
    (hs : |s| ≤ 5)
    (hz : |z - (x * c + v * s)| ≤ 1e-30 * 100) :
    |z - (a * c + b * s)| ≤ 1e-19 := by
  weigh weights [hx, hv, hc, hs, hz] with [(x * c + v * s) - (a * c + b * s)]

def Details (y w : Vec2 K) (s : K) (a b c d : K) : Prop :=
  near y (a * cosh s + c * sinh s) (b * cos s + d * sin s) 1e-19 ∧
  near w (a * sinh s + c * cosh s) (b * -sin s + d * cos s) 1e-19

lemma Tracks.refine {x v y w : Vec2 K} {a b c d s : K}
    (h : Tracks x v s y w (1e-30 * 100)) (hf : flies s)
    (hx : near x a b 1e-30) (hv : near v c d 1e-21) :
    Details y w s a b c d := by
  obtain ⟨C, P, Q, R⟩ :
      |cosh s| ≤ 5 ∧ |cos s| ≤ 5 ∧ |sin s| ≤ 5 ∧ |-sin s| ≤ 5 := by
    weigh weights [hf]
  exact
    ⟨⟨adjust hx.1 hv.1 C hf.2 h.1.1, adjust hx.2 hv.2 P Q h.1.2⟩,
     adjust hx.1 hv.1 hf.2 C h.2.1, adjust hx.2 hv.2 R P h.2.2⟩

namespace Test
variable {o : Screen} {t p lam amp y e : K} (h : Test o t p lam amp y e)

local notation "s" => (lam * t)
local notation "X" => o.xu s
local notation "Y" => o.xn s
local notation "Z" => o.xv s
local notation "J" => covMomentum o lam o.xv s
local notation "A" => o.A s
local notation "U" => o.xu
local notation "V" => o.xv
local notation "β" => beta o lam
local notation "τ" => (|lam| * t)
local notation "θ" => (y + |lam| * t)
local notation "g" => (amp * cos θ)
local notation "g'" => (amp * -sin θ)

include h

/-- Phase stays in the stripe. -/
lemma stripe : |s| ≤ 4 ∧ τ ∈ Icc (-2.16) 2.16 ∧ θ ∈ Icc (-1.26) 1.26 := by
  have e' : θ = (y + t) + (|lam| - 1) * t := by karith
  weigh weights [h.start_ok, h.span, h.pace, e']

lemma flight : flies τ := by ktrigbox [h.stripe.2.1]

lemma target_angle : |g| ∈ Icc 0.21 1 ∧ 0.147 ≤ amp * g := by
  have hc : 0.301 ≤ cos θ := by ktrigbox [h.stripe.2.2]
  rw [← mul_assoc, ← sq, ← sq_abs]
  weigh weights [hc, h.amp_ok, abs_mul amp (cos θ)]

lemma width {v : Vec2 K} (hv : |v 0| ≤ 0.001)
    (ha : |v 1 - g| ≤ 1e-19) : wide amp v := by
  refine ⟨hv, ?_⟩
  weigh weights [ha, h.target_angle, h.amp_ok, abs_abs_sub_abs_le_abs_sub (v 1) g]
    with [amp * v 1 - amp * g]

variable [ArcTheory] [ElemTheory] [GenericTheory] [ScreenAPI]

omit [ScreenAPI] in
lemma details (x : K → Vec2 K) {a b c d : K}
    (hx : near (x 0) a b 1e-30)
    (hv : near (vel lam x 0) c d 1e-21)
    (hu : |a| ≤ 1 ∧ |b| ≤ 1 ∧ |c| ≤ 1 ∧ |d| ≤ 1)
    (hf : Round.follows s e x)
    (hc : o.Column s x) :
    Details (x s) (vel lam x s) τ a b c d := by
  obtain ⟨bx, bv⟩ : short (x 0) 100 ∧ short (vel lam x 0) 100 := by
    weigh weights [hx, hv, hu]
  exact (tracks hf hc.hol_x h.stripe.1 h.err bx bv).refine h.flight hx hv

lemma radial_col : upright X ∧ short (covMomentum o lam U s) 100 := by
  have hd := h.details _ h.initial.1 h.launch.1
    (by weigh weights [h.longitude, h.twist_rate]) h.here.col_u h.here.facts.u
  obtain ⟨u, x, x', v⟩ :
      upright X ∧ short X 100 ∧ short (vel lam U s) 100 ∧ short (vel lam U s) 10 := by
    weigh weights [hd, h.longitude, h.twist_rate, h.flight]
  exact ⟨u, by weigh weights [v, h.here.covMomentum_err h.err x x']⟩

lemma central_col : wide amp Y := by
  have hd := h.details _ h.initial.2.1 h.launch.2.1
    (by weigh weights [h.longitude]) h.here.col_n h.here.facts.n
  rw [Details, (angle ..).1] at hd
  exact h.width (by weigh weights [hd.1, h.flight]) hd.1.2

/-- Leaf column C¹ reading; the radial component drives the torque. -/
lemma leaf_details :
    near Z (-β * sinh τ) g 1e-19 ∧
    near J (-β * cosh τ) g' 1e-18 := by
  have hd := h.details _ h.initial.2.2 h.launch.2.2
    (by weigh weights [h.longitude, h.twist_rate]) h.here.col_v h.here.facts.v
  rw [Details, (angle ..).1, (angle ..).2, zero_mul, zero_add, zero_mul, zero_add] at hd
  obtain ⟨x, v⟩ : short Z 100 ∧ short (vel lam V s) 100 := by
    weigh weights [hd, h.flight, h.twist_rate, h.amp_ok]
  refine ⟨hd.1, ?_⟩
  weigh weights [hd.2, h.here.covMomentum_err h.err x v]

lemma leaf_col : wide amp Z ∧ short J 100 := by
  obtain ⟨r, f⟩ : |Z 0| ≤ 0.001 ∧ short J 100 := by
    weigh weights [h.leaf_details, h.flight, h.amp_ok, h.twist_rate]
  exact ⟨h.width r h.leaf_details.1.2, f⟩

lemma corrected : near (A *ᵥ Z) (-β * sinh τ) g 1e-18 := by
  have a := (h.here.coeff h.err).1
  have err : near (A *ᵥ Z) (Z 0) (Z 1) 1e-28 := by
    change short (A *ᵥ Z - Z) _
    rw [show A *ᵥ Z - Z = (A - 1) *ᵥ Z by rw [Matrix.sub_mulVec, Matrix.one_mulVec], short]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    weigh weights [a, h.leaf_col.1]
  weigh weights [h.leaf_details.1, err]

/-- Signed torque determinant estimate. -/
lemma turning : amp * det2 (A *ᵥ Z) J ∈ Icc 1e-7 1 := by
  let d := cos θ * cosh τ + sin θ * sinh τ
  -- Quantitative nondegeneracy of this explicit oscillator pair.
  have pos : 0.1 ≤ d := by
    have eqn : d = cos θ * cosh (θ - y) + sin θ * sinh (θ - y) := by
      rw [add_sub_cancel_left]
    rw [eqn]
    ktrigbox 5 [h.start_ok, h.stripe.2.2]

  have up : d ≤ 20 := by
    dsimp only [d]
    weigh weights [h.flight]
  have err : |amp * det2 (A *ᵥ Z) J - β * |amp| ^ 2 * d| ≤ 1e-12 := by
    rw [show β * |amp| ^ 2 * d = amp * ((-β * sinh τ) * g' - (-β * cosh τ) * g) by
      dsimp only [d]; rw [sq_abs]; karith]
    rw [det2, Matrix.det_fin_two]
    change |amp * ((A *ᵥ Z) 0 * J 1 - J 0 * (A *ᵥ Z) 1) - _| ≤ _
    weigh weights [h.leaf_details.2, h.corrected, h.amp_ok, h.twist_rate, h.flight]
  weigh weights [err, pos, up, h.amp_ok, h.twist_rate]

end Test

/-! ## Some ways to read prices -/

lemma exact_of_bounds {x : K} (h : x ∈ Icc 1e-20 1e20) :
    ExactPrice 0 x := by
  zprice +sign [h.1, h.2]

lemma price_of_bound {x : K} (h : |x| ≤ 1000) : Price 0 x := by
  zprice +sign [h]

lemma matrix_price {A : Mat2 K} (h : small A 1000) : Price 0 A := by
  intro i j
  apply price_of_bound
  fin_cases i <;> fin_cases j
  · exact h.1.1
  · exact h.1.2
  · exact h.2.1
  · exact h.2.2

lemma mix_price {H G : Mat2 K} (h : Price 0 H) (g : Price 0 G) :
    Price 0 (mix H G) := by
  simpa only [zero_add] using! (h.transposeZ.mul g).mul h

/-! ## Gram geometry and mismatch -/

lemma sturdy.price {G : Mat2 K} (h : sturdy G) :
    Price 0 G := matrix_price (by weigh weights [h])

lemma sturdy.exact {G : Mat2 K} (h : sturdy G) :
    ExactPrice 0 (G 0 0) ∧ ExactPrice 0 (G 1 1) ∧ ExactPrice 0 G.det := by
  obtain ⟨h₀, h₁, h₂⟩ :
      G 0 0 ∈ Icc 1e-20 1e20 ∧
      G 1 1 ∈ Icc 1e-20 1e20 ∧
      G.det ∈ Icc 1e-20 1e20 := by weigh weights [h.1, h.2.1, h.det]
  exact ⟨exact_of_bounds h₀, exact_of_bounds h₁, exact_of_bounds h₂⟩

lemma sturdy.norm {C : Mat2 K} (h : sturdy C) {p x : K}
    (hp : p ∈ Ioc 0 1e-30)
    (hx : |x| ∈ Icc (p ^ 30 / 10) (10 * p ^ 30))
    (vx : ExactPrice 0 x) :
    x ^ 2 * C 0 0 / C.det ∈ Ioc 0 (p ^ 55) ∧ ExactPrice 0 (x ^ 2 * C 0 0 / C.det) := by
  obtain ⟨v, _, d⟩ := h.exact
  constructor
  · have qp : 100 * p ∈ Ioc 0 1 :=
      ⟨mul_pos (by weigh weights) hp.1, by weigh weights [hp]⟩
    let B := chooseWeights qp
    have pq : p = B.q / 100 := by
      rw [show B.q = 100 * p by rfl, mul_div_cancel_left₀ p (by weigh weights)]
    rw [← sq_abs x]
    weigh B [h.1, h.det, hx, pq]
  · simpa only [mul_zero, zero_add, sub_zero] using ((vx.pow 2).mul v).div d

lemma sturdy.inv_quad {G : Mat2 K} (h : sturdy G)
    {x : K} (hx : ExactPrice 0 x) :
    ExactPrice 0 (![x, 0] ⬝ᵥ (G⁻¹ *ᵥ ![x, 0])) := by
  have inv : ExactPrice 0 (G⁻¹ 0 0) := by
    rw [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, Matrix.adjugate_fin_two]
    change ExactPrice 0 (G.det⁻¹ * G 1 1)
    simpa only [neg_zero, zero_add] using h.exact.2.2.inv.mul h.exact.2.1
  rw [dotProduct, Fin.sum_univ_two]
  change ExactPrice 0 (x * _ + 0 * _)
  rw [zero_mul, add_zero, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  change ExactPrice 0 (x * (G⁻¹ 0 0 * x + G⁻¹ 0 1 * 0))
  rw [mul_zero, add_zero]
  simpa only [zero_add] using hx.mul (inv.mul hx)

namespace Test
variable {o : Screen} {t p lam amp y e : K} (h : Test o t p lam amp y e)

local notation "s" => (lam * t)
local notation "G" => o.G t
local notation "C" => o.C t
local notation "a₀" => o.d.j o.ℓ 0

include h

lemma clock : o.time s = t := by simp only [h.time, mul_div_cancel_left₀ t h.nonzero]

lemma ready : ∃ g w, o.Ready g w t := by
  simpa only [h.clock] using h.here.ready

lemma mark [LensTheory] {f : Shot K} {r : Gear} {b : ℝ}
    (c : Scene o.toShaft t f r b) :
    ∃ g, o.Marked g f t := by
  obtain ⟨_, _, a⟩ := h.ready
  obtain ⟨g, token⟩ := c.token
  exact ⟨g, token, a.basis⟩

lemma tv_price (hp : ExactPrice 0 p) : ExactPrice 0 o.tv := by
  have hp30 : 0 < p ^ 30 := pow_pos h.tiny.1 _
  zprice +sign [hp, hp30, h.tv.1, h.tv.2]

lemma twist_price : ExactPrice 0 o.twist :=
  exact_of_bounds (by weigh weights [h.twist])

lemma central_price : ExactPrice 0 a₀ :=
  exact_of_bounds (by weigh weights [h.central])

lemma lo_det : o.lo.det = -1 := by
  obtain ⟨_, _, lo⟩ := h.axes
  rw [lo, Matrix.det_fin_two_of]
  karith

section
variable [ArcTheory] [ElemTheory] [GenericTheory] [ScreenAPI]

lemma central_sturdy : sturdy C := by
  apply sturdy_gram h.radial_col.1 h.central_col (h.here.coeff h.err).1
  simpa only [h.clock, h.weight] using! h.here.facts.central_gram

lemma leaf_sturdy : sturdy G := by
  apply sturdy_gram h.radial_col.1 h.leaf_col.1 (h.here.coeff h.err).1
  simpa only [h.clock, h.weight] using! h.here.facts.leaf_gram

lemma leaf_oriented : amp * (o.leaf s).det ∈ Icc 0.1 6 :=
  oriented h.radial_col.1 h.leaf_col.1 h.amp_ok

variable [LensTheory]

-- Central volume identity for the full chart Jacobian.

lemma jac : Low 0 (o.jac t).det := by
  obtain ⟨_, _, r⟩ := h.ready
  have eqn := r.volume.det
  rw [h.lo_det, neg_one_sq, mul_one] at eqn
  intro hi
  have vp : High 0 (- (a₀ ^ 2 * (C).det)) := by
    rw [← eqn]
    simpa only [mul_zero, zero_add] using h.det_price.mul_high
      (hi.pow (show 0 < 2 by decide))
  have vl : ExactPrice 0 (- (a₀ ^ 2 * (C).det)) := by
    simpa only [mul_zero, zero_add] using
      ((h.central_price.pow 2).mul h.central_sturdy.exact.2.2).neg
  exact vl.low vp

-- The tile coordinate has a tiny positive squared gradient.

lemma gradient (hp : ExactPrice 0 p) :
    Geod.bil (o.g t)⁻¹ (o.grad t) (o.grad t) ∈ Ioc 0 (p ^ 55) ∧
    ExactPrice 0 (Geod.bil (o.g t)⁻¹ (o.grad t) (o.grad t)) := by
  obtain ⟨_, _, r⟩ := h.ready
  rw [r.volume.norm h.jac.ne_zero]
  exact h.central_sturdy.norm h.tiny h.tv (h.tv_price hp)

lemma ratio : o.b t ∈ Icc 0.01 100 := by
  obtain ⟨_, _, r⟩ := h.here.ready
  have eqn := (h.here.placed.mismatch r (by rw [h.clock]; exact h.jac.ne_zero)).det
  rw [h.clock] at eqn
  have cen : amp * (o.central s).det ∈ Icc 0.1 6 :=
    oriented h.radial_col.1 h.central_col h.amp_ok
  have cn : amp * (o.central s).det ≠ 0 := by weigh weights [cen.1]
  have rat : o.b t = (amp * (o.leaf s).det) / (amp * (o.central s).det) := by
    rw [eqn, ← mul_assoc, mul_div_cancel_left₀ _ cn]
  weigh weights [rat, cen, h.leaf_oriented]

-- The mismatch yields separation: use the twist with kappa zero.

lemma gap {f : Shot K} {g : ℝ} (hp : ExactPrice 0 p) (m : o.Marked g f t) :
    ExactPrice 0 (f.separation (o.ℓ, t)) := by
  obtain ⟨_, _, r⟩ := h.ready
  have b := exact_of_bounds (x := o.b t) (by weigh weights [h.ratio])
  have x : ExactPrice 0 (o.twist / o.tv) := by
    simpa only [sub_zero] using h.twist_price.div (h.tv_price hp)
  rw [Shot.separation, m.token.facts.mismatch, m.token.g, eq_of_eventuallyEq_nhdsZ m.token.pos]
  change ExactPrice 0 (Geod.bil (o.g t) (o.M t) (o.M t) / 2)
  rw [r.separation h.jac.ne_zero b.ne_zero, Shaft.gap, h.kappa, zero_div]
  have two : ExactPrice 0 (2 : K) := by zprice []
  simpa only [mul_zero, zero_add, sub_zero] using
    ((b.pow 2).mul (h.leaf_sturdy.inv_quad x)).div two

end
end Test

/-! ## Torque and calibration -/

local notation "P" => (-1 / 1000 : K)

lemma chirp_price :
    Price 0 (Chirp.q 1 (1 : K)) ∧ Price 0 (Chirp.p 1 1 P) := by
  rw [Chirp.q, Chirp.p, inv_one]
  constructor <;> apply mix_price Price.one <;> zprice []

lemma cov_abs (o : Screen) (lam : K) (x : K → Vec2 K) (s : K) (i : Fin 2) :
    |o.cov x s i| = |covMomentum o lam x s i| := by
  rw [covMomentum, Pi.smul_apply, smul_eq_mul, abs_mul, hand_abs, one_mul]

lemma det2_smul (x y : Vec2 K) (c : K) :
    det2 x (c • y) = c * det2 x y := by
  simp only [det2, cols, Matrix.det_fin_two_of, Pi.smul_apply, smul_eq_mul]
  karith

-- Isolate the algebra of the torque numerator. The oriented-clock
-- momentum scales the second determinant by `hand lam`. Meanwhile
-- the first determinant changes sign due to the swap in H.

lemma torque_scale {n d i lam : K} (nz : lam ≠ 0)
    (eqn : (1 / 9) ^ 2 * lam⁻¹ * n = 2 * (d * -1) * i) :
    -n = 162 * |lam| * (d * (hand lam * i)) := by
  karith [eqn * lam, mul_inv_cancel₀ nz * n, hand_mul lam * (d * i)]

lemma torque_bounds {n d i lam amp : K}
    (eqn : -n = 162 * |lam| * (d * i))
    (ha : |amp| ∈ Icc 0.7 1)
    (hl : |lam| ∈ Icc 0.999 1.001)
    (hd : amp * d ∈ Icc 0.1 6)
    (hi : amp * i ∈ Icc 1e-7 1) :
    n ∈ Icc (-1e4) (-1e-7) := by
  have ap : 0 < |amp| := by weigh weights [ha.1]
  have eq' : d * i = (amp * d) * (amp * i) / |amp| ^ 2 := by
    rw [eq_div_iff (pow_ne_zero _ ap.ne'), sq_abs]
    karith
  weigh weights [eqn, ha, hl, hd, hi, eq']

namespace Test
variable {o : Screen} {t p lam amp y e : K} (h : Test o t p lam amp y e)

local notation "s" => (lam * t)
local notation "X" => o.xu s
local notation "Z" => o.xv s
local notation "H" => o.lo⁻¹
local notation "G" => o.G t
local notation "F" => o.F H t

include h

lemma inverse_det : (H).det = -1 := by
  rw [Matrix.det_nonsing_inv, h.lo_det, Ring.inverse_eq_inv, inv_neg, inv_one]

lemma inverse_mul : o.lo * H = 1 :=
  Matrix.mul_nonsing_inv _
    (isUnit_iff_ne_zero.mpr (by rw [h.lo_det]; exact neg_ne_zero.mpr one_ne_zero))

lemma inverse : ∃ z : K, |z| ≤ p ∧ H = !![0, 1; 1, -z] := by
  obtain ⟨z, zp, lo⟩ := h.axes
  refine ⟨z, zp, ?_⟩
  rw [Matrix.inv_def, h.lo_det, Ring.inverse_eq_inv, inv_neg, inv_one, neg_one_smul, lo,
    Matrix.adjugate_fin_two_of]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

lemma inverse_price : Price 0 H := by
  obtain ⟨z, zp, mat⟩ := h.inverse
  apply matrix_price
  rw [mat]
  change (|(0 : K)| ≤ 1000 ∧ |(1 : K)| ≤ 1000) ∧ |(1 : K)| ≤ 1000 ∧ |-z| ≤ 1000
  weigh weights [zp, h.tiny]

lemma column_swap (x y' : Vec2 K) : column (cols x y' * H) 0 = y' := by
  obtain ⟨_, _, mat⟩ := h.inverse
  rw [mat]
  ext i
  fin_cases i <;> simp [column, Matrix.mul_apply, Fin.sum_univ_two, cols]

lemma shear_diag :
    ∃ z, |z| ≤ p ∧ F 0 0 = G 1 1 ∧ F 0 1 = G 1 0 + G 1 1 * -z := by
  obtain ⟨z, zp, mat⟩ := h.inverse
  exact ⟨z, zp, by simp [Shaft.F, mix, mat, Matrix.mul_apply, Fin.sum_univ_two]⟩

lemma shear_det : (F).det = (G).det := by
  rw [Shaft.F, mix, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, h.inverse_det]
  karith

lemma pace_clock : HasDifZ o.time s 1 lam⁻¹ := by
  rw [h.time]
  have iden : HasDifZ (fun a => a) s 1 1 := .id
  simpa only [smul_eq_mul, mul_one, div_eq_inv_mul] using iden.const_smul lam⁻¹

variable [ArcTheory]

lemma derivative (hg : HolAt o.G t) :
    difZ o.G t 1 = (9 * lam) • difZ o.weightedGram s 1 := by
  have eqn : o.weightedGram = fun u => (1 / 9 : K) • o.G (o.time u) := by
    ext u : 1
    rw [Screen.weightedGram, h.weight]
  have hg' : HolAt o.G (o.time s) := by rw [h.clock]; exact hg
  rw [eqn, ((h.pace_clock.comp hg').const_smul (1 / 9)).difZ,
    h.clock, hg.difZ_eq_smul lam⁻¹, smul_smul, smul_smul]
  have sc : 9 * lam * ((1 / 9) * lam⁻¹) = 1 := by karith [mul_inv_cancel₀ h.nonzero]
  rw [mul_assoc, sc, one_smul]

omit [ArcTheory] in
lemma torque [ScreenAPI] : o.Torque s := by
  obtain ⟨_, _, r⟩ := h.here.ready
  exact h.here.placed.torque r

variable [ElemTheory] [GenericTheory] [ScreenAPI]

-- The decisive sign in the torque calculation. With the chosen chirp,
-- this will make the rate positive.

lemma num :
    Chirp.numerator F (mix H (difZ o.G t 1)) ∈ Icc (-1e4) (-1e-7) := by
  have eqn := h.torque.num H
  dsimp only at eqn
  have leaf : column (o.leaf s * H) 0 = Z := h.column_swap ..
  have mom : column (o.momenta s * H) 0 = o.cov o.xv s := h.column_swap ..
  rw [h.weight, Screen.pace, h.pace_clock.difZ, h.clock, Matrix.det_mul,
    h.inverse_det, leaf, mom] at eqn
  apply torque_bounds _ h.amp_ok h.pace h.leaf_oriented h.turning
  rw [covMomentum, det2_smul]
  exact torque_scale h.nonzero eqn

lemma ds (hg : HolAt o.G t) : Price 0 (mix H (difZ o.G t 1)) := by
  have leaf : Price 0 (o.leaf s) := by
    apply matrix_price
    change (|X 0| ≤ _ ∧ |Z 0| ≤ _) ∧ |X 1| ≤ _ ∧ |Z 1| ≤ _
    weigh weights [h.radial_col.1, h.leaf_col.1]
  have mom : Price 0 (o.momenta s) := by
    apply matrix_price
    change (|o.cov o.xu s 0| ≤ _ ∧ |o.cov o.xv s 0| ≤ _) ∧
      |o.cov o.xu s 1| ≤ _ ∧ |o.cov o.xv s 1| ≤ _
    simp only [cov_abs o lam]
    weigh weights [h.radial_col.2, h.leaf_col.2]
  have m : Price 0 (9 * lam) := price_of_bound (by weigh weights [h.pace])
  have two : Price 0 (2 : K) := Price.ofNat 2
  apply mix_price h.inverse_price
  rw [h.derivative hg, h.torque.dif]
  simpa only [zero_add] using m.smul (two.smul (leaf.transposeZ.mul mom))

lemma margins :
    0 < (F).det ∧
    0 < F 0 0 ∧
    o.tilt H P t ∈ Icc (-1) 1 ∧
    o.rate H P t ∈ Icc 1e-20 1e20 ∧
    o.charge H 1 t ∈ Icc 1e-20 1e20 := by
  obtain ⟨z, zp, d, sh⟩ := h.shear_diag
  rw [Shaft.tilt, Chirp.shear, Shaft.rate, Shaft.charge]
  weigh weights [d, sh, h.shear_det, h.num, h.leaf_sturdy, h.leaf_sturdy.det, zp, h.tiny]

lemma gamma_price : Price 0 (o.gamma t) ∧ Price 0 (o.gamma t)⁻¹ := by
  have x : Price 0 F := mix_price h.inverse_price h.leaf_sturdy.price
  have d : Low 0 (F).det := by rw [h.shear_det]; exact h.leaf_sturdy.exact.2.2.low
  exact ⟨x, by simpa using! x.matrix_invZ d⟩

lemma rate_price : ExactPrice 0 (o.rate H P t) :=
  exact_of_bounds h.margins.2.2.2.1

lemma charge_price : ExactPrice 0 (o.charge H 1 t) :=
  exact_of_bounds h.margins.2.2.2.2

variable [LensTheory] {f : Shot K} {r : Gear} {b : ℝ}

lemma label (c : Scene o.toShaft t f r b) : o.Label H 1 P b r f t := by
  obtain ⟨det, diag, tilt, rate, _⟩ := h.margins
  have gain : ExactPrice 0 (o.gain H 1 P t) := by
    rw [Shaft.gain]
    simpa only [sub_zero] using h.charge_price.div h.rate_price
  obtain ⟨lo, hi⟩ :
      10 ^ 6 * f.port ≤ o.b t ∧ 10 ^ 6 * f.port * o.b t ≤ 1 := by
    weigh weights [h.ratio, c.port]
  have fee := neg_nonpos.mpr (le_min c.η c.fee)
  exact {
    q := by rw [c.q, h.inverse_mul]
    p := by rw [c.p, h.inverse_mul]
    pos := zero_lt_one
    det := det
    diag := diag
    core_low := h.jac.mono c.fee
    opt_low := h.central_price.low.mono c.fee
    ratio_lower := lo
    ratio_upper := hi
    screen := h.gamma_price.1.mono fee
    screen_inv := h.gamma_price.2.mono fee
    price_q := by rw [c.q]; exact chirp_price.1.mono (neg_nonpos.mpr c.fee)
    price_p := by rw [c.p]; exact chirp_price.2.mono (neg_nonpos.mpr c.fee)
    charge_low := h.charge_price.low.mono c.fee
    tilt := tilt
    rate_pos := by weigh weights [rate.1]
    rate_low := h.rate_price.low.mono c.fee
    gain := gain.price
    gain_low := gain.low.mono c.cost }

lemma bright (c : Scene o.toShaft t f r b) (hp : ExactPrice 0 p) :
    Bright o.toShaft t f r b p := by
  obtain ⟨_, m⟩ := h.mark c
  have l := h.label c
  have fml := m.formulas l.toSetup
  exact {
    center := m.center l
    jac := h.jac
    square := (h.gradient hp).1
    norm := (h.gradient hp).2
    charge := by rw [fml.charge]; exact h.charge_price
    ds := by rw [m.gram.rate]; exact h.ds m.gram.hol
    rate := by rw [fml.rate]; exact h.rate_price
    speed := by rw [fml.rate]; exact h.margins.2.2.2.1.1
    separation := h.gap hp m }

end Test
end

public theorem provider [ArcTheory] [ElemTheory] [GenericTheory]
    [ScreenTheory] [LensTheory] :
    CalTheory where
  works := by
    refine ⟨1e-30, by norm_num, ?_⟩
    intro _ o t p lam amp y e f r b c tiny hp sig
    have h : Test o t p lam amp y e :=
      ⟨sig, by
        rw [show K.real 1e-30 = 1e-30 by
          erw [NNRatCast.toOfScientific_def, map_nnratCast]; rfl] at tiny
        exact tiny⟩
    exact h.bright c hp

end
end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Relay.Bridge.Lantern.Cal.provider

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge.Lantern.Cal
