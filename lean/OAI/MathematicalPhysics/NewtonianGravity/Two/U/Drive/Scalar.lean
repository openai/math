module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.U.Transmit.Defs
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import OAI.MathematicalPhysics.NewtonianGravity.Two.U.Drive.Box
public import Mathlib.Analysis.Real.Sqrt
import OAI.MathematicalPhysics.NewtonianGravity.TransmitBasic
import OAI.MathematicalPhysics.NewtonianGravity.Convergence
import Mathlib.Analysis.Calculus.ContDiff.Operations
import OAI.MathematicalPhysics.NewtonianGravity.Directional
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith

/-!
# Scalar Hénon dynamics at the saddle and the contacts

This file gives the scalar transmission setup, contact graphs,
signs of amplitudes and their derivatives, and some other seeds.
In particular, it completes the proof from the data hypotheses to
the actual contacts (`touch`, at the end).

## Hénon tails

We supply several half-orbit graphs, in particular near the tangencies.
At this point we just construct continuous graphs tending to the saddle,
with some Lipschitz bounds. Later we also need their derivatives; we can
use the general transmission theory for their existence.

* Comparison with the negative fixed point; convergence once a tail
  is sufficiently negative.
* Negative tail graph, including a transverse orbit seed and unbounded
  branch for large targets.
* Hénon map in the half-kick gauge. For a half-orbit (`Trail`), specifying
  position at site zero, its initial momentum is the half kick plus position at site one.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.U.Drive.Scalar

open Filter Set
open scoped Topology

/-- Range of Hénon parameters used. -/
structure Band (A : ℝ) : Prop where
  lo : 5.5 ≤ A
  hi : A ≤ 5.9

def fixedQ (A : ℝ) := -1 - Real.sqrt (A+1)

variable {A : ℝ}

namespace Band

variable (h : Band A)
include h

theorem fixedQ_le : fixedQ A ≤ -3 := by
  have w : 2 ≤ Real.sqrt (A+1) := Real.le_sqrt_of_sq_le (by linarith only [h.lo])
  unfold fixedQ
  linarith only [w]

theorem fixedQ_eq : (fixedQ A)^2 + fixedQ A + fixedQ A = A := by
  unfold fixedQ
  have w : 0 ≤ A+1 := by linarith only [h.lo]
  linear_combination Real.sq_sqrt w

theorem fixedTrail : Trail A (fixedQ A) (fun _ => fixedQ A) :=
  ⟨rfl, bounded_const _, fun _ => sub_eq_zero.mpr h.fixedQ_eq⟩

variable {q : ℝ} {x : ℕ → ℝ}

/-- Comparison: no tail position below the saddle, provided position zero
is not below. -/
theorem above (hx : Trail A q x) (hq : fixedQ A ≤ q) (j : ℕ) : fixedQ A ≤ x j := by
  have hz : fixedQ A - x 0 ≤ 0 := sub_nonpos.mpr (hq.trans_eq hx.center.symm)
  apply sub_nonpos.mp
  refine nonpos_recurrence (h.fixedTrail.bound.sub hx.bound) hz (fun i hi => ?_)
    (h.fixedTrail.row_sub hx) j
  unfold secant
  linarith only [hi, h.fixedQ_le]

omit h in
private theorem negStrong {x y : ℕ → ℝ} (hx : ∀ j, x (j+1) ≤ -2)
    (hy : ∀ j, y (j+1) ≤ -2) : Strong (secant x y) := by
  intro j
  apply le_trans _ (neg_le_abs _)
  unfold secant
  linarith only [hx j, hy j]

theorem goes (hx : Trail A q x) (k : ℕ) (hn : ∀ j, k ≤ j → x (j+1) ≤ -2) :
    Tendsto x atTop (𝓝 (fixedQ A)) := by
  have dec := (hx.shift k).jacobi h.fixedTrail
    (negStrong (fun j => hn (k+j) (by omega)) (fun _ => h.fixedQ_le.trans (by norm_num)))
  apply (tendsto_add_atTop_iff_nat k).mp
  have step (j) :
      dist (x (j+k)) (fixedQ A) ≤ (1/2:ℝ)^j * |x k - fixedQ A| := by
    rw [Real.dist_eq, Nat.add_comm]
    exact dec.decay j
  refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg) step ?_)
  simpa only [zero_mul] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num))
      |>.mul_const (|x k - fixedQ A|)

end Band

/-! ### The all-negative half-tail -/

def Dark (A q : ℝ) (x : ℕ → ℝ) : Prop :=
  Trail A q x ∧ ∀ j, x (j+1) ∈ Icc (-max 4 (-q)) (-2)

open Classical in
def dark (A q : ℝ) : ℕ → ℝ :=
  if h : ∃ x, Dark A q x then h.choose else 0

private theorem sq_close {x y d : ℝ} (hx : x ≤ -2) (hy : y ≤ -2)
    (h : |x^2 - y^2| ≤ d+d) : |x-y| ≤ (1/2)*d := by
  have g : 4 ≤ |x+y| := le_trans (by linarith only [hx, hy]) (neg_le_abs _)
  refine abs_le_of_mul (by norm_num) g ?_
  rw [← sq_sub_sq]
  exact h.trans_eq (by ring)

namespace Band

variable (h : Band A) {q p : ℝ}
include h

private theorem darkExists (hq : q ≤ 3.5) : ∃ x, Dark A q x := by
  let B := max 4 (-q)
  have b4 : 4 ≤ B := le_max_left ..
  have b2 : -B ≤ -2 := by linarith only [b4]
  have qB : q ∈ Icc (-B) 3.5 := ⟨neg_le.mp (le_max_right ..), hq⟩
  let K := Icc (-B) (-2)
  let F (u : ℕ → ℝ) (j : ℕ) := -Real.sqrt (A - start q u j - u (j+1))
  have step (u) (hu : ∀ j, u j ∈ K) (j) :
      F u j ∈ K ∧ (F u j)^2 = A - start q u j - u (j+1) := by
    have p : start q u j ∈ Icc (-B) 3.5 := by
      cases j
      · exact qB
      · exact ⟨(hu _).1, (hu _).2.trans (by norm_num)⟩
    have l : 2^2 ≤ A - start q u j - u (j+1) := by
      linarith only [h.lo, p.2, (hu (j+1)).2]
    have t : A - start q u j - u (j+1) ≤ B^2 := by
      linarith only [h.hi, p.1, (hu (j+1)).1, sq_nonneg (B-4), b4]
    refine ⟨⟨neg_le_neg (Real.sqrt_le_iff.mpr ⟨by linarith only [b4], t⟩),
      neg_le_neg (Real.le_sqrt_of_sq_le l)⟩, ?_⟩
    exact (neg_sq _).trans (Real.sq_sqrt (by linarith only [l]))
  have diam (u : ℕ → ℝ) (hu : ∀ j, u j ∈ K) : Close u (fun _ => -2) B := by
    intro j
    exact abs_le.mpr ⟨by linarith only [(hu j).1], by linarith only [b4, (hu j).2]⟩
  refine Exists.elim (box_fixed (c := 1/2) (by norm_num) (by norm_num) F (fun _ => K) B
    (fun _ => isClosed_Icc) (fun _ => ⟨b2, le_rfl⟩) diam (fun u hu j => (step u hu j).1) ?_) ?_
  · intro u v d hu hv c j
    apply sq_close (step u hu j).1.2 (step v hv j).1.2
    rw [(step u hu j).2, (step v hv j).2, sub_sub_sub_comm, sub_sub_sub_cancel_left]
    exact absub (absymm (c.start q j)) (c (j+1))
  · rintro u ⟨hu, he⟩
    refine ⟨start q u, ⟨rfl, ⟨B, ?_⟩, ?_⟩, hu⟩
    · rintro (_|j)
      · exact abs_le.mpr ⟨qB.1, hq.trans (by linarith only [b4])⟩
      · exact abs_le.mpr ⟨(hu j).1, (hu j).2.trans (by linarith only [b4])⟩
    · intro j
      have w := (step u hu j).2
      rw [he] at w
      change u j ^ 2 + _ + u (j+1) - A = 0
      rw [w]
      ring

theorem isDark (hq : q ≤ 3.5) : Dark A q (dark A q) := by
  rw [dark, dite_eq_left (h.darkExists hq)]
  exact (h.darkExists hq).choose_spec

theorem darkTrail (hq : q ≤ 3.5) : Trail A q (dark A q) := (h.isDark hq).1

theorem darkNeg (hq : q ≤ 3.5) (j) : dark A q (j+1) ≤ -2 := ((h.isDark hq).2 j).2

theorem darkClose (hp : p ≤ 3.5) (hq : q ≤ 3.5) : Close (dark A p) (dark A q) |p-q| :=
  (h.darkTrail hp).close (h.darkTrail hq) (negStrong (h.darkNeg hp) (h.darkNeg hq))

theorem darkFixed : dark A (fixedQ A) = fun _ => fixedQ A :=
  have q := h.fixedQ_le.trans (show (-3:ℝ) ≤ 3.5 by norm_num)
  (h.darkTrail q).eq h.fixedTrail
    (negStrong (h.darkNeg q) (fun _ => h.fixedQ_le.trans (by norm_num)))

private theorem darkSq (hq : q ≤ 3.5) :
    (dark A q 1)^2 + q + dark A q 2 = A := by
  have v := (h.darkTrail hq).solves 0
  unfold residual at v
  rw [(h.darkTrail hq).center] at v
  exact sub_eq_zero.mp v

theorem darkHigh (hq : q < -4) : |dark A q 1| ≤ 4*Real.sqrt (-q) := by
  have q0 : 0 ≤ -q := by linarith only [hq]
  have v := hq.le.trans (show (-4:ℝ) ≤ 3.5 by norm_num)
  have t := ((h.isDark v).2 1).1
  change -max 4 (-q) ≤ dark A q 2 at t
  rw [max_eq_right (by linarith only [hq])] at t
  apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))).mp
  rw [sq_abs, mul_pow, Real.sq_sqrt q0]
  linarith only [t, h.darkSq v, h.hi, hq]

theorem darkSlope (hp : p ≤ 3.5) (hq : q < -4) :
    |dark A p 1 - dark A q 1| ≤ (2 / Real.sqrt (-q)) * |p-q| := by
  have q0 : 0 < -q := by linarith only [hq]
  have s := Real.sqrt_pos.2 q0
  have v := hq.le.trans (show (-4:ℝ) ≤ 3.5 by norm_num)
  have t : Real.sqrt (-q) ≤ -(dark A q 1) := by
    apply Real.sqrt_le_iff.mpr
    have t₁ : dark A q 1 ≤ -2 := h.darkNeg v 0
    have t₂ : dark A q 2 ≤ -2 := h.darkNeg v 1
    exact ⟨by linarith only [t₁], by linarith only [t₂, h.darkSq v, h.lo]⟩
  have g : Real.sqrt (-q) ≤ |dark A p 1 + dark A q 1| :=
    le_trans (by linarith only [t, show dark A p 1 ≤ -2 from h.darkNeg hp 0]) (neg_le_abs _)
  have e : (dark A p 1)^2 - (dark A q 1)^2 = -((p-q) + (dark A p 2 - dark A q 2)) := by
    linear_combination h.darkSq hp - h.darkSq v
  refine abs_le_of_mul s g ?_
  rw [← mul_assoc, mul_div_cancel₀ _ s.ne', two_mul, ← sq_sub_sq, e, abs_neg]
  exact abadd le_rfl (h.darkClose hp v 2)

/-- Positive center intersection seed. -/
theorem darkMeet : ∃ q, 2 ≤ q ∧ q < 3.5 ∧ (q^2-A)/2 + dark A q 1 = 0 := by
  let f (q : ℝ) := (q^2-A)/2 + dark A q 1
  have b : (3.4:ℝ) < 3.5 := by norm_num
  have c : ContinuousOn f (Icc 2 3.4) := by
    unfold f
    apply ((continuousOn_id.pow 2 |>.sub continuousOn_const).div_const _).add
    refine Metric.continuousOn_iff.mpr fun p hp ε hε =>
      ⟨ε, hε, fun q hq hw => ?_⟩
    rw [Real.dist_eq] at hw ⊢
    exact (h.darkClose (hq.2.trans b.le) (hp.2.trans b.le) 1).trans_lt hw
  have lo : f 2 ≤ 0 := by
    have w : dark A 2 1 ≤ -2 := h.darkNeg (by norm_num) 0
    unfold f
    linarith only [h.lo, w]
  have hi : 0 ≤ f 3.4 := by
    have z : -4 ≤ dark A 3.4 2 :=
      le_trans (by norm_num) (((h.isDark b.le).2 1).1)
    unfold f
    linarith only [sq_nonneg (dark A 3.4 1 + 2.5), z, h.darkSq b.le, h.hi]
  obtain ⟨q, ⟨l,u⟩, e⟩ := intermediate_value_Icc (by norm_num) c ⟨lo,hi⟩
  exact ⟨q, l, u.trans_lt b, e⟩

end Band

/-! ### Seed graphs -/

/-- Position representation of a future branch via half-orbits. -/
structure Seed (A q : ℝ) (f : ℝ → ℕ → ℝ) : Prop where
  germ : ∀ᶠ x in 𝓝 q, Trail A x (f x) ∧ Close (f x) (f q) |x-q|
  tends : Tendsto (f q) atTop (𝓝 (fixedQ A))

theorem Band.darkSeed (h : Band A) {q : ℝ} (hq : q < 3.5) : Seed A q (dark A) where
  germ := (gt_mem_nhds hq).mono (fun x hx =>
    have v : x ≤ 3.5 := le_of_lt hx
    ⟨h.darkTrail v, h.darkClose v hq.le⟩)
  tends := h.goes (h.darkTrail hq.le) 0 (fun _ _ => h.darkNeg hq.le _)

/-- Choose trail germs near a contact. -/
def grow (X : Sample) (b : Bool) (q : ℝ) : ℕ → ℝ := by
  classical
  exact if h : ∃ y, Trail X.A q y ∧ Close y (X.x b) |q-X.q| then h.choose else 0

end OAI.MathematicalPhysics.NewtonianGravity.Two.U.Drive.Scalar

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.U.Drive.Sample.Certified

open Filter Scalar
open scoped Topology

variable {X T : Sample} {asym : Bool} (h : X.Certified asym T)
include h

theorem band : Band X.A := ⟨h.A_lo, h.A_hi⟩

private theorem growing (b) :
    ∀ᶠ q in 𝓝 X.q, Trail X.A q (grow X b q) ∧ Close (grow X b q) (X.x b) |q-X.q| := by
  filter_upwards [(h.trail b).perturb (h.x_lo b)] with q he
  unfold grow
  rw [dite_eq_left he]
  exact he.choose_spec

theorem grow_center (b) : grow X b X.q = X.x b := by
  funext j
  have c := (h.growing b).self_of_nhds.2 j
  rw [sub_self, abs_zero] at c
  exact sub_eq_zero.mp (abs_nonpos_iff.mp c)

theorem seed (b) : Seed X.A X.q (grow X b) :=
  { germ := by rw [h.grow_center]; exact h.growing b
    tends := by
      rw [h.grow_center]
      exact h.band.goes (h.trail b) 5 fun j hj =>
        (h.tail b j hj).trans (by norm_num) }

/-- Certified tangent, with a uniform quadratic error. -/
theorem tangent (b) : ∀ᶠ q in 𝓝 X.q, ∀ j,
    |grow X b q j - X.x b j - (q-X.q)*X.v b j| ≤ 0.1*(q-X.q)^2 := by
  have ev : ∀ᶠ q in 𝓝 X.q, |q-X.q| ≤ 0.5 :=
    Metric.eventually_nhds_iff.mpr
      ⟨0.5, by norm_num, fun _ u => ((Real.dist_eq ..).symm.trans_lt u).le⟩
  filter_upwards [h.growing b, ev] with q hg hd
  let a := secant (grow X b q) (X.x b)
  have sa : Strong a :=
    fun j => secant_low (h.x_lo b j) ((hg.2 _).trans hd)
  let d := q-X.q
  let y j := grow X b q j - X.x b j - d*X.v b j
  have bd : Bounded y :=
    (hg.1.bound.sub (h.trail b).bound).sub
      ⟨_, fun j => abmul le_rfl (h.v_bound b j)⟩
  refine jacobi_bound (x := y) bd sa ?_ (fun j => ?_)
  · rw [show y 0 = 0 by unfold y; rw [hg.1.center, x_zero, v_zero, mul_one]; exact sub_self _,
      abs_zero]
    exact mul_nonneg (by norm_num) (sq_nonneg _)
  · have e : row a y j = -(d * X.v b (j+1) * (grow X b q (j+1) - X.x b (j+1))) := by
      have s := hg.1.row_sub (h.trail b) j
      have v := (h.jacobi b).eqn j
      unfold row diagonal at v
      unfold row secant at s
      unfold row y a secant
      linear_combination s - d*v
    rw [e, abs_neg]
    have w := (h.v_hi b j).trans (show (0.18:ℝ) ≤ 0.2 by norm_num)
    refine (abmul (abmul le_rfl w) (hg.2 _)).trans_eq ?_
    change |d| * 0.2 * |d| = 2 * (0.1*d^2)
    rw [← sq_abs]
    ring

end OAI.MathematicalPhysics.NewtonianGravity.Two.U.Drive.Sample.Certified

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.U.Drive.Scalar

open Filter
open scoped Topology

/-! ### Scalar Hénon step -/

def half (A q : ℝ) : ℝ := (q^2-A)/2

def step (A : ℝ) : ℝ × ℝ ≃ ℝ × ℝ where
  toFun z :=
    let Q := z.2 - half A z.1
    (Q, -z.1 - half A Q)
  invFun z :=
    let Q := -z.2 - half A z.1
    (Q, z.1 + half A Q)
  left_inv := by
    rintro ⟨q,p⟩
    dsimp
    rw [neg_sub, sub_neg_eq_add, add_sub_cancel_left, sub_add_cancel]
  right_inv := by
    rintro ⟨q,p⟩
    dsimp
    rw [add_sub_cancel_right, neg_sub, sub_neg_eq_add, add_sub_cancel_left]

def reverse (z : ℝ × ℝ) : ℝ × ℝ := (z.1, -z.2)

variable {A q : ℝ}

theorem step_eq (A : ℝ) (z : ℝ × ℝ) :
    step A z = (z.2 - half A z.1, -z.1 - half A (z.2 - half A z.1)) := rfl

theorem step_rev (A : ℝ) (z : ℝ × ℝ) :
    (step A).symm (reverse z) = reverse (step A z) := by
  change (- -z.2 - _, z.1 + half A (- -z.2 - _)) = (_, -(-z.1 - _))
  rw [neg_neg, neg_sub, sub_neg_eq_add, add_comm]
  rfl

theorem step_rev_iter (A : ℝ) (z : ℝ × ℝ) (k : ℕ) :
    (step A).symm^[k] (reverse z) = reverse ((step A)^[k] z) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, step_rev, Function.iterate_succ_apply']

theorem Band.fixed_half (h : Band A) : half A (fixedQ A) = -fixedQ A := by
  unfold half
  linear_combination h.fixedQ_eq / 2

theorem Band.fixed_step (h : Band A) :
    step A (fixedQ A, 0) = (fixedQ A, 0) := by
  rw [step_eq]
  dsimp
  rw [h.fixed_half, zero_sub, neg_neg, h.fixed_half, sub_self]

/-- Half-orbit in step coordinates. -/
theorem trail_orbit {x : ℕ → ℝ} (hx : Trail A q x) (k : ℕ) :
    (step A)^[k] (q, half A q + x 1) = (x k, half A (x k) + x (k+1)) := by
  induction k with
  | zero =>
    rw [Function.iterate_zero_apply, hx.center]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, step_eq]
    dsimp
    rw [add_sub_cancel_left]
    apply congrArg (Prod.mk _)
    have v := hx.solves k
    unfold residual at v
    unfold half
    linear_combination -v

/-- Stable graph momentum from a seed. -/
def plus (A : ℝ) (f : ℝ → ℕ → ℝ) (x : ℝ) : ℝ := half A x + f x 1

namespace Seed

variable {f : ℝ → ℕ → ℝ}

theorem plus_lip (hf : Seed A q f) : ∃ K, ∀ᶠ x in 𝓝 q,
    dist (plus A f x) (plus A f q) ≤ K * dist x q := by
  refine ⟨|q|+2, ?_⟩
  filter_upwards [hf.germ, Metric.ball_mem_nhds q zero_lt_one] with x hx d
  rw [Metric.mem_ball, Real.dist_eq] at d
  have c : |(x+q)/2| ≤ |q|+1 := by
    rw [abs_div, abs_two]
    linarith only [abs_add_le x q, abnext d.le (show |q| ≤ |q| from le_rfl)]
  have e : plus A f x - plus A f q = (x+q)/2*(x-q) + (f x 1 - f q 1) := by
    unfold plus half
    ring
  rw [Real.dist_eq, Real.dist_eq, e]
  exact (abadd (abmul c le_rfl) (hx.2 1)).trans_eq (by ring)

variable {ι : Type*} {l : Filter ι} {x : ι → ℝ} {k : ι → ℕ}

private theorem tends_joint (hf : Seed A q f)
    (hx : Tendsto x l (𝓝 q)) (hk : Tendsto k l atTop) :
    Tendsto (fun i => f (x i) (k i)) l (𝓝 (fixedQ A)) := by
  apply (hf.tends.comp hk).congr_dist
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_
    (tendsto_iff_dist_tendsto_zero.mp hx)
  filter_upwards [hx.eventually hf.germ] with i hi
  rw [dist_comm, Real.dist_eq, Real.dist_eq]
  exact hi.2 _

theorem orbit_tends (hf : Seed A q f) (h : Band A)
    (hx : Tendsto x l (𝓝 q)) (hk : Tendsto k l atTop) :
    Tendsto (fun i => (step A)^[k i] (x i, plus A f (x i))) l (𝓝 (fixedQ A, 0)) := by
  have u := hf.tends_joint hx hk
  have v := hf.tends_joint hx ((tendsto_add_atTop_nat 1).comp hk)
  have w : Tendsto (fun i => half A (f (x i) (k i))) l (𝓝 (half A (fixedQ A))) :=
    ((u.pow 2).sub_const A).div_const 2
  rw [h.fixed_half] at w
  have z := u.prodMk_nhds (w.add v)
  rw [neg_add_cancel] at z
  exact z.congr' ((hx.eventually hf.germ).mono fun i hi => (trail_orbit hi.1 (k i)).symm)

end Seed

end OAI.MathematicalPhysics.NewtonianGravity.Two.U.Drive.Scalar

/-!
# Scalar transmission setup

Normalized frame of the negative Hénon saddle, and wrappers for using
transmission (`Transmit`) on scalar future graphs.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.U.Drive.Scalar

open Filter Symp Transmit
open scoped Topology ContDiff

def slope (A : ℝ) := Real.sqrt (fixedQ A ^ 2 - 1)
def rate (A : ℝ) := -fixedQ A - slope A
def unit (A : ℝ) := (Real.sqrt (2 * slope A))⁻¹

variable {A : ℝ}

namespace Band

variable (h : Band A)
include h

private theorem rad : 0 < fixedQ A ^ 2 - 1 := by
  linarith only [sq_nonneg (fixedQ A + 2), h.fixedQ_le]

theorem slope_pos : 0 < slope A := Real.sqrt_pos.mpr h.rad

theorem rate_eq : rate A * (-fixedQ A + slope A) = 1 := by
  unfold rate slope
  linear_combination - Real.sq_sqrt h.rad.le

private theorem expanding : 1 < -fixedQ A + slope A := by
  linarith only [h.fixedQ_le, h.slope_pos]

theorem rate_pos : 0 < rate A :=
  (mul_lt_mul_iff_left₀ (zero_lt_one.trans h.expanding)).mp (by
    rw [zero_mul, h.rate_eq]
    exact zero_lt_one)

theorem rate_lt : rate A < 1 :=
  (mul_lt_mul_iff_left₀ (zero_lt_one.trans h.expanding)).mp (by
    rw [h.rate_eq, one_mul]
    exact h.expanding)

theorem unit_pos : 0 < unit A :=
  inv_pos.mpr (Real.sqrt_pos.mpr (mul_pos zero_lt_two h.slope_pos))

theorem unit_eq : 2 * unit A ^ 2 * slope A = 1 := by
  have hp := mul_pos zero_lt_two h.slope_pos
  rw [mul_comm 2, mul_assoc, unit, inv_pow, Real.sq_sqrt hp.le, inv_mul_cancel₀ hp.ne']

end Band

section

variable (Z : Type) [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]

/-- Frame used both here (Z = ℝ) and for the doubled system. -/
def basisMap (A : ℝ) : Op (Z × Z) :=
  let p := ContinuousLinearMap.fst ℝ Z Z
  let q := ContinuousLinearMap.snd ℝ Z Z
  (unit A • (p+q)).prod ((unit A * slope A) • (q-p))

theorem basis_apply (A : ℝ) (z : Z × Z) :
    basisMap Z A z = (unit A • (z.1 + z.2), (unit A * slope A) • (z.2 - z.1)) := rfl

theorem Band.basis_preserves (h : Band A) :
    Preserves (canon Z) (canon Z) (basisMap Z A) := by
  rintro ⟨x,y⟩ ⟨z,t⟩
  simp only [canon_apply, basis_apply, real_inner_smul_left, real_inner_smul_right,
    inner_add_left, inner_sub_right]
  rw [real_inner_comm z x, real_inner_comm t y, real_inner_comm z y, real_inner_comm x t]
  linear_combination (inner ℝ x t - inner ℝ z y) * h.unit_eq

end

private theorem dx_half {z v : ℝ × ℝ} {f : ℝ × ℝ → ℝ} {a : ℝ}
    (hf : Dx z v f a) : Dx z v (fun t => half A (f t)) (f z * a) :=
  (((hf.pow 2).sub_const A).div_const 2).congr (by push_cast; ring)

private theorem step_diff (A : ℝ) (z v : ℝ × ℝ) :
    fderiv ℝ (step A) z v =
      (v.2 - z.1 * v.1, -v.1 - (step A z).1 * (v.2 - z.1 * v.1)) := by
  have q := (Dx.id z v).fst
  have r := (Dx.id z v).snd.sub (dx_half (A := A) q)
  exact (r.prodMk (q.neg.sub (dx_half (A := A) r))).eq

theorem step_smooth (A : ℝ) : ContDiff ℝ ω (step A) := by
  have hh : ContDiff ℝ ω (half A) :=
    ((contDiff_id.pow 2).sub contDiff_const).div_const _
  have cy := contDiff_snd (𝕜 := ℝ) (F := ℝ) |>.sub (hh.comp contDiff_fst)
  exact cy.prodMk (contDiff_fst.neg.sub (hh.comp cy))

private theorem step_chart (A : ℝ) : IsChart (canon ℝ) (canon ℝ) (step A) 1 where
  ne := one_ne_zero
  analytic := step_smooth A
  preserves z := by
    rw [one_smul]
    intro x y
    simp only [canon_apply, step_diff, Real.inner_apply]
    ring

def origin (A : ℝ) : ℝ × ℝ := (fixedQ A, 0)

theorem Band.step_basis (h : Band A) (x y : ℝ) :
    fderiv ℝ (step A) (origin A) (basisMap ℝ A (x, rate A * y)) =
      basisMap ℝ A (rate A * x, y) := by
  have re : -fixedQ A - slope A = rate A := rfl
  have f : unit A * slope A * (rate A * y - x) - fixedQ A * (unit A * (x + rate A * y)) =
      unit A * (rate A * x + y) := by
    linear_combination
      unit A * y * h.rate_eq + unit A * x * re
  rw [step_diff, origin, h.fixed_step]
  simp only [basis_apply, smul_eq_mul, f]
  congr 1
  linear_combination
    unit A * x * h.rate_eq + unit A * y * re

/-- Use a dummy parameter. -/
def saddle (A : ℝ) : Saddle ℝ ℝ where
  p0 := 0
  f _ := step A
  o _ := origin A
  L _ := basisMap ℝ A
  d _ := rate A • 1
  r := rate A

theorem Band.valid (h : Band A) : Valid (saddle A) where
  family := {
    chart := Eventually.of_forall fun _ => step_chart A
    smooth := fun _ => ((step_smooth A).comp contDiff_snd).contDiffAt
  }
  smooth_o := contDiffAt_const
  smooth_L := contDiffAt_const
  smooth_d := contDiffAt_const
  frame := Eventually.of_forall fun _ =>
    { fixed := h.fixed_step
      preserves := h.basis_preserves _
      intertwine := fun x y => by
        dsimp [saddle]
        rw [adj_smul, adj_one]
        exact h.step_basis x y }
  pos := h.rate_pos
  lt := h.rate_lt
  scale x := by
    change ‖rate A * x‖ = rate A * _
    rw [norm_mul, Real.norm_of_nonneg h.rate_pos.le]

structure Setup (A : ℝ) : Prop extends Band A where
  K : TransmissionAt (saddle A)

theorem Band.setup (h : Band A) (T : Transmission) : Setup A := ⟨h, T.forSaddle h.valid⟩

/-! ### Stable graphs -/

/-- Forward graph in the scalar system. -/
structure Stable (A : ℝ) (f : ℝ → ℝ) (q : ℝ) : Prop where
  smooth : ContDiffAt ℝ ω f q
  tends : Tendsto (fun z : ℕ × ℝ => (step A)^[z.1] (z.2, f z.2))
    (atTop ×ˢ 𝓝 q) (𝓝 (origin A))

def station (f : ℝ → ℝ) : Station ℝ ℝ := ⟨fun _ => Equiv.refl _, fun _ => f⟩

def amplitude (A : ℝ) (f : ℝ → ℝ) : ℝ → ℝ :=
  amp (saddle A) false (station f) 0

variable {f : ℝ → ℝ} {q : ℝ}

theorem Stable.stableAt (hf : Stable A f q) : StableAt (saddle A) (station f) q where
  family := Family.refl
  smooth := hf.smooth.comp ((saddle A).p0, q) contDiffAt_snd
  tendsto := hf.tends.comp (tendsto_fst.prodMk ((continuous_snd.tendsto _).comp tendsto_snd))

private theorem of_stableAt (hf : StableAt (saddle A) (station f) q) : Stable A f q where
  smooth := hf.smooth.comp q (contDiffAt_const.prodMk contDiffAt_id)
  tends := hf.tendsto.comp (tendsto_fst.prodMk (tendsto_const_nhds.prodMk_nhds tendsto_snd))

theorem Stable.unstableAt (hf : Stable A f q) : UnstableAt (saddle A) (station (-f)) q where
  family := Family.refl
  smooth := hf.smooth.neg.comp ((saddle A).p0, q) contDiffAt_snd
  tendsto := by
    have r : Tendsto reverse (𝓝 (origin A)) (𝓝 (origin A)) := by
      have u : Continuous reverse := continuous_fst.prodMk continuous_snd.neg
      have w := u.tendsto (origin A)
      rwa [show reverse (origin A) = origin A by unfold reverse origin; simp only [neg_zero]] at w
    exact (r.comp hf.stableAt.tendsto).congr' (Eventually.of_forall fun z =>
      (step_rev_iter A (z.2.2, f z.2.2) z.1).symm)

theorem Stable.diff (hf : Stable A f q) : DifferentiableAt ℝ f q :=
  hf.smooth.differentiableAt (by simp)

variable (h : Setup A)
include h

theorem Seed.stable {x : ℝ → ℕ → ℝ} (hx : Seed A q x) : Stable A (plus A x) q := by
  have t := hx.orbit_tends h.toBand
    (tendsto_snd (f := atTop (α := ℕ))) tendsto_fst
  refine ⟨?_, t⟩
  obtain ⟨K, hl⟩ := hx.plus_lip
  obtain ⟨b,e⟩ := h.K.continue_branch (b := false) Family.refl hl t
  exact (b.smooth.comp q (contDiffAt_const.prodMk contDiffAt_id)).congr_of_eventuallyEq e.symm

theorem Stable.near (hf : Stable A f q) : ∀ᶠ x in 𝓝 q, Stable A f x :=
  (h.K.branch hf.stableAt).nearby.mono fun _ => of_stableAt

theorem Stable.amplitude_smooth (hf : Stable A f q) : ContDiffAt ℝ ω (amplitude A f) q :=
  (h.K.branch hf.stableAt).amp_smooth.comp q (contDiffAt_const.prodMk contDiffAt_id)

theorem Stable.deriv_amplitude_ne (hf : Stable A f q) : deriv (amplitude A f) q ≠ 0 := by
  rw [← fderiv_apply_one_eq_deriv]
  exact fun e => one_ne_zero ((h.K.branch hf.stableAt).amp_invertible.injective
    (e.trans (map_zero _).symm))

/-- Position after k scalar iterates. -/
def position (A : ℝ) (f : ℝ → ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  ((step A)^[k] (x, f x)).1

theorem Stable.leading (hf : Stable A f q) : CConv ω atTop q
    (fun k x => (rate A ^ k)⁻¹ * (position A f k x - fixedQ A))
    (fun x => unit A * amplitude A f x) := by
  have w := ((h.K.branch hf.stableAt).orbit_base rfl).fst
  have e (x) :
      unit A * amplitude A f x =
        ((saddle A).L (saddle A).p0 (axis false (amplitude A f x))).1 := by
    change _ = (basisMap ℝ A (_, 0)).1
    rw [basis_apply, add_zero]
    rfl
  rw [funext e]
  exact w

private theorem amplitude_eq (hf : Stable A f q) :
    amp (saddle A) true (station (-f)) 0 q = amplitude A f q := by
  apply mul_left_cancel₀ h.toBand.unit_pos.ne'
  apply tendsto_nhds_unique _ (hf.leading h).tendsto_center
  have w := ((h.K.branch hf.unstableAt).orbit_base rfl).fst.tendsto_center
  have e (a : ℝ) :
      ((saddle A).L (saddle A).p0 (axis true a)).1 = unit A * a := by
    change (basisMap ℝ A (0, a)).1 = _
    rw [basis_apply, zero_add]
    rfl
  rw [e] at w
  refine w.congr' (Eventually.of_forall fun k => ?_)
  change (rate A ^ k)⁻¹ * (((step A).symm^[k] (reverse (q, f q))).1 - fixedQ A) = _
  rw [step_rev_iter]
  rfl

theorem Stable.amplitude_rev (hf : Stable A f q) :
    amp (saddle A) true (station (-f)) 0 =ᶠ[𝓝 q] amplitude A f :=
  (hf.near h).mono fun _ => amplitude_eq h

theorem Stable.amplitude_ne (hf : Stable A f q) (hq : q ≠ fixedQ A) :
    amplitude A f q ≠ 0 :=
  fun e => hq (congrArg Prod.fst ((h.K.branch hf.stableAt).amp_eq_zero.mp e))

omit h in
theorem Seed.position_eq {x : ℝ → ℕ → ℝ} (hx : Seed A q x) :
    ∀ᶠ p in 𝓝 q, ∀ k, position A (plus A x) k p = x p k :=
  hx.germ.mono fun _ hp k => congrArg Prod.fst (trail_orbit hp.1 k)

theorem Seed.amplitude_pos {x : ℝ → ℕ → ℝ} (hx : Seed A q x) (hq : fixedQ A < q) :
    0 < amplitude A (plus A x) q := by
  refine lt_of_le_of_ne ?_ ((hx.stable h).amplitude_ne h hq.ne').symm
  apply (mul_le_mul_iff_right₀ h.toBand.unit_pos).mp
  rw [mul_zero]
  apply ge_of_tendsto' ((hx.stable h).leading h).tendsto_center
  intro k
  rw [hx.position_eq.self_of_nhds]
  exact mul_nonneg (inv_nonneg.mpr (pow_nonneg h.toBand.rate_pos.le _))
    (sub_nonneg.mpr (h.toBand.above hx.germ.self_of_nhds.1 hq.le k))

omit h

/-- Derivative convergence in one dimension. -/
theorem conv_deriv {ι : Type*} {l : Filter ι} {g : ι → ℝ → ℝ}
    (c : CConv ω l q g f) : CConv ω l q (fun i => deriv (g i)) (deriv f) :=
  (c.fderiv (k' := ω) le_top).clm_apply (cConv_const (b := (1:ℝ)) tendsto_const_nhds)

include h in
theorem Stable.amplitude_negative_slope (hf : Stable A f q) {v : ℕ → ℝ}
    (hp : ∀ k, HasDerivAt (position A f k) (v k) q)
    (hv : ∀ᶠ k in atTop, v k ≤ 0) :
    deriv (amplitude A f) q < 0 := by
  have u := ((hf.amplitude_smooth h).differentiableAt (by simp)).hasDerivAt
  have ht := (conv_deriv (hf.leading h)).tendsto_center
  rw [(u.const_mul _).deriv] at ht
  refine lt_of_le_of_ne ?_ (hf.deriv_amplitude_ne h)
  apply (mul_le_mul_iff_right₀ h.toBand.unit_pos).mp
  rw [mul_zero]
  apply le_of_tendsto ht
  refine hv.mono fun k hk => ?_
  rw [(((hp k).sub_const _).const_mul _).deriv]
  exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (pow_nonneg h.toBand.rate_pos.le k)) hk

/-! ### Crossings and touches -/

/-- A pair of graphs. f is used forward, g in reverse time (with momentum
sign reversed). -/
structure Joint where
  f : ℝ → ℝ
  g : ℝ → ℝ
  q : ℝ

namespace Joint

def gap (C : Joint) := fun x => C.f x + C.g x
def s (C : Joint) (A : ℝ) := amplitude A C.f C.q
def u (C : Joint) (A : ℝ) := amplitude A C.g C.q
def ds (C : Joint) (A : ℝ) := deriv (amplitude A C.f) C.q
def du (C : Joint) (A : ℝ) := deriv (amplitude A C.g) C.q
def tilt (C : Joint) := deriv C.gap C.q

def factor (C : Joint) (A : ℝ) := -(C.ds A * C.du A) / C.tilt

end Joint

structure Meets (A : ℝ) (C : Joint) : Prop where
  left : Stable A C.f C.q
  right : Stable A C.g C.q
  zero : C.gap C.q = 0

structure Crossing (A : ℝ) (C : Joint) : Prop extends Meets A C where
  ne : C.tilt ≠ 0

structure Touch (A : ℝ) (C : Joint) : Prop extends Meets A C where
  slope : C.tilt = 0
  quadratic : ∀ᶠ x in 𝓝 C.q, 0.5*(x-C.q)^2 ≤ C.gap x
  s_pos : 0 < C.s A
  u_pos : 0 < C.u A
  ds_neg : C.ds A < 0
  du_neg : C.du A < 0

theorem Meets.smooth {C : Joint} (hc : Meets A C) : ContDiffAt ℝ ω C.gap C.q :=
  hc.left.smooth.add hc.right.smooth

include h in
theorem Crossing.factor_ne {C : Joint} (hc : Crossing A C) : C.factor A ≠ 0 :=
  div_ne_zero (neg_ne_zero.mpr
    (mul_ne_zero (hc.left.deriv_amplitude_ne h) (hc.right.deriv_amplitude_ne h))) hc.ne

private theorem half_deriv (A q : ℝ) : HasDerivAt (half A) q q := by
  unfold half
  simp only [sq]
  have w := (((hasDerivAt_id' q).mul (hasDerivAt_id' q)).sub_const A).div_const 2
  rwa [show (1 * q + q * 1)/2 = q by ring] at w

def high (A q : ℝ) := -dark A q 1

include h

theorem dark_stable (hq : q < 3.5) : Stable A (plus A (dark A)) q :=
  (h.toBand.darkSeed hq).stable h

private theorem dark_diff (hq : q < 3.5) :
    DifferentiableAt ℝ (fun x => dark A x 1) q := by
  have e : (fun x => dark A x 1) = plus A (dark A) - half A :=
    funext fun _ => (add_sub_cancel_left ..).symm
  rw [e]
  exact (dark_stable h hq).diff.sub (half_deriv ..).differentiableAt

theorem high_spec (hq : q < -4) :
    DifferentiableAt ℝ (high A) q ∧ |high A q| ≤ 4 * Real.sqrt (-q) ∧
      |deriv (high A) q| ≤ 2 / Real.sqrt (-q) := by
  have qh := hq.trans (show (-4:ℝ) < 3.5 by norm_num)
  refine ⟨(dark_diff h qh).neg, (abs_neg _).trans_le (h.toBand.darkHigh hq),
    norm_deriv_le_of_lip' (f := high A) (x₀ := q)
      (div_nonneg zero_le_two (Real.sqrt_nonneg _)) ?_⟩
  filter_upwards [gt_mem_nhds qh] with x hx
  rw [high, high, neg_sub_neg, Real.norm_eq_abs, abs_sub_comm]
  exact h.toBand.darkSlope (le_of_lt hx) hq

omit h in
private def darkJoint (A q : ℝ) : Joint := ⟨plus A (dark A), plus A (dark A), q⟩

private theorem dark_meeting (hq : q < 3.5) (hz : plus A (dark A) q = 0) :
    Meets A (darkJoint A q) ∧ |(darkJoint A q).tilt - 2*q| ≤ 2 := by
  let f := plus A (dark A)
  have st : Stable A f q := dark_stable h hq
  change f q = 0 at hz
  have hz' : f q + f q = 0 := by rw [hz, add_zero]
  refine ⟨⟨st, st, hz'⟩, ?_⟩
  let c := deriv (fun x => dark A x 1) q
  have d : HasDerivAt f (q + c) q := (half_deriv ..).add (dark_diff h hq).hasDerivAt
  have e : (darkJoint A q).tilt = (q+c) + (q+c) := (d.add d).deriv
  rw [e, show q+c+(q+c)-2*q = 2*c by ring, abs_mul, abs_two]
  have w : ‖deriv (fun x => dark A x 1) q‖ ≤ 1 := by
    refine norm_deriv_le_of_lip' zero_le_one ((gt_mem_nhds hq).mono fun x hx => ?_)
    rw [one_mul]
    exact h.toBand.darkClose (le_of_lt hx) hq.le 1
  exact (mul_le_mul_of_nonneg_left w zero_le_two).trans_eq (mul_one _)

/-- Positive factor seed: the stationary point itself. -/
theorem Setup.base_pos :
    ∃ C : Joint, Crossing A C ∧ C.f = C.g ∧ 0 < C.factor A := by
  let q := fixedQ A
  have ql : q ≤ -3 := h.toBand.fixedQ_le
  have hz : plus A (dark A) q = 0 := by
    unfold q
    rw [plus, h.toBand.fixed_half, h.toBand.darkFixed, neg_add_cancel]
  obtain ⟨m, mt⟩ := dark_meeting h (ql.trans_lt (by norm_num)) hz
  have n : (darkJoint A q).tilt < 0 := by linarith only [(abs_le.mp mt).2, ql]
  exact ⟨_, ⟨m, n.ne⟩, rfl, div_pos_of_neg_of_neg
    (neg_neg_of_pos (mul_self_pos.mpr (m.left.deriv_amplitude_ne h))) n⟩

/-- Positive-center seed: negative factor but positive incoming amplitude. -/
theorem Setup.base_neg :
    ∃ C : Joint, Crossing A C ∧ C.f = C.g ∧ C.factor A < 0 ∧ 0 < C.u A := by
  obtain ⟨q,l,u,z⟩ := h.toBand.darkMeet
  obtain ⟨m, mt⟩ := dark_meeting h u z
  have p : 0 < (darkJoint A q).tilt := by linarith only [(abs_le.mp mt).1, l]
  exact ⟨_, ⟨m,p.ne'⟩, rfl, div_neg_of_neg_of_pos
    (neg_neg_of_pos (mul_self_pos.mpr (m.left.deriv_amplitude_ne h))) p,
    (h.toBand.darkSeed u).amplitude_pos h (by linarith only [l, h.toBand.fixedQ_le])⟩

end OAI.MathematicalPhysics.NewtonianGravity.Two.U.Drive.Scalar

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.U.Drive.Sample

open Filter Scalar
open scoped Topology

def graph (X : Sample) (b : Bool) : ℝ → ℝ := plus X.A (grow X b)

/-- The direct (false) and mirror (true) contact. -/
def contact (X : Sample) (b : Bool) : Joint := ⟨X.graph b, X.graph (!b), X.q⟩

theorem contact_gap (X : Sample) (b) :
    (X.contact b).gap = (X.contact false).gap := by
  cases b
  · rfl
  · exact funext fun _ => add_comm ..

namespace Certified

variable {X T : Sample} {asym : Bool} (h : X.Certified asym T)

include h

theorem graph_center (b) : X.graph b X.q = half X.A X.q + X.x b 1 :=
  congrArg (fun f : ℕ → ℝ => half X.A X.q + f 1) (h.grow_center b)

private theorem dtail (b k) :
    HasDerivAt (fun q => grow X b q k) (X.v b k) X.q := by
  rw [hasDerivAt_iff_isLittleO, h.grow_center]
  apply Asymptotics.isLittleO_iff.mpr
  intro ε hε
  filter_upwards [h.tangent b, Metric.ball_mem_nhds X.q hε] with q hq d
  rw [Metric.mem_ball, Real.dist_eq] at d
  apply le_trans (hq k)
  rw [Real.norm_eq_abs, ← sq_abs, sq, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith only [d, hε]) (abs_nonneg _)

theorem position_center (b k) :
    position X.A (X.graph b) k X.q = X.x b k :=
  ((h.seed b).position_eq.self_of_nhds k).trans (congrFun (h.grow_center b) k)

theorem position_deriv (b k) :
    HasDerivAt (position X.A (X.graph b) k) (X.v b k) X.q :=
  (h.dtail b k).congr_of_eventuallyEq ((h.seed b).position_eq.mono fun _ w => w k)

private theorem gap_zero : (X.contact false).gap X.q = 0 := by
  change X.graph false X.q + X.graph true X.q = 0
  rw [h.graph_center, h.graph_center]
  unfold half A
  ring

omit h in
private theorem cancel (X : Sample) : (X.q + X.v false 1) + (X.q + X.v true 1) = 0 := by
  unfold q
  rw [v, v]
  ring

private theorem flat : (X.contact false).tilt = 0 := by
  have d (b) : HasDerivAt (X.graph b) (X.q + X.v b 1) X.q :=
    (half_deriv ..).add (h.dtail b 1)
  exact ((d false).add (d true)).deriv.trans (cancel X)

private theorem grows :
    ∀ᶠ q in 𝓝 X.q, 0.5*(q-X.q)^2 ≤ (X.contact false).gap q := by
  filter_upwards [h.tangent false, h.tangent true] with q f g
  change _ ≤ (half X.A q + grow X false q 1) + (half X.A q + grow X true q 1)
  have m := cancel X
  have ha : X.A = X.q ^ 2 + X.x false 1 + X.x true 1 := rfl
  unfold half
  linear_combination (abs_le.mp (f 1)).1 + (abs_le.mp (g 1)).1 + ha +
    (X.q - q)*m + 0.3*(sq_nonneg (q-X.q))

private theorem positive (H : Setup X.A) (b) : 0 < amplitude X.A (X.graph b) X.q :=
  (h.seed b).amplitude_pos H
    (h.band.fixedQ_le.trans_lt (lt_of_lt_of_le (by norm_num) (abs_le.mp h.q_hi).1))

private theorem negative (H : Setup X.A) (b) :
    deriv (amplitude X.A (X.graph b)) X.q < 0 := by
  apply ((h.seed b).stable H).amplitude_negative_slope H (h.position_deriv b)
  filter_upwards [eventually_ge_atTop 5] with k hk
  exact Nat.add_sub_of_le hk ▸ h.nonpos b (k-5)

theorem touch (H : Setup X.A) (b) : Touch X.A (X.contact b) where
  left := (h.seed b).stable H
  right := (h.seed (!b)).stable H
  zero := by rw [contact_gap]; exact h.gap_zero
  slope := by rw [Joint.tilt, contact_gap]; exact h.flat
  quadratic := by rw [contact_gap]; exact h.grows
  s_pos := h.positive H b
  u_pos := h.positive H (!b)
  ds_neg := h.negative H b
  du_neg := h.negative H (!b)

end Certified
end OAI.MathematicalPhysics.NewtonianGravity.Two.U.Drive.Sample
