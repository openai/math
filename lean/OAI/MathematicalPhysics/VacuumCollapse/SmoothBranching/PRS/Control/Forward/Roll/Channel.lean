module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Focus.Solver

/-!
# Payment criterion for the rough interaction estimate

PRS III.G2–3. To solve modulo tiny errors and slow forces on the twisted cylinder,
we work with real compactly supported packets on the cover. "Payment" indicates
that a residual is inexpensive back on the cylinder. This file specifies the
setting and the rules we can use to show payment. In particular:

* `Pay.test`: to pay a packet, sufficient to pay the **contrast** operator applied
  to a suitable comparison solution. We know estimates on this solution
  (`Returns`), and can compare it to a second one on the slowly varying medium
  (`Replay`).
* Two uses of inward mollification respecting the weighted norms: a shortcut
  test for the negative norm (`Pay.short`), and smoothing a solution itself
  (`Pay.melt`).
* `Criterion` will imply the desired rough solution theorem (see `Roll.API`).
  It asks to pay packets with small negative norm, using only the rules.
  This keeps all diffraction and frequency separation in real variables
  on the cover.

The fields in this file are on the Euclidean cover, not periodized.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Forward.Roll

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open scoped Extensions.Matrix

open Filter MeasureTheory
open WJ Stab.Laser Ultra Stab.Laser.Focus
open scoped Topology ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

/-- Frequency scale, period, rim, weight, operators.
`P` is the operator of interest, `Q` and `Q₀` the two comparison operators.
We always use the `wc` residual convention. -/
structure Channel (I : Type) where
  W : Scale
  T : Hy ℝ
  r : Hy ℝ
  R : Hy (X → ℝ)
  P : Hy (X → LC I ℝ)
  Q : Hy (X → LC I ℝ)
  Q₀ : Hy (X → LC I ℝ)

namespace Channel

variable {I : Type} (c : Channel I)

structure Rates : Prop where
  time : Ev (1 ≤ c.T)
  size : c.T ≲[c.W.sub] 1
  rim : Ev (0.12 ≤ c.r ∧ c.r ≤ 0.13)
  range : Ev (∀ x : X, c.W.K⁻¹ ≤ c.R x ∧ c.R x ≤ 2)
  lip : Ev (LipschitzWith 1 c.R)

/-- Local assumptions on the operators; coefficient bounds on `Q` in the
units at the weight scale, and the gain of `a/K` in the weighted contrast
(PRS III.G1). No derivative bounds on `P` needed for this step. -/
structure Mild [Fintype I] : Prop where
  continuousP : Ev (Continuous c.P)
  regularQ : Ev (ContDiff ℝ 1 c.Q)
  smoothQ₀ : Ev (ContDiff ℝ ∞ c.Q₀)
  a (x : Hy X) : Ev (radius x ≤ c.r) → ‖(c.Q x).a‖ ≲[c.W.sub] 1
  grad (x : Hy X) : Ev (radius x ≤ c.r) →
    c.R x * ‖grad (fun y => (c.Q y).a) x‖ ≲[c.W.sub] 1
  lower (x : Hy X) : Ev (radius x ≤ c.r) →
    (c.R x * ‖(c.Q x).b‖ ≲[c.W.sub] 1) ∧
      c.R x ^ 2 * ‖(c.Q x).c‖ ≲[c.W.sub] 1
  contrast (x : Hy X) : Ev (radius x ≤ c.r) →
    c.R x * ‖(c.Q x).a - (c.Q₀ x).a‖ ≲[c.W.sub] c.W.a^5

/-- The rate choice leaves a power saving after absorbing all subpower losses. -/
structure Saving (s : Hy ℝ) : Prop where
  pos : Ev (0 < s)
  small : s ≺[c.W.sub] 1
  large : c.W.a ≺[c.W.sub] s^100

/-- Times in a not-too-large range, boundedly many periods to the past. -/
def Ahead (t : Hy ℝ) : Prop :=
  t ≲[c.W.sub] 1 ∧ max (-t) 0 ≲ c.T

/-- Pointwise interpretation of estimates with the L² measure `R⁻³ dt dx`. -/
abbrev Rings (p : Hy X → Hy ℝ → Prop) : Prop :=
  Major volume fun x M => p x (M * c.R x * √(c.R x))

def dWeight : Hy (X → ℝ) := fun x => √(c.R x)

def xWeight : Hy (X → ℝ) := fun x => (√(c.R x))⁻¹

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Working class on the cover (`Comp ∞` uses internal smoothness). -/
abbrev Comp (n : ℕ∞ω) : Hy (X → E) → Prop :=
  Loc (fun x => Ev (radius x ≤ c.r) ∧ c.Ahead (x 0)) n

abbrev Wide (n : ℕ∞ω) : Hy (X → E) → Prop :=
  Loc (fun x => Ev (radius x ≤ 0.3) ∧ c.Ahead (x 0)) n

/-- D, X norms. -/
def D : Hy ((X → E) → ℝ) := wn c.dWeight
def Xn : Hy ((X → E) → ℝ) := wn c.xWeight

/-- Bound on Z. -/
abbrev Energy (f : Hy (X → E)) (B : Hy ℝ) : Prop :=
  c.Rings fun x M =>
    ‖f x‖ ≲[c.W.sub] M * B ∧ c.R x * ‖grad f x‖ ≲[c.W.sub] M * B

/-- Negative norm with strict saving. -/
def Short (f : Hy (X → E)) (A : Hy ℝ) : Prop :=
  ∃ J : Hy (X → Current E), c.Wide 1 J ∧
    c.Rings fun x M =>
      (c.R x ^ 2 * ‖J x‖ ≺₀[c.W.sub] M * A) ∧
      c.R x ^ 3 * ‖f x - flux J x‖ ≺₀[c.W.sub] M * A

/-- Test smallness against local low-frequency packets at every intermediate scale. -/
def Misses (f : Hy (X → E)) : Prop :=
  ∀ (d : Hy ℝ), Ev (0 < d) → c.W.K⁻¹ ≺[c.W.sub] d → d ≺[c.W.sub] 1 →
  ∀ (x : Hy X) (b : Hy (X → ℝ)), Ev (ContDiff ℝ ∞ b) →
    Ev (∀ y ∈ tsupport b, ‖y - x‖ ≤ d) →
    (∀ y : Hy X, Magnify c.W.sub d d y 1 b) →
    ‖∫ y, b y • f y‖ ≺[c.W.poly] 1

/-- Support in a time window. -/
abbrev Window (f : Hy (X → E)) (d : Hy ℝ) : Prop :=
  Ev (∀ x ∈ tsupport f, |x 0| ≤ d * c.T)

variable [Fintype I]

local notation "Field" => Hy (X → I → ℝ)

/-- Compare to a response `v` on the slow medium (`Q₀`).
With `φ` a cutoff, `g` a slowly-varying residual, `b` echo coefficients.
We will not need bounds for `v` far into the future. -/
structure Replay (f u v : Field) (φ : Hy (X → ℝ)) (g : Field)
    (b : Hy (ℤ → ℝ)) : Prop where
  smooth : Ev (ContDiff ℝ ∞ v)
  rim : Ev (∀ x ∈ tsupport v, radius x ≤ c.r)
  cut : c.Window φ (3/2)
  window (x : Hy X) : SmoothJetAt c.W.sub 1 φ x
  gap : c.Xn (u - φ • v) ≲[c.W.sub] c.W.a^5 * c.D f
  poly (x : Hy X) : Ev (x 0 ≤ 3 * c.T) → ‖j1 v x‖ ≲[c.W.poly] 1
  slow (x : Hy X) : Ev (x 0 ≤ 3 * c.T) → SmoothJetAt c.W.sub 1 g x
  eqn : Ev (∀ x, wc c.Q₀ v x = g x + ∑' n : ℤ, b n • f (x + tx (n * c.T) 0))
  coeff (m : ℤ) (n : Hy ℤ) : Ev (m ≤ n) → b n ≲[c.W.sub] 1

/-- Candidate response (as a packet) to pass to the comparison rule. -/
structure Returns (f : Field) (A : Hy ℝ) (u : Field) : Prop where
  loc : c.Comp ∞ u
  window : c.Window u (3/2)
  energy : c.Energy u (c.D f)
  small : c.Xn u ≺₀[c.W.sub] A
  wave : c.D (wc c.Q u) ≲[c.W.sub] c.D f
  replay : (∀ x : Hy X, SmoothJetAt c.W.poly 1 f x) →
    ∃ (v : Field) (φ : Hy (X → ℝ)) (g : Field) (b : Hy (ℤ → ℝ)), c.Replay f u v φ g b

/-- Result of a finer smoothing (`w` to replace `u` in the interaction). -/
structure Liquid (s : Hy ℝ) (u w : Field) : Prop where
  loc : c.Comp ∞ w
  window : c.Window w 2
  away : Ev (∀ x ∈ tsupport w, h c.W ≤ c.R x)
  cost : c.Xn (w - u) ≲[c.W.sub] h c.W
  crude : ∃ A : Hy ℝ, A ≲[c.W.poly] 1 ∧ ∀ x : Hy X, Magnify c.W.sub (h c.W) (h c.W) x A w
  ring : c.Rings fun x M =>
    (‖w x‖ ≲[c.W.sub] M) ∧
    (c.R x * ‖grad w x‖ ≲[c.W.sub] M) ∧
    (h c.W * c.R x * ‖hess w x‖ ≲[c.W.sub] M) ∧
    (c.R x ^ 2 * ‖boxJet (c.Q₀ x).a (hess w x)‖ ≲[c.W.sub] M) ∧
    c.R x * ‖w x‖ ≲[c.W.sub] M * s^8

structure Pay (pay : Field → Prop) : Prop where
  rates : c.Rates
  loc {f : Field} : pay f → c.Comp 0 f
  add {f g : Field} : pay f → pay g → pay (f + g)
  sub {f g : Field} : pay f → pay g → pay (f - g)
  congr {f g : Field} : pay f → Ev (f = g) → pay g
  sum {ι : Type} (s : Hy (Finset ι)) (f : Hy (ι → X → I → ℝ)) :
    ↑s.card ≲[c.W.sub] 1 → (∀ i : Hy ι, Ev (i ∈ s) → pay (f i)) →
    pay (∑ i ∈ s, f i)
  tiny {f : Field} : c.Comp 0 f → c.D f ≺[c.W.sub] 1 → pay f
  wave {u : Field} : c.Comp ∞ u → c.Xn u ≺[c.W.sub] 1 →
    c.Energy u (c.W.K ^ 20) → pay (wc c.P u)
  test {f : Field} {A : Hy ℝ} :
    c.Comp ∞ f →
    c.D f ≺[c.W.sub] (c.W.a^2)⁻¹ →
    Ev (0 < A) → A ≲[c.W.sub] 1 → c.Short f A →
    (∀ u : Field, c.Returns f A u → pay (wc (c.P - c.Q) u)) → pay f
  short {f : Field} :
    c.Comp ∞ f → c.D f ≺[c.W.sub] c.W.a⁻¹ → c.Misses f → c.Short f (c.W.a^3)
  melt {s : Hy ℝ} {u : Field} :
    c.Saving s → c.Comp ∞ u → c.Window u (3/2) → c.Energy u 1 →
    c.Xn u ≲[c.W.sub] s^8 → c.D (wc c.Q u) ≲[c.W.sub] 1 →
    ∃ w : Field, c.Liquid s u w
  buffer (d : Hy ℝ) : Ev (0 < d) → ∃ b : Hy (X → ℝ), Ev (ContDiff ℝ ∞ b) ∧
    Ev (∀ x, (c.R x ≤ d → b x = 0) ∧ (2*d ≤ c.R x → b x = 1)) ∧
    ∀ x : Hy X, b x ≲ 1

/-- The criterion sufficing for rough inversion on the chamber. -/
def Criterion : Prop :=
  ∀ pay : Field → Prop, c.Pay pay → ∀ s : Hy ℝ, c.Saving s →
    ∀ f : Field, c.Comp ∞ f → c.D f ≲[c.W.sub] 1 → c.Short f (s^8) → pay f

end Channel

/-! ## Tools -/

variable {I : Type} {c : Channel I}

namespace Channel.Rings

variable {p q : Hy X → Hy ℝ → Prop}

lemma imp (h : c.Rings p) (k : c.Rings fun x M => p x M → q x M) :
    c.Rings q := Major.mp h k

lemma true_of_all (h : ∀ (x : Hy X) (M : Hy ℝ), p x M) :
    c.Rings p := Major.of_forall (fun x _ => h x _)

lemma forall_countable {ι : Sort*} [Countable ι] {j : ι → Hy X → Hy ℝ → Prop}
    (h : ∀ i, c.Rings (j i)) : c.Rings (fun x M => ∀ i, j i x M) :=
  Major.all h

end Channel.Rings

open Lean in
/-- Like `Focus`'s `ring_maj`, for the chamber weight. -/
scoped macro "roll_maj" "[" hs:term,* "]" " with" xs:(ppSpace colGt term:max)+ : tactic => do
  let mut proof ← `(Channel.Rings.true_of_all ?_)
  for h in hs.getElems do
    proof ← `(Channel.Rings.imp $h $proof)
  `(tactic| (refine $proof; intro $[$xs:term]*))

namespace Channel
open scoped FilterAll Ultra.Grow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {n : ℕ∞ω} {p : Hy X → Prop} {f g : Hy (X → E)}
variable {A B : Hy ℝ} {b : Budget}

lemma D_nonneg (c : Channel I) (f : Hy (X → E)) : Ev (0 ≤ c.D f) :=
  .of_forall (fun [_] => wn_nonneg ..)

lemma X_nonneg (c : Channel I) (f : Hy (X → E)) : Ev (0 ≤ c.Xn f) :=
  .of_forall (fun [_] => wn_nonneg ..)

namespace Rates

variable (r : c.Rates)
include r

lemma pos_all : Ev (∀ x, 0 < c.R x) :=
  filter_all _ => fun x => (inv_pos.mpr ¡c.W.K_pos).trans_le ((¡r.range) x).1

lemma pos (x : Hy X) : Ev (0 < c.R x) := r.pos_all.mono fun h => h _

lemma bound (x : Hy X) : c.R x ≲ 1 := by
  have t : Ev (c.R x ≤ 2) := r.range.mono fun h => (h x).2
  ugrow [t, r.pos x]

lemma floor (x : Hy X) : c.W.K⁻¹ ≲ c.R x := by
  have t : Ev (c.W.K⁻¹ ≤ c.R x) := r.range.mono fun h => (h x).1
  ugrow [t, c.W.K_pos]

lemma cont : Ev (Continuous c.R) :=
  r.lip.mono fun h => h.continuous

lemma d_cont : Ev (Continuous c.dWeight) :=
  r.cont.mono fun h => h.sqrt

lemma x_cont : Ev (Continuous c.xWeight) :=
  filter_all _ => (¡r.d_cont).inv₀ (fun x => (Real.sqrt_pos.mpr ((¡r.pos_all) x)).ne')

lemma d_major (hf : Loc p n f) :
    c.Rings fun x M => c.R x ^ 2 * ‖f x‖ ≲ M * c.D f := by
  majorize [hf.w_major r.d_cont] with x M g
  unfold D
  unfold dWeight at *
  ugrow [g, r.pos x]

lemma d_of (h : c.Rings fun x M => c.R x ^ 2 * ‖f x‖ ≲[b] M * A) :
    c.D f ≲[b] A := by
  apply wn_of
  majorize [h] with x M g
  unfold dWeight
  ugrow [g, r.pos x]

lemma d_little (h : c.Rings fun x M => c.R x ^ 2 * ‖f x‖ ≺₀[b] M * A) :
    c.D f ≺₀[b] A := by
  apply wn_little
  majorize [h] with x M g
  unfold dWeight
  ugrow [g, r.pos x]

lemma x_major (hf : Loc p n f) :
    c.Rings fun x M => c.R x * ‖f x‖ ≲ M * c.Xn f := by
  majorize [hf.w_major r.x_cont] with x M g
  unfold Xn
  unfold xWeight at *
  ugrow [g, r.pos x]

lemma x_of (h : c.Rings fun x M => c.R x * ‖f x‖ ≲[b] M * A) :
    c.Xn f ≲[b] A := by
  apply wn_of
  majorize [h] with x M g
  unfold xWeight
  ugrow [g, r.pos x]

lemma x_little (h : c.Rings fun x M => c.R x * ‖f x‖ ≺₀[b] M * A) :
    c.Xn f ≺₀[b] A := by
  apply wn_little
  majorize [h] with x M g
  unfold xWeight
  ugrow [g, r.pos x]

lemma wide (hf : c.Comp n f) : c.Wide n f :=
  hf.mono fun _ h =>
    ⟨filter_all _ => (¡h.1).trans ((¡r.rim).2.trans (by norm_num)), h.2⟩

lemma positive : c.Rings fun _ M => Ev (0 < M) := by
  majorize [Major.pos (.of_forall inferInstance)] with x M g
  ugrow [g, r.pos x]

lemma energy_X (hf : c.Energy f A) : c.Xn f ≲[c.W.sub] A := by
  apply r.x_of
  roll_maj [hf] with x M k
  ugrow [k, r.bound x]

lemma ahead {t : Hy ℝ} (h : t ≲ c.T) : c.Ahead t := by
  refine ⟨by ugrow [h, r.size], ?_⟩
  have a : Ev (max (-t) 0 ≤ |t|) := .of_forall (max_le (neg_le_abs _) (abs_nonneg _))
  have d : Ev (0 ≤ max (-t) 0) := .of_forall (le_max_right ..)
  ugrow [h, a, d]

end Rates

/-- A compact box containing a packet. -/
def yard (r T : ℝ) (N : ℕ) (U : ℝ) : Set X :=
  {x | radius x ≤ r ∧ -(x 0) ≤ N*T ∧ |x 0| ≤ U}

lemma compact_yard (r T : ℝ) (N : ℕ) (U : ℝ) : IsCompact (yard r T N U) := by
  have ct := continuous_apply (0 : Fin 4) (A := fun _ => ℝ)
  refine (isCompact_closedBall (0:X) (max U r)).of_isClosed_subset
    ((isClosed_le (continuous_rad.comp continuous_sp) continuous_const).inter
      ((isClosed_le ct.neg continuous_const).inter (isClosed_le ct.abs continuous_const))) ?_
  intro x h
  rw [Metric.mem_closedBall, dist_zero_right]
  refine (congrArg norm (tx_sp x).symm).le.trans ?_
  rw [norm_tx, Real.norm_eq_abs]
  exact max_le_max h.2.2 ((norm_le_rad _).trans h.1)

abbrev Local (c : Channel I) (a : Hy ℝ) (x : Hy X) :=
  Ev (radius x ≤ a) ∧ c.Ahead (x 0)

variable {a : Hy ℝ}

omit [NormedSpace ℝ E] in
lemma Rates.yard_of (r : c.Rates)
    (h : ∀ x : Hy X, Ev (f x ≠ 0) → c.Local a x) :
    ∃ (N : ℕ) (U : Hy ℝ), U ≲[c.W.sub] 1 ∧ Ev (0 < U) ∧
      Ev (tsupport f ⊆ yard a c.T N U) := by
  obtain ⟨U, u, p, it⟩ := GRel.uniform (R := c.W.sub.Bound)
    (fun x => f x ≠ 0) (fun x => x 0) (fun _ => 1) (fun x hx => (h x hx).2.1)
  obtain ⟨D, d, _, ip⟩ := GRel.uniform (R := Budget.base.Bound)
    (fun x => f x ≠ 0) (fun x => max (-x 0) 0) (fun _ => c.T)
    (fun x hx => Budget.bound_base.mpr (h x hx).2.2)
  obtain ⟨C, _, d⟩ := Budget.bound_base.mp d
  obtain ⟨N, n⟩ := exists_nat_gt C
  have rim : Ev (∀ x, f x ≠ 0 → radius x ≤ a) :=
    ev_forall.mpr fun x => ev_imp.mpr fun hx => (h x hx).1
  refine ⟨N, U, u, p, ?_⟩
  filter_upwards [it, ip, rim, d, r.time] with i t v rim d time
  refine closure_minimal (fun x hx => ⟨rim x hx, ?_, by simpa using t x hx⟩)
    (compact_yard ..).isClosed
  have hT : 0 ≤ c.T := zero_le_one.trans time
  rw [abs_one, mul_one] at d
  specialize v x hx
  rw [abs_of_nonneg hT] at v
  exact (le_max_left _ 0).trans <| (le_abs_self _).trans <| v.trans <|
    mul_le_mul_of_nonneg_right ((le_abs_self _).trans (d.trans n.le)) hT

lemma Rates.of_yard (r : c.Rates) {N : ℕ} {U : Hy ℝ} {x : Hy X}
    (u : U ≲[c.W.sub] 1) (h : Ev (x ∈ yard a c.T N U)) : c.Local a x := by
  have k : Ev (max (-x 0) 0 ≤ N * c.T) :=
    filter_all _ => max_le (¡h).2.1 (mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans ¡r.time))
  have p : Ev (0 ≤ max (-x 0) 0) := .of_forall (le_max_right ..)
  have t : Ev (|x 0| ≤ U) := h.mono fun hx => hx.2.2
  exact ⟨h.mono fun hx => hx.1, by ugrow [t, u], by ugrow [k, p]⟩

lemma Rates.make (r : c.Rates) (sm : Ev (ContDiff ℝ n f))
    (h : ∀ x : Hy X, Ev (f x ≠ 0) → c.Local a x) : Loc (c.Local a) n f := by
  obtain ⟨N, U, u, -, i⟩ := r.yard_of h
  exact ⟨sm, filter_all _ => (compact_yard ..).of_isClosed_subset (isClosed_tsupport _) ¡i,
    fun hx => r.of_yard (N := N) u (filter_all _ => (¡i) ¡hx)⟩

lemma Rates.make_comp (r : c.Rates) (sm : Ev (ContDiff ℝ n f))
    (h : ∀ x : Hy X, Ev (f x ≠ 0) → Ev (radius x ≤ c.r) ∧ c.Ahead (x 0)) : c.Comp n f :=
  r.make sm h

lemma Energy.mono (h : c.Energy f A) (le : A ≲[c.W.sub] B) : c.Energy f B := by
  roll_maj [h] with x M k
  ugrow [k, le]

lemma Energy.add (h : c.Energy f A) (k : c.Energy g A)
    (df : Ev (Differentiable ℝ f)) (dg : Ev (Differentiable ℝ g)) :
    c.Energy (fun x => f x + g x) A := by
  roll_maj [h, k] with x M h k
  have p : Ev (grad (fun y => f y + g y) x = grad f x + grad g x) :=
    filter_all _ => grad_add ((¡df) x) ((¡dg) x)
  vgrow [h, k, p]

lemma Short.mono (h : c.Short f A) (le : A ≲[c.W.sub] B) : c.Short f B := by
  obtain ⟨J, u, k⟩ := h
  refine ⟨J, u, ?_⟩
  roll_maj [k] with x M k
  ugrow [k, le]

lemma Short.direct
    (h : c.Rings fun x M => c.R x ^ 3 * ‖f x‖ ≺₀[c.W.sub] M * A) :
    c.Short f A := by
  refine ⟨fun _ => 0, Loc.zero, ?_⟩
  roll_maj [h] with x M h
  simp only [flux_zero, sub_zero]
  vgrow [h]

lemma Short.of_flux {J : Hy (X → Current E)} (u : c.Wide 1 J)
    (h : c.Rings fun x M => c.R x ^ 2 * ‖J x‖ ≺₀[c.W.sub] M * A) :
    c.Short (flux J) A := by
  refine ⟨J, u, ?_⟩
  roll_maj [h] with x M h
  simp only [sub_self]
  vgrow [h]

lemma Short.add (hf : c.Short f A) (hg : c.Short g A) :
    c.Short (fun x => f x + g x) A := by
  obtain ⟨J, u, p⟩ := hf
  obtain ⟨K, v, q⟩ := hg
  refine ⟨_, u.add v, ?_⟩
  roll_maj [p, q] with x M h k
  have e : Ev (f x + g x - flux (fun y => J y + K y) x =
      f x - flux J x + (g x - flux K x)) := by
    filter_upwards [u.diff x, v.diff x] with _ a b
    rw [flux_add a b]
    abel
  vgrow [h, k, e]

lemma Short.congr (hf : c.Short f A) (he : Ev (f = g)) : c.Short g A := by
  obtain ⟨J, u, p⟩ := hf
  refine ⟨J, u, ?_⟩
  roll_maj [p] with x M h
  have e : Ev (g x - flux J x = f x - flux J x) := he.mono fun h => by rw [h]
  vgrow [e, h]

section
variable [Fintype I] {v u f g : Hy (X → I → ℝ)}
  {φ : Hy (X → ℝ)} {b : Hy (ℤ → ℝ)}

lemma Replay.loc (h : c.Replay f u v φ g b) (r : c.Rates) : c.Comp ∞ (φ • v) := by
  have cd : Ev (∀ x, ContDiffAt ℝ ∞ φ x) := ev_forall.mpr fun x => (h.window x).sm_if trivial
  refine r.make_comp (filter_all _ => (contDiff_iff_contDiffAt.mpr ¡cd).smul ¡h.smooth) ?_
  intro x hx
  have a : Active (φ • v) x := active hx
  have s : Active φ x := a.mono fun p => tsupport_smul_subset_left φ v p
  have t : Active v x := a.mono fun p => tsupport_smul_subset_right φ v p
  have w : Ev (|x 0| ≤ 3/2 * c.T) := filter_all _ => (¡h.cut) _ ¡s
  exact ⟨filter_all _ => (¡h.rim) _ ¡t, r.ahead (by ugrow [w])⟩

lemma wave0 {L : Hy (X → LC I ℝ)} (hL : Ev (Continuous L))
    (hu : c.Comp ∞ u) : c.Comp 0 (wc L u) :=
  hu.over
    (fun x _ => filter_all _ => wc_cd (contDiff_zero.mpr ¡hL).contDiffAt ¡(hu.cd x) (by decide))
    (fun _ hx => (quiet hx).mono fun k => (wc_congr rfl k).trans (wc_zero _))

variable {pay : Hy (X → I → ℝ) → Prop}

lemma Pay.tiny_of (q : c.Pay pay) (hf : c.Comp 0 f)
    (h : c.Rings fun x M => c.R x ^ 2 * ‖f x‖ ≺₀[c.W.sub] M) : pay f := by
  have k : c.D f ≺₀[c.W.sub] 1 := q.rates.d_little (by simpa only [mul_one])
  exact q.tiny hf (by ugrow [k])

lemma Pay.zero (q : c.Pay pay) : pay 0 := by
  apply q.tiny_of Loc.zero
  roll_maj [] with x M
  simp only [Pi.zero_apply, norm_zero, mul_zero]
  ugrow []

lemma Pay.neg (q : c.Pay pay) (h : pay f) : pay (-f) :=
  q.congr (q.sub q.zero h) (.of_forall (zero_sub _))

end

end Channel

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Forward.Roll
