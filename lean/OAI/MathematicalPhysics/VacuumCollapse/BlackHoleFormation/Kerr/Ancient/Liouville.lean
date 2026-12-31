module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Ancient.Base
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.AnalysisCompactIntegral
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.LinearCombination

/-!
# Ancient scalar rigidity

We study a real scalar on the Schwarzschild strip. With `r=1/x` and advanced time
`v=t+H(r)`, write `n = ∂r|v = x N` and `d = ∂v + F n = x D`, where
`F = 1/2 - x`. The equation is

`n(d ψ) = x² V(x) ψ`.

For instance the Regge-Wheeler potential in this normalization at angular number
`ℓ ≥ 2` is `V = ℓ(ℓ+1)/2 - 3x`. We require just a C¹ potential up to `x=0`,
positive on the physical exterior `0 < x ≤ 1/2`. Assume the wave is uniformly
locally bounded towards the ancient end, including first derivatives. The only
condition near infinity is a mild 'no incoming radiation' bound:

`Hess((a r + c) ψ)(d,d) = O(x^δ)`

for some `a > 0` and small `δ > 0`. (Hessian taken for the 1+1 Schwarzschild base.)
This form makes the hypothesis accessible via control of one curvature component.

We prove the wave vanishes identically. Briefly: outgoing transport gives far control.
Energy gives zero mean-square horizon flux over the ancient past. On any compact
radial shell a separate sideways multiplier propagates mean-square smallness from
horizon data. Applying this to the difference with any past translate, and using
tightness of its energy at infinity, gives stationarity. The final static ODE uses
positivity. In particular no detailed potential shape or uniform-in-ℓ estimates
for this low-mode argument are needed.

Main result: `Liouville.vanish`.

Here are the steps of the proof. Write `u` for the wave and `p,q` for its
derivatives in the null directions `d=xD,n=xN`. Write `H=1/2` in this file.

* `prepare`: translate the far curvature bound into estimates on `u`.
  By outgoing transport `D u` and `u` are both `O(x^(δ-1))`; in particular
  `p` tends to zero (no incoming flux). The wave and Hessian equations
  now imply `T (D u) = O(x^δ)`. Thus for the difference wave
  `y(t) = u(t) - u(t-s)` (`s > 0`) one has `D y = O(x^δ)` and, again
  by outgoing transport, `y` and `n y` are bounded at infinity.
* `conservation` is the stationary current identity. No incoming flux
  implies zero asymptotic mean of `p²` on the horizon (`null_horizon_p`).
  Here we truncate the energy to a shell, keeping track of its small incoming
  boundary error; `Null` is designed to admit such errors. As `T u=p` on
  the horizon, we have asymptotic mean zero there also for `y²`. Similarly
  for `(d y)²` since `y` itself has no incoming flux.
* `radial` is a sideways estimate controlling the full first-order norm
  from horizon data and time boundaries. We use it on compact exterior shells
  to propagate vanishing of the asymptotic mean: in particular that of
  the energy of `y` on such a shell is zero (`exterior_null`).
* `tight_vanish`: the exterior energy density of `y` is uniformly bounded by
  the far estimates, so the energy at some early time is as small as we want.
  But the energy is nonnegative and non-increasing. Hence `y` vanishes on the
  exterior: this gives `stationary`.
* ODE positivity now forces `u` to vanish in the exterior. Finally, `radial`
  doubles as a positive dissipative energy on interior shells, giving vanishing
  behind the horizon as well (`inside`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Ancient.Liouville

set_option autoImplicit false
open Set Filter
open scoped Topology
noncomputable section

/-!
## Wave equation and basic identities on the strip
-/

section
variable [Strip]

def H : ℝ := 1 / 2

omit [Strip] in
lemma H_pos : 0 < H := by unfold H; norm_num
lemma H_mem : H ∈ Ioo (0 : ℝ) Strip.edge := ⟨H_pos, Strip.horizon⟩
lemma F_nonneg {y : Base} (hy : x y ≤ H) : 0 ≤ F y := sub_nonneg.mpr hy
lemma F_horizon {y : Base} (hy : x y = H) : F y = 0 :=
  sub_eq_zero.mpr hy.symm

def k : Scalar := 1 - F * b
lemma k_pos (y : Base) : 0 < k y := space_pos y

lemma T_k : T k = 0 := by
  rw [k, map_sub, T_one, T_mul F_regular b_regular, T_F, T_b]; simp

/-- Suitable for a current: regular enough to differentiate and locally bounded. -/
structure Nice (f : Scalar) : Prop where
  reg : Regular 1 f
  bd : Bdd f

namespace Nice

variable {f g : Scalar}

lemma const (c : ℝ) : Nice (fun _ => c) := ⟨.const c, .const c⟩
lemma add (hf : Nice f) (hg : Nice g) : Nice (f + g) := ⟨hf.reg.add hg.reg, hf.bd.add hg.bd⟩
lemma neg (hf : Nice f) : Nice (-f) := ⟨hf.reg.neg, hf.bd.neg⟩
lemma sub (hf : Nice f) (hg : Nice g) : Nice (f - g) := ⟨hf.reg.sub hg.reg, hf.bd.sub hg.bd⟩
lemma mul (hf : Nice f) (hg : Nice g) : Nice (f * g) := ⟨hf.reg.mul hg.reg, hf.bd.mul hg.bd⟩
lemma sq (hf : Nice f) : Nice (f ^ 2) := by rw [pow_two]; exact hf.mul hf

lemma comp_x {g : ℝ → ℝ} (hg : ContDiffOn ℝ 1 g (Ioo 0 Strip.edge)) :
    Nice (g ∘ x) :=
  ⟨regular_of_contDiffOn (hg.comp contDiffOn_snd fun _ h => h.2),
   Bdd.comp_x hg.continuousOn⟩

end Nice

lemma nice_x : Nice x := ⟨x_regular, bdd_x⟩
lemma nice_F : Nice F := ⟨F_regular, bdd_F⟩
lemma nice_r : Nice r := ⟨r_regular, bdd_r⟩
lemma nice_b : Nice b := ⟨b_regular, bdd_b⟩
lemma nice_k : Nice k := (Nice.const 1).sub (nice_F.mul nice_b)

/-- An admissible potential and a locally bounded solution. -/
structure Wave where
  V : ℝ → ℝ
  smooth : ContDiffOn ℝ 1 V (Ico 0 Strip.edge)
  pos : ∀ z ∈ Ioc (0 : ℝ) H, 0 < V z
  u : Scalar
  reg : Regular 2 u
  bd : Bdd u
  bdD : Bdd (D u)
  bdN : Bdd (N u)
  wave : N (D u) - D u = (V ∘ x) * u

namespace Wave

variable (w : Wave)

def v : Scalar := w.V ∘ x

lemma v_pos {y : Base} (hy : x y ≤ H) : 0 < w.v y := w.pos _ ⟨x_pos y, hy⟩

lemma v_reg : ContDiffOn ℝ 1 w.V (Ioo 0 Strip.edge) :=
  w.smooth.mono Ioo_subset_Ico_self

lemma T_v : T w.v = 0 :=
  T_radial fun _ h =>
    (w.v_reg.contDiffAt (isOpen_Ioo.mem_nhds h)).differentiableAt one_ne_zero

lemma far_v : Far 0 w.v := by
  have h := w.smooth.continuousOn 0 ⟨le_rfl, H_pos.trans Strip.horizon⟩
  exact Far.of_tendsto (h.tendsto.comp (tendsto_nhdsWithin_iff.mpr
    ⟨tendsto_x_atFar_zero, Eventually.of_forall fun y => Ioo_subset_Ico_self (x_mem y)⟩))

def p : Scalar := x * D w.u
def q : Scalar := x * N w.u

lemma nice_v : Nice w.v := .comp_x w.v_reg
lemma nice_u : Nice w.u := ⟨w.reg.of_le (by decide), w.bd⟩
lemma nice_D : Nice (D w.u) := ⟨w.reg.D, w.bdD⟩
lemma nice_N : Nice (N w.u) := ⟨w.reg.N, w.bdN⟩
lemma nice_p : Nice w.p := nice_x.mul w.nice_D
lemma nice_q : Nice w.q := nice_x.mul w.nice_N

lemma T_u : T w.u = w.p - F * w.q := by
  rw [T_eq, p, q, smul_eq_mul, smul_eq_mul]; ring

lemma N_u : N w.u = r * w.q := by rw [q, ← mul_assoc, r_mul_x, one_mul]

lemma ND_u : N (D w.u) = w.v * w.u + D w.u :=
  sub_eq_iff_eq_add.mp w.wave

lemma N_p : N w.p = x * (w.v * w.u) := by
  rw [p, N_mul nice_x.reg w.nice_D.reg, N_x, w.ND_u]; ring

lemma D_q : D w.q = x * (w.v * w.u - w.q) := by
  rw [q, D_mul nice_x.reg w.nice_N.reg, D_x]
  have h := N_D w.reg
  rw [w.ND_u, smul_eq_mul] at h
  linear_combination -x * h

end Wave

/-! ### Time translations -/

lemma along {f : Scalar} (hf : Regular 1 f) {c : ℝ → ℝ × ℝ}
    {s : ℝ} {v : ℝ × ℝ} (hc : HasDerivAt c v s) (hs : c s ∈ strip) :
    HasDerivAt (out f ∘ c) (baseDir v f ⟨_, hs⟩) s := by
  rw [baseDir_apply _ hf]
  exact (hf.hasFDerivAt_out ⟨_, hs⟩).comp_hasDerivAt s hc

lemma along_t {f : Scalar} (hf : Regular 1 f) {a z : ℝ} (ha : a < Strip.top)
    (hz : z ∈ Ioo 0 Strip.edge) :
    HasDerivAt (fun c => out f (c, z)) (out (T f) (a, z)) a := by
  have h : (a, z) ∈ strip := ⟨ha, hz⟩
  rw [out_mem _ h]
  exact along hf ((hasDerivAt_id' a).prodMk (hasDerivAt_const a z)) h

lemma along_x {f : Scalar} (hf : Regular 1 f) {a z : ℝ} (ha : a < Strip.top)
    (hz : z ∈ Ioo 0 Strip.edge) :
    HasDerivAt (fun c => out f (a, c)) (out (X f) (a, z)) z := by
  have h : (a, z) ∈ strip := ⟨ha, hz⟩
  rw [out_mem _ h]
  exact along hf ((hasDerivAt_const z a).prodMk (hasDerivAt_id' z)) h

section
variable {s : ℝ} (hs : 0 < s)

def past (hs : 0 < s) (y : Base) : Base :=
  ⟨(t y - s, x y), (sub_lt_self _ hs).trans (t_lt y), x_mem y⟩

variable {f : Scalar}

lemma past_bd (hf : Bdd f) : Bdd (f ∘ past hs) := by
  intro l u hl hu
  obtain ⟨C, h⟩ := hf l u hl hu
  exact ⟨C, fun y hy => h (past hs y) hy⟩

lemma past_reg (hf : Regular 2 f) : Regular 2 (f ∘ past hs) := by
  refine regular_iff.mpr ((hf.contDiffOn_out.comp
    ((contDiffOn_fst.sub contDiffOn_const).prodMk contDiffOn_snd)
    (fun y hy => (past hs ⟨y, hy⟩).prop)).congr (out_eqOn ?_))
  exact fun y => (out_coe f (past hs y)).symm

lemma dir_past (hf : Regular 1 f) (v : ℝ × ℝ) :
    baseDir v (f ∘ past hs) = baseDir v f ∘ past hs := by
  let g (z : ℝ × ℝ) := (z.1 - s, z.2)
  funext y
  have hg : HasFDerivAt g (ContinuousLinearMap.id ℝ _) y.val := by
    have he : g = fun z => id z - (s, 0) := funext fun _ => Prod.ext rfl (sub_zero _).symm
    rw [he]
    exact (hasFDerivAt_id _).sub_const _
  have he : out (f ∘ past hs) =ᶠ[𝓝 y.val] out f ∘ g :=
    out_eventuallyEq (fun z => (out_coe f (past hs z)).symm) y
  rw [Function.comp_apply, baseDir_apply _ hf]
  exact baseDir_of_hasFDerivAt v
    (((hf.hasFDerivAt_out (past hs y)).comp y.val hg).congr_of_eventuallyEq he)

lemma D_past (hf : Regular 1 f) : D (f ∘ past hs) = D f ∘ past hs := by
  rw [D_eq, T, X, dir_past hs hf, dir_past hs hf]; rfl

lemma N_past (hf : Regular 1 f) : N (f ∘ past hs) = N f ∘ past hs := by
  rw [N_eq, T, X, dir_past hs hf, dir_past hs hf]; rfl

end

namespace Wave

/-- Difference with a past translate. -/
def diff (w : Wave) {s : ℝ} (hs : 0 < s) : Wave where
  V := w.V
  smooth := w.smooth
  pos := w.pos
  u := w.u - w.u ∘ past hs
  reg := w.reg.sub (past_reg hs w.reg)
  bd := w.bd.sub (past_bd hs w.bd)
  bdD := by rw [map_sub, D_past hs w.nice_u.reg]; exact w.bdD.sub (past_bd hs w.bdD)
  bdN := by rw [map_sub, N_past hs w.nice_u.reg]; exact w.bdN.sub (past_bd hs w.bdN)
  wave := by
    rw [map_sub, D_past hs w.nice_u.reg, map_sub, N_past hs w.nice_D.reg,
      sub_sub_sub_comm, w.wave, mul_sub]
    have h := congrArg (· ∘ past hs) w.wave
    exact congrArg (_ - ·) h

variable (w : Wave) {s : ℝ} (hs : 0 < s)

lemma diff_D : D (w.diff hs).u = D w.u - D w.u ∘ past hs := by
  change D (_ - _) = _
  rw [map_sub, D_past hs w.nice_u.reg]

lemma diff_p : (w.diff hs).p = w.p - w.p ∘ past hs := by
  rw [p, diff_D, mul_sub]; rfl

end Wave

end

/-!
## Zero mean cost on an ancient interval

For convenience we encode average bounds by pointwise differential inequalities.
If a cost `f` admits, for each `ε > 0`, a bounded budget `U` with `U' + f ≤ ε`,
we call it `Null`. This is a convex cone, and a null cost must be arbitrarily small
(or negative) arbitrarily far in the past.
-/

section

/-- A pointwise expression of nonpositive asymptotic cost. -/
def Null (τ : ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ ε > (0 : ℝ), ∃ (U U' : ℝ → ℝ) (C : ℝ), ∀ t < τ,
    |U t| ≤ C ∧ HasDerivAt U (U' t) t ∧ U' t + f t ≤ ε

variable {τ : ℝ} {f g : ℝ → ℝ}

lemma Null.mono (hf : Null τ f) (hg : ∀ t < τ, g t ≤ f t) : Null τ g := by
  intro ε hε
  obtain ⟨U, U', C, h⟩ := hf ε hε
  exact ⟨U, U', C, fun t ht =>
    ⟨(h t ht).1, (h t ht).2.1, (add_le_add le_rfl (hg t ht)).trans (h t ht).2.2⟩⟩

lemma Null.add (hf : Null τ f) (hg : Null τ g) : Null τ (fun t => f t + g t) := by
  intro ε hε
  obtain ⟨U, U', C, h⟩ := hf (ε / 2) (half_pos hε)
  obtain ⟨V, V', D, k⟩ := hg (ε / 2) (half_pos hε)
  refine ⟨U + V, U' + V', C + D, fun t ht => ?_⟩
  refine ⟨(abs_add_le _ _).trans (add_le_add (h t ht).1 (k t ht).1),
    (h t ht).2.1.add (k t ht).2.1, ?_⟩
  rw [Pi.add_apply, add_add_add_comm]
  exact (add_le_add (h t ht).2.2 (k t ht).2.2).trans (add_halves _).le

lemma Null.const_mul (hf : Null τ f) {a : ℝ} (ha : 0 < a) :
    Null τ (fun t => a * f t) := by
  intro ε hε
  obtain ⟨U, U', C, h⟩ := hf (ε / a) (div_pos hε ha)
  refine ⟨fun t => a * U t, fun t => a * U' t, a * C, fun t ht => ?_⟩
  refine ⟨?_, (h t ht).2.1.const_mul a, ?_⟩
  · rw [abs_mul, abs_of_pos ha]
    exact mul_le_mul_of_nonneg_left (h t ht).1 ha.le
  · rw [← mul_add]
    exact (le_div_iff₀' ha).mp (h t ht).2.2

lemma null_neg_deriv (bd : ∃ C, ∀ t < τ, |f t| ≤ C)
    (deriv : ∀ t < τ, HasDerivAt f (g t) t) : Null τ (fun t => -g t) := by
  obtain ⟨C, h⟩ := bd
  exact fun _ he => ⟨f, g, C, fun t ht =>
    ⟨h t ht, deriv t ht, (add_neg_cancel _).le.trans he.le⟩⟩

lemma null_nonpos (hf : ∀ t < τ, f t ≤ 0) : Null τ f := by
  exact fun _ he => ⟨fun _ => 0, fun _ => 0, 0, fun t ht =>
    ⟨abs_zero.le, hasDerivAt_const _ _, (zero_add _).le.trans ((hf t ht).trans he.le)⟩⟩

/-- Mean value inequality, convenient form for budgets. -/
lemma increase_le {a b c : ℝ} (hab : a ≤ b)
    (h : ∀ t ∈ Icc a b, ∃ y ≤ c, HasDerivAt f y t) : f b - f a ≤ c * (b - a) := by
  rcases hab.eq_or_lt with rfl | hlt
  · simp
  have diff : DifferentiableOn ℝ f (Icc a b) := fun t ht => by
    obtain ⟨_, _, hd⟩ := h t ht
    exact hd.differentiableAt.differentiableWithinAt
  obtain ⟨t, ht, ht'⟩ := exists_deriv_eq_slope f hlt diff.continuousOn
    (diff.mono Ioo_subset_Icc_self)
  obtain ⟨_, hle, hd⟩ := h t (Ioo_subset_Icc_self ht)
  apply (div_le_iff₀ (sub_pos.mpr hlt)).mp
  rwa [← ht', hd.deriv]

lemma Null.small (hf : Null τ f) {b ε : ℝ} (hb : b < τ) (he : 0 < ε) :
    ∃ t ≤ b, f t ≤ ε := by
  obtain ⟨U, U', C, h⟩ := hf (ε / 2) (half_pos he)
  have hC := (abs_nonneg _).trans (h b hb).1
  obtain ⟨d, hd⟩ := exists_gt ((2 * C) / (ε / 2))
  have hd0 : 0 < d := lt_of_le_of_lt (by positivity) hd
  let a := b - d
  have hab : a < b := sub_lt_self _ hd0
  by_contra! hn
  have k : U b - U a ≤ -(ε / 2) * (b - a) := by
    refine increase_le hab.le (fun t ht => ?_)
    obtain ⟨-, h1, h2⟩ := h t (ht.2.trans_lt hb)
    exact ⟨U' t, by linarith only [h2, hn t ht.2], h1⟩
  rw [show b - a = d from sub_sub_cancel _ _] at k
  linarith only [k, (div_lt_iff₀ (half_pos he)).mp hd,
    (abs_le.mp (h b hb).1).1, (abs_le.mp (h a (hab.trans hb)).1).2]

/-- Passing from derivative to finite differences. -/
lemma Null.diff_sq {s : ℝ} (hg : Null τ (fun t => g t ^ 2))
    (hfg : ∀ t < τ, HasDerivAt f (g t) t) (hs : 0 < s) :
    Null τ (fun t => (f t - f (t - s)) ^ 2) := by
  intro ε he
  let δ := ε / s ^ 2
  obtain ⟨U, U', C, h⟩ := hg δ (div_pos he (sq_pos_of_pos hs))
  -- Convolve the budget with the indicator of [0,s].
  refine ⟨fun t => s * ∫ x in (t - s)..t, U x,
    fun t => s * (U t - U (t - s)), s * (C * s), fun t ht => ?_⟩
  have hs' := sub_lt_self t hs
  have hu : uIcc (t - s) t ⊆ Iio τ := by
    rw [uIcc_of_le hs'.le]
    exact fun _ hx => hx.2.trans_lt ht
  refine ⟨?_, ?_, ?_⟩
  · rw [abs_mul, abs_of_pos hs]
    apply mul_le_mul_of_nonneg_left _ hs.le
    have hn : ∀ x ∈ uIoc (t - s) t, ‖U x‖ ≤ C := fun x hx =>
      (h x (hu (uIoc_subset_uIcc hx))).1
    simpa only [sub_sub_cancel, abs_of_pos hs, Real.norm_eq_abs] using
      intervalIntegral.norm_integral_le_of_norm_le_const hn
  · apply HasDerivAt.const_mul
    have cont : ∀ x < τ, ContinuousAt U x := fun x hx => (h x hx).2.1.continuousAt
    have contOn : ContinuousOn U (Iio τ) :=
      fun x hx => (cont x hx).continuousWithinAt
    have ht' := hs'.trans ht
    have hd := intervalIntegral.integral_hasStrictFDerivAt
      (contOn.mono hu).intervalIntegrable
      (contOn.stronglyMeasurableAtFilter isOpen_Iio _ ht')
      (contOn.stronglyMeasurableAtFilter isOpen_Iio _ ht)
      (cont _ ht') (cont _ ht)
    have hp : HasDerivAt (fun x => (x - s, x)) (1, 1) t :=
      ((hasDerivAt_id' t).sub_const s).prodMk (hasDerivAt_id' t)
    simpa using! hd.hasFDerivAt.comp_hasDerivAt (f := fun x => (x - s, x)) t hp
  · -- 2λ df/dt ≤ λ² + g²; optimize with the mean slope.
    -- Equivalently multiply U by s² and choose sλ to avoid division.
    let d := f t - f (t - s)
    let H x := s ^ 2 * U x + 2 * s * d * f x
    have heq : s ^ 2 * δ = ε := mul_div_cancel₀ ε (pow_ne_zero 2 hs.ne')
    have k : H t - H (t - s) ≤ (ε + d ^ 2) * (t - (t - s)) := by
      refine increase_le hs'.le (fun x hx => ?_)
      have hx' := hx.2.trans_lt ht
      obtain ⟨-, h1, h2⟩ := h x hx'
      refine ⟨_, ?_, (h1.const_mul _).add ((hfg x hx').const_mul _)⟩
      rw [← heq]
      linear_combination s ^ 2 * h2 + sq_nonneg (s * g x - d)
    apply (mul_le_mul_iff_right₀ hs).mp
    dsimp [H, d] at k
    linear_combination k

end

/-!
## Outgoing transport estimate
-/

lemma smooth_abs (z : ℝ) : |z| ≤ √(z ^ 2 + 1) :=
  (Real.sqrt_sq_eq_abs z).symm.le.trans (Real.sqrt_le_sqrt (le_add_of_nonneg_right zero_le_one))

/-- Backwards estimate for a scalar ODE with damping. -/
lemma backwards {a b K : ℝ} {f B : ℝ → ℝ}
    (hab : a ≤ b) (hb : |f b| ≤ K)
    (h : ∀ z ∈ Icc a b, ∃ f' B' m A : ℝ,
      HasDerivAt f f' z ∧ HasDerivAt B B' z ∧
      0 < m ∧ 0 ≤ A ∧ |-m * f' + A * f z| ≤ m * B') :
    |f a| ≤ √(K ^ 2 + 1) + B b - B a := by
  have hmono : (-√(f b ^ 2 + 1) - B b) - (-√(f a ^ 2 + 1) - B a) ≤ 0 := by
    apply le_trans _ (zero_mul (b - a)).le
    refine increase_le (f := fun z => -√(f z ^ 2 + 1) - B z) hab (fun z hz => ?_)
    obtain ⟨f', B', m, A, hd, hdB, hm, hA, he⟩ := h z hz
    refine ⟨_, ?_, (((hd.fun_pow 2).add_const 1).sqrt (by positivity)).neg.sub hdB⟩
    norm_num
    have he' : f z * (-m * f' + A * f z) ≤ √(f z ^ 2 + 1) * (m * B') := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_mul (smooth_abs _) he (abs_nonneg _) (Real.sqrt_nonneg _)
    rw [← neg_div]
    apply (div_le_iff₀ (by positivity)).mpr
    apply (mul_le_mul_iff_right₀ hm).mp
    linear_combination 2 * he' + 2 * A * sq_nonneg (f z)
  apply (smooth_abs _).trans
  have hK : √(f b ^ 2 + 1) ≤ √(K ^ 2 + 1) :=
    Real.sqrt_le_sqrt (add_le_add (sq_le_sq.mpr (hb.trans (le_abs_self _))) le_rfl)
  linear_combination hmono + hK

section
variable [Strip]

lemma F_limit : Tendsto F atFar (𝓝 H) := by
  simpa only [sub_zero] using! tendsto_const_nhds (x := H) |>.sub tendsto_x_atFar_zero

lemma eventually_b : ∀ᶠ y in atFar, b y = (F y)⁻¹ - x y ^ 2 :=
  tendsto_x_atFar.eventually Strip.outer

lemma eventually_k : ∀ᶠ y in atFar, k y = x y ^ 2 * F y := by
  filter_upwards [eventually_b, F_limit.eventually (lt_mem_nhds H_pos)] with y hb hp
  have hn := (show 0 < F y from hp).ne'
  change 1 - F y * b y = _
  rw [hb, mul_sub, mul_inv_cancel₀ hn]; ring

lemma far_b : Far 0 b :=
  (Far.of_tendsto ((F_limit.inv₀ H_pos.ne').sub (tendsto_x_atFar_zero.pow 2))).congr
    (eventually_b.mono fun _ h => h.symm)

variable {f : Scalar}

lemma ray {s z : ℝ} (hf : Regular 1 f) (hz : (s - z, z) ∈ strip)
    (hk : let y : Base := ⟨_, hz⟩; k y = x y ^ 2 * F y) :
    ∃ g, HasDerivAt (fun u => out f (s - u, u)) g z ∧
      D f ⟨_, hz⟩ = -(z * F ⟨_, hz⟩) * g := by
  let y : Base := ⟨_, hz⟩
  have hd : HasDerivAt (fun u => (s - u, u)) (-1, 1) z :=
    ((hasDerivAt_id' z).const_sub s).prodMk (hasDerivAt_id' z)
  refine ⟨_, along hf hd hz, ?_⟩
  have h : baseDir (-1, 1) f y = X f y - T f y := by
    rw [baseDir_apply _ hf, X_apply hf, T_apply hf, ← map_sub]
    congr 1
    ext <;> simp
  rw [D_eq]
  change r y * k y * T f y - x y * F y * X f y =
    -(x y * F y) * baseDir (-1, 1) f y
  rw [h, show k y = x y ^ 2 * F y from hk, pow_two,
    ← mul_assoc, ← mul_assoc, r_mul_x_apply]
  ring

/-- Outgoing rays are straight in the far region. Integrating a transport equation
with favorable damping along them yields power bounds uniform in ancient time. -/
lemma transport {A : Scalar} {s w : ℝ} (hf : Nice f)
    (hA : ∀ᶠ y in atFar, 0 ≤ A y) (hg : Far s (D f + A * f))
    (hs : s ≠ 0) (hw : w ≤ s) (hw' : w ≤ 0) : Far w f := by
  obtain ⟨C, hC, hg'⟩ := hg.bound
  have hF : ∀ᶠ y in atFar, (1 : ℝ) / 4 < F y := F_limit.eventually
    (lt_mem_nhds (by unfold H; norm_num : (1 : ℝ) / 4 < H))
  obtain ⟨e, he, h⟩ := eventually_atFar.mp
    (eventually_k.and (hF.and (hA.and hg')))
  let a := min e H
  have ha : 0 < a := lt_min he H_pos
  have ha' := (min_le_right e H).trans_lt Strip.horizon
  obtain ⟨K, hK⟩ := hf.bd a a ha ha'

  -- B integrates an upper bound for the error.
  let B (z : ℝ) := 4 * C / s * z ^ s
  have hB : Far s (B ∘ x) :=
    Far.const_smul (4 * C / s) (far_iff.mpr (Asymptotics.isBigO_refl _ _))
  have hB' (z : ℝ) (hz : 0 < z) : HasDerivAt B (4 * C * z ^ s / z) z := by
    have hd := ((hasDerivAt_id' z).rpow_const (p := s) (.inl hz.ne')).const_mul (4 * C / s)
    rw [one_mul, ← mul_assoc, div_mul_cancel₀ _ hs, Real.rpow_sub_one hz.ne', ← mul_div_assoc] at hd
    exact hd

  let M := √(K ^ 2 + 1) + B a
  refine (((Far.const M).weaken hw').sub (hB.weaken hw)).of_isBigO
    (.of_bound 1 (eventually_atFar.mpr ⟨a, ha, fun y hy => ?_⟩))
  rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  let c := t y + x y
  have hzmem (z : ℝ) (hz : z ∈ Icc (x y) a) : (c - z, z) ∈ strip :=
    ⟨(sub_le_iff_le_add.mpr (add_le_add le_rfl hz.1)).trans_lt (t_lt y),
     (x_pos y).trans_le hz.1, hz.2.trans_lt ha'⟩
  rw [show f y = out f (c - x y, x y) by
    rw [show c - x y = t y from add_sub_cancel_right ..]; exact (out_coe f y).symm]
  apply le_trans _ (le_abs_self (M - B (x y)))
  refine backwards (f := fun z => out f (c - z, z)) (B := B) hy ?_ ?_
  · rw [out_mem _ (hzmem a ⟨hy, le_rfl⟩)]
    exact hK _ ⟨le_rfl, le_rfl⟩
  · intro z hz
    let Y : Base := ⟨_, hzmem z hz⟩
    have hz0 : 0 < z := x_pos Y
    obtain ⟨hk, hFY, hAY, hgY⟩ := h Y (hz.2.trans (min_le_left ..))
    obtain ⟨g, hd, heq⟩ := ray hf.reg (hzmem z hz) hk
    have hF0 : 0 < F Y := lt_trans (by norm_num) hFY
    refine ⟨g, _, z * F Y, A Y, hd, hB' z hz0, mul_pos hz0 hF0, hAY, ?_⟩
    rw [out_mem _ (hzmem z hz), ← heq]
    refine hgY.trans ?_
    change C * z ^ s ≤ _
    rw [mul_assoc, ← mul_div_assoc, mul_div_cancel₀ _ hz0.ne']
    linear_combination 4 * C * z ^ s * hFY.le

lemma transport' {s w : ℝ} (hf : Nice f) (hg : Far s (D f))
    (hs : s ≠ 0) (hw : w ≤ s) (hw' : w ≤ 0) : Far w f :=
  transport (A := 0) hf (Eventually.of_forall fun _ => le_rfl) (by simpa) hs hw hw'

end

/-!
## From curvature control to no incoming flux

The far Hessian bound gives the size of the field, with a mild power growth loss,
by two integrations along outgoing lines. This suffices for vanishing incoming
flux, but we do not yet have decay giving uniformly tight energy. The time difference
gains one power on the outgoing derivative, so its energy density will in fact be bounded.
-/

section
variable [Strip]

lemma far_mul_left {f g : Scalar} {s : ℝ} (hf : Far 0 f) (hg : Far s g) :
    Far s (f * g) :=
  (hf.mul hg).weaken (zero_add _).symm.le

lemma far_sq {f : Scalar} (hf : Far 0 f) : Far 0 (f ^ 2) := by
  rw [sq]; exact far_mul_left hf hf

lemma far_diff {f : Scalar} {δ s : ℝ} (hf : Regular 1 f)
    (h : Far δ (T f)) (hs : 0 < s) : Far δ (f - f ∘ past hs) := by
  obtain ⟨a, ha, C, h⟩ := h
  refine ⟨a, ha, s * C, fun y hy => ?_⟩
  have ht := (sub_lt_self (t y) hs).le
  have hd (z) (hz : z ∈ Icc (t y - s) (t y)) :=
    (along_t hf (hz.2.trans_lt (t_lt y)) (x_mem y)).hasDerivWithinAt
      (s := Icc (t y - s) (t y))
  have hb (z) (hz : z ∈ Ico (t y - s) (t y)) :
      ‖out (T f) (z, x y)‖ ≤ C * x y ^ δ := by
    rw [out_mem _ (show (z, x y) ∈ strip from ⟨hz.2.trans (t_lt y), x_mem y⟩)]
    exact h _ hy
  have hm := norm_image_sub_le_of_norm_deriv_le_segment' hd hb _ ⟨ht, le_rfl⟩
  rw [sub_sub_cancel] at hm
  rw [mul_assoc, mul_comm s]
  change ‖f y - f (past hs y)‖ ≤ _
  rw [← out_coe f y, ← out_coe f (past hs y)]
  exact hm

namespace Wave

/-- No incoming flux. -/
def Quiet (w : Wave) : Prop := Tendsto w.p atFar (𝓝 0)

/-- Bounds leading to uniformly tight energy. -/
structure Tight (w : Wave) : Prop where
  far_u : Far 0 w.u
  far_D : Far 0 (D w.u)
  far_q : Far 0 w.q

lemma Tight.quiet {w : Wave} (h : Tight w) : Quiet w :=
  (far_x.mul h.far_D).tendsto (by norm_num)

variable (w : Wave)

lemma tight {δ : ℝ} (hδ : 0 < δ) (hd : Far δ (D w.u)) : Tight w := by
  have hu := transport' w.nice_u hd hδ.ne' hδ.le le_rfl
  have hg : Far 1 (D w.q + x * w.q) := by
    rw [w.D_q, mul_sub, sub_add_cancel]
    exact (far_x.mul (far_mul_left w.far_v hu)).weaken (by norm_num)
  exact ⟨hu, hd.weaken hδ.le, transport w.nice_q
    (Eventually.of_forall fun y => (x_pos y).le)
    hg one_ne_zero zero_le_one le_rfl⟩

def Prepared : Prop := Quiet w ∧ ∀ (s) (hs : 0 < s), Tight (w.diff hs)

lemma prepare_aux {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1) {A : Scalar}
    (hA : Tendsto A atFar (𝓝 H)) (g : Far (δ - 1) (D (D w.u) + A * D w.u)) :
    Prepared w := by
  have hn := sub_neg.mpr hδ'
  have hd := transport w.nice_D (hA.eventually (eventually_ge_nhds H_pos)) g hn.ne le_rfl hn.le
  have hu := transport' w.nice_u hd hn.ne le_rfl hn.le
  have ht : Far δ (T (D w.u)) := by
    have hdd := g.sub (far_mul_left (Far.of_tendsto hA) hd)
    rw [add_sub_cancel_right] at hdd
    rw [T_eq, w.ND_u, smul_eq_mul, smul_eq_mul]
    exact (far_x.mul (hdd.sub
      (far_mul_left far_F ((far_mul_left w.far_v hu).add hd)))).weaken (by linarith only)
  refine ⟨(far_x.mul hd).tendsto (by linarith only [hδ]), fun s hs => ?_⟩
  apply tight _ hδ
  rw [w.diff_D hs]
  exact far_diff w.nice_D.reg ht hs

lemma prepare {a c δ : ℝ} (ha : 0 < a) (hc : 0 ≤ c)
    (hδ : 0 < δ) (hδ' : δ < 1)
    (far : Far δ (x * (((fun _ => a) + c • x) * (D (D w.u) - D w.u / 2) +
      a • (2 * F * D w.u)))) :
    Prepared w := by
  let m := (fun _ => a) + c • x
  let A : Scalar := fun y => (m y)⁻¹ * a * (2 * F y) - 1 / 2
  have hm (y) : 0 < m y := add_pos_of_pos_of_nonneg ha (mul_nonneg hc (x_pos y).le)
  have ht : Tendsto m atFar (𝓝 a) := by
    simpa only [mul_zero, add_zero] using!
      (tendsto_const_nhds (x := a)).add (tendsto_x_atFar_zero.const_mul c)
  have hi := ht.inv₀ ha.ne'
  have hA : Tendsto A atFar (𝓝 H) := by
    have h := ((hi.mul_const a).mul (F_limit.const_mul 2)).sub_const (1 / 2)
    rw [inv_mul_cancel₀ ha.ne', show 1 * (2 * H) - 1 / 2 = H by unfold H; norm_num] at h
    exact h
  apply w.prepare_aux hδ hδ' hA
  have g := far_r.mul far
  rw [← mul_assoc, r_mul_x, one_mul, add_comm (-1), ← sub_eq_add_neg] at g
  refine (far_mul_left (Far.of_tendsto hi) g).congr (Eventually.of_forall fun y => ?_)
  change (m y)⁻¹ * (m y * (D (D w.u) y - D w.u y / 2) + a * (2 * F y * D w.u y)) =
    D (D w.u) y + ((m y)⁻¹ * a * (2 * F y) - 1 / 2) * D w.u y
  rw [mul_add, ← mul_assoc, inv_mul_cancel₀ (hm y).ne']
  ring

end Wave

end

/-!
## Divergence identities on compact shells
-/

section
open MeasureTheory intervalIntegral
variable [Strip]

structure Shell (l h : ℝ) : Prop where
  lower : 0 < l
  le : l ≤ h
  upper : h < Strip.edge

def slice (f : Scalar) (l h s : ℝ) : ℝ := ∫ z in l..h, out f (s, z)

lemma Nice.reg0 {f : Scalar} (hf : Nice f) : Regular 0 f := hf.reg.of_le (by decide)

namespace Shell
open SmoothBranching
variable {l h : ℝ} (S : Shell l h) {f : Scalar} {s : ℝ}
include S

lemma mem {z} (hz : z ∈ Icc l h) : z ∈ Ioo 0 Strip.edge :=
  ⟨S.lower.trans_le hz.1, hz.2.trans_lt S.upper⟩

lemma pair (hs : s < Strip.top) {z} (hz : z ∈ Icc l h) : (s, z) ∈ strip :=
  ⟨hs, S.mem hz⟩

lemma left (hs : s < Strip.top) : (s, l) ∈ strip := S.pair hs ⟨le_rfl, S.le⟩
lemma right (hs : s < Strip.top) : (s, h) ∈ strip := S.pair hs ⟨S.le, le_rfl⟩

lemma cont (hf : Regular 0 f) (hs : s < Strip.top) :
    ContinuousOn (fun z => out f (s, z)) (Icc l h) :=
  hf.contDiffOn_out.continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
    (fun _ hz => S.pair hs hz)

lemma int (hf : Regular 0 f) (hs : s < Strip.top) :
    IntervalIntegrable (fun z => out f (s, z)) volume l h := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le S.le]
  exact S.cont hf hs

lemma add {a} (S' : Shell h a) (hf : Nice f) (hs : s < Strip.top) :
    slice f l h s + slice f h a s = slice f l a s :=
  integral_add_adjacent_intervals (S.int hf.reg0 hs) (S'.int hf.reg0 hs)

lemma bound {C} (hc : ∀ y, x y ∈ Icc l h → |f y| ≤ C) (hs : s < Strip.top) :
    |slice f l h s| ≤ C * (h - l) := by
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (f := fun z => out f (s, z)) ?_).trans
    (le_of_eq (congrArg (C * ·) (abs_of_nonneg (sub_nonneg.mpr S.le))))
  rw [uIoc_of_le S.le]
  intro z hz
  have hz' := Ioc_subset_Icc_self hz
  rw [out_mem _ (S.pair hs hz')]
  exact hc _ hz'

lemma bd (hf : Nice f) : ∃ C, ∀ s < Strip.top, |slice f l h s| ≤ C := by
  obtain ⟨C, hC⟩ := hf.bd l h S.lower S.upper
  exact ⟨_, fun _ hs => S.bound hC hs⟩

lemma out_nonneg (hf : ∀ y, x y ∈ Icc l h → 0 ≤ f y) (hs : s < Strip.top)
    (z) (hz : z ∈ Icc l h) : 0 ≤ out f (s, z) := by
  rw [out_mem _ (S.pair hs hz)]
  exact hf _ hz

lemma nonneg (hf : ∀ y, x y ∈ Icc l h → 0 ≤ f y) (hs : s < Strip.top) :
    0 ≤ slice f l h s := integral_nonneg S.le (S.out_nonneg hf hs)

lemma zero (hf : Nice f) (hp : ∀ y, x y ∈ Icc l h → 0 ≤ f y) (hlt : l < h)
    {y} (hy : x y ∈ Icc l h) (hz : slice f l h (t y) ≤ 0) : f y = 0 := by
  refine (hp y hy).eq_or_lt.elim Eq.symm fun hn => False.elim (hz.not_gt ?_)
  exact integral_pos hlt (S.cont hf.reg0 (t_lt y))
    (fun z h => S.out_nonneg hp (t_lt y) z (Ioc_subset_Icc_self h))
    ⟨x y, hy, hn.trans_eq (out_coe f y).symm⟩

lemma deriv (hf : Nice f) (hs : s < Strip.top) :
    HasDerivAt (slice f l h) (slice (T f) l h s) s := by
  have hd := hasDerivAt_setIntegral_compact (f := fun t z => out f (t, z)) (μ := volume)
    isCompact_Icc (fun z hz => hf.reg.contDiffAt_out ⟨_, S.pair hs hz⟩)
  simp only [integral_Icc_eq_integral_Ioc, ← integral_of_le S.le] at hd
  have he : (∫ z in l..h, _root_.deriv (fun t => out f (t, z)) s) = slice (T f) l h s := by
    apply integral_congr
    rw [uIcc_of_le S.le]
    exact fun z hz => (along_t hf.reg hs (S.mem hz)).deriv
  rw [he] at hd
  exact hd

lemma budget {e j : Scalar} (he : Nice e) (hj : Nice j)
    (hf : Nice f) (c : ℝ)
    (hd : ∀ y, x y ∈ Icc l h → T e y + X j y + c * f y ≤ 0)
    (hs : s < Strip.top) :
    slice (T e) l h s + c * slice f l h s ≤ out j (s, l) - out j (s, h) := by
  have i := S.int hj.reg.X hs
  have ft : slice (X j) l h s = out j (s, h) - out j (s, l) := by
    refine integral_eq_sub_of_hasDerivAt (f := fun z => out j (s, z)) ?_ i
    rw [uIcc_of_le S.le]
    exact fun z hz => along_x hj.reg hs (S.mem hz)
  rw [← neg_sub, ← ft]
  unfold slice
  have iT := S.int he.reg.T hs
  have iF := (S.int hf.reg0 hs).const_mul c
  rw [← intervalIntegral.integral_neg, ← intervalIntegral.integral_const_mul,
    ← integral_add iT iF]
  refine integral_mono_on S.le (iT.add iF) i.neg (fun z hz => ?_)
  have hm := S.pair hs hz
  change _ + _ ≤ -_
  rw [out_mem _ hm, out_mem _ hm, out_mem _ hm]
  linear_combination hd ⟨_, hm⟩ hz

end Shell

/-! ### Divergence in null components -/

def α : Scalar := r ^ 2 * b
def β : Scalar := r ^ 2 * k

lemma α_pos (y : Base) : 0 < α y := mul_pos (sq_pos_of_pos (r_pos y)) (b_pos y)
lemma β_pos (y : Base) : 0 < β y := mul_pos (sq_pos_of_pos (r_pos y)) (k_pos y)

lemma nice_α : Nice α := nice_r.sq.mul nice_b
lemma nice_β : Nice β := nice_r.sq.mul nice_k

variable {f : Scalar}

lemma T_sq (hf : Nice f) : T (f ^ 2) = 2 * f * T f := by
  rw [sq, T_mul hf.reg hf.reg]; ring

lemma X_sq (hf : Nice f) : X (f ^ 2) = 2 * f * X f := by
  rw [sq, X_mul hf.reg hf.reg]; ring

lemma N_sq (hf : Nice f) : N (f ^ 2) = 2 * f * N f := by
  rw [sq, N_mul hf.reg hf.reg]; ring

lemma D_sq (hf : Nice f) : D (f ^ 2) = 2 * f * D f := by
  rw [sq, D_mul hf.reg hf.reg]; ring

lemma T_α : T α = 0 := by
  rw [α, T_mul nice_r.sq.reg nice_b.reg, T_sq nice_r, T_r, T_b]
  simp

lemma T_β : T β = 0 := by
  rw [β, T_mul nice_r.sq.reg nice_k.reg, T_sq nice_r, T_r, T_k]
  simp

def density (A B : Scalar) := -(α * A) + β * B
def flux (A B : Scalar) := -A - F * B

variable {A B : Scalar}

lemma nice_density (ha : Nice A) (hb : Nice B) : Nice (density A B) :=
  (nice_α.mul ha).neg.add (nice_β.mul hb)

lemma nice_flux (ha : Nice A) (hb : Nice B) : Nice (flux A B) :=
  ha.neg.sub (nice_F.mul hb)

lemma N_scaled (A : Scalar) : r * N A = -(α * T A) - X A := by
  rw [N_eq, smul_eq_mul, smul_eq_mul, mul_sub, ← mul_assoc r x, r_mul_x, α]; ring

lemma D_scaled (B : Scalar) : r * D B = β * T B - F * X B := by
  rw [D_eq]
  change r * (r * k * T B - x * F * X B) = _
  rw [mul_sub, mul_assoc x, ← mul_assoc r x, r_mul_x, β]; ring

lemma divergence (ha : Nice A) (hb : Nice B) :
    T (density A B) + X (flux A B) = r * N A + r * D B + B := by
  rw [density, flux, map_add, map_neg, map_sub, map_neg,
    T_mul nice_α.reg ha.reg, T_mul nice_β.reg hb.reg, X_mul nice_F.reg hb.reg,
    T_α, T_β, X_F, N_scaled, D_scaled]
  ring

end

/-!
## Stationary energy

No incoming flux implies zero asymptotic mean-square flux through the horizon.
If in addition the energy is tight and has vanishing asymptotic mean on every
compact shell, the energy vanishes identically in the exterior.
-/

section
variable [Strip]

namespace Wave

variable (w : Wave)

/-- Stationary energy current density. -/
def E : Scalar := density (-(w.p ^ 2)) (F * w.q ^ 2) + w.v * w.u ^ 2

/-- Energy flux. -/
def J : Scalar := flux (-(w.p ^ 2)) (F * w.q ^ 2)

lemma nice_E : Nice w.E :=
  (nice_density w.nice_p.sq.neg (nice_F.mul w.nice_q.sq)).add (w.nice_v.mul w.nice_u.sq)

lemma nice_J : Nice w.J :=
  nice_flux w.nice_p.sq.neg (nice_F.mul w.nice_q.sq)

lemma E_eq : w.E = α * w.p ^ 2 + β * (F * w.q ^ 2) + w.v * w.u ^ 2 := by
  rw [E, density, mul_neg, neg_neg]

lemma E_apply (y : Base) :
    w.E y = α y * w.p y ^ 2 + β y * (F y * w.q y ^ 2) + w.v y * w.u y ^ 2 := by
  rw [w.E_eq]; rfl

lemma J_apply (y : Base) : w.J y = w.p y ^ 2 - F y * (F y * w.q y ^ 2) := by
  rw [J, flux, neg_neg]; rfl

lemma E_nonneg {y} (hy : x y ≤ H) : 0 ≤ w.E y := by
  rw [w.E_apply]
  have ha := α_pos y; have hb := β_pos y; have hf := F_nonneg hy; have hv := w.v_pos hy
  positivity

lemma vanishing {y} (hy : x y ≤ H) (hz : w.E y = 0) :
    w.u y = 0 ∧ w.p y = 0 := by
  rw [w.E_apply] at hz
  have ha := α_pos y; have hb := β_pos y; have hf := F_nonneg hy; have hv := w.v_pos hy
  obtain ⟨hs, hu⟩ := (add_eq_zero_iff_of_nonneg (by positivity) (by positivity)).mp hz
  obtain ⟨hp, _⟩ := (add_eq_zero_iff_of_nonneg (by positivity) (by positivity)).mp hs
  exact ⟨sq_eq_zero_iff.mp ((mul_eq_zero.mp hu).resolve_left hv.ne'),
    sq_eq_zero_iff.mp ((mul_eq_zero.mp hp).resolve_left ha.ne')⟩

lemma far_energy (hw : Tight w) : Far 0 w.E := by
  have ha : α * w.p ^ 2 = b * (D w.u) ^ 2 := by
    rw [p, α, mul_pow, mul_comm _ b, mul_assoc, ← mul_assoc (r ^ 2), ← mul_pow,
      r_mul_x, one_pow, one_mul]
  have hb : Far 0 β := far_F.congr (eventually_k.mono fun y hy => by
    change F y = r y ^ 2 * k y
    rw [hy, ← mul_assoc, ← mul_pow, r_mul_x_apply, one_pow, one_mul])
  rw [w.E_eq, ha]
  exact ((far_mul_left far_b (far_sq hw.far_D)).add
    (far_mul_left hb (far_mul_left far_F (far_sq hw.far_q)))).add
    (far_mul_left w.far_v (far_sq hw.far_u))

lemma N_p_sq : r * N (w.p ^ 2) = 2 * w.p * (w.v * w.u) := by
  rw [N_sq w.nice_p, w.N_p, mul_left_comm r, ← mul_assoc r x, r_mul_x, one_mul]

lemma D_q_sq : r * D (w.q ^ 2) = 2 * w.q * (w.v * w.u - w.q) := by
  rw [D_sq w.nice_q, w.D_q, mul_left_comm r, ← mul_assoc r x, r_mul_x, one_mul]

lemma conservation : T w.E + X w.J = 0 := by
  rw [E, J, map_add, add_right_comm, divergence w.nice_p.sq.neg (nice_F.mul w.nice_q.sq),
    T_mul w.nice_v.reg w.nice_u.sq.reg, w.T_v, T_sq w.nice_u, w.T_u,
    map_neg, mul_neg, w.N_p_sq, D_mul nice_F.reg w.nice_q.sq.reg, D_F,
    mul_add r, mul_left_comm r F, w.D_q_sq, ← mul_assoc r, mul_comm F x,
    ← mul_assoc r, r_mul_x]
  ring

/-- Outgoing boundary at an arbitrarily small cutoff. The truncated energy
provides a bounded budget. Its bound may depend on the cutoff. -/
lemma truncated (hw : Quiet w) {a ε : ℝ} (ha : 0 < a) (he : 0 < ε) :
    ∃ l ≤ a, Shell l H ∧ ∀ s < Strip.top,
      slice (T w.E) l H s + out w.p (s, H) ^ 2 ≤ ε := by
  have h : Tendsto (fun y => w.p y ^ 2) atFar (𝓝 0) := by
    unfold Quiet at hw
    simpa using hw.pow 2
  obtain ⟨c, hc, hp⟩ := eventually_atFar.mp (h.eventually (eventually_le_nhds he))
  let l := min (min a H) c
  have S : Shell l H :=
    ⟨lt_min (lt_min ha H_pos) hc, min_le_of_left_le (min_le_right ..), Strip.horizon⟩
  refine ⟨l, min_le_of_left_le (min_le_left ..), S, fun s hs => ?_⟩
  have hd := S.budget w.nice_E w.nice_J w.nice_E 0
    (fun y _ => by rw [zero_mul, add_zero]; exact (congrFun w.conservation y).le) hs
  let L : Base := ⟨_, S.left hs⟩
  let R : Base := ⟨_, S.right hs⟩
  have heq : w.J R = w.p R ^ 2 := by
    rw [w.J_apply, F_horizon (y := R) rfl, zero_mul, sub_zero]
  rw [zero_mul, add_zero, out_mem _ (S.left hs), out_mem _ (S.right hs), heq] at hd
  rw [out_mem _ (S.right hs)]
  refine (le_sub_iff_add_le.mp hd).trans (le_trans ?_ (hp L (min_le_right ..)))
  change w.J L ≤ w.p L ^ 2
  rw [w.J_apply, ← mul_assoc]
  exact sub_le_self _ (mul_nonneg (mul_self_nonneg _) (sq_nonneg _))

lemma null_horizon_p (hw : Quiet w) :
    Null Strip.top (fun s => out w.p (s, H) ^ 2) := by
  intro ε he
  obtain ⟨l, _, S, h⟩ := w.truncated hw H_pos he
  obtain ⟨C, hC⟩ := S.bd w.nice_E
  exact ⟨_, _, C, fun s hs => ⟨hC s hs, S.deriv w.nice_E hs, h s hs⟩⟩

lemma null_horizon_diff (hw : Quiet w) {a} (ha : 0 < a) :
    Null Strip.top (fun s => out (w.diff ha).u (s, H) ^ 2) := by
  have hd (s) (hs : s < Strip.top) :
      HasDerivAt (fun z => out w.u (z, H)) (out w.p (s, H)) s := by
    have h := along_t w.nice_u.reg hs H_mem
    let y : Base := ⟨(s, H), hs, H_mem⟩
    have heq : T w.u y = w.p y := by
      rw [w.T_u, Pi.sub_apply, Pi.mul_apply, F_horizon (y := y) rfl, zero_mul, sub_zero]
    rw [out_mem _ y.prop, heq] at h
    rw [out_mem _ y.prop]
    exact h
  refine ((w.null_horizon_p hw).diff_sq hd ha).mono fun s hs => ?_
  have h : (s, H) ∈ strip := ⟨hs, H_mem⟩
  have h' : (s - a, H) ∈ strip := ⟨(sub_lt_self _ ha).trans hs, H_mem⟩
  rw [out_mem _ h, out_mem _ h, out_mem _ h']
  exact le_rfl

/-- Tightness and asymptotic mean vanishing imply vanishing. -/
lemma tight_vanish (hw : Tight w)
    (hn : ∀ c, Shell c H → Null Strip.top (slice w.E c H))
    {y} (hy : x y ≤ H) :
    w.u y = 0 ∧ w.p y = 0 := by
  obtain ⟨a, ha, hax⟩ := exists_between (x_pos y)
  have hlt := hax.trans_le hy
  have S : Shell a H := ⟨ha, hlt.le, Strip.horizon⟩
  apply w.vanishing hy
  apply S.zero w.nice_E (fun _ h => w.E_nonneg h.2) hlt ⟨hax.le, hy⟩
  let s := t y
  have hs := t_lt y
  change slice w.E a H s ≤ 0
  have hb : ∃ M > (0 : ℝ), ∀ z, x z ≤ H → |w.E z| ≤ M := by
    obtain ⟨C, h⟩ := w.nice_E.bd.outer_bound (w.far_energy hw) Strip.horizon
    exact ⟨max C 1, lt_max_of_lt_right zero_lt_one,
      fun z hz => (h z hz).trans (le_max_left ..)⟩
  obtain ⟨M, hM, bound⟩ := hb

  refine le_of_forall_gt_imp_ge_of_dense (fun ε he => ?_)
  have he' : 0 < ε / 3 := by positivity
  -- Choose a thin end and then an early time of small energy.
  let c := min (ε / 3 / M) a
  have hca : c ≤ a := min_le_right ..
  have Sc : Shell c H := ⟨lt_min (div_pos he' hM) ha, hca.trans S.le, S.upper⟩
  obtain ⟨z, hzs, hsmall⟩ := (hn c Sc).small hs he'
  have hz : z < Strip.top := hzs.trans_lt hs

  -- Truncate still further out, making the incoming flux sufficiently small.
  have hd : 0 < (s - z) + 1 := add_pos_of_nonneg_of_pos (sub_nonneg.mpr hzs) zero_lt_one
  obtain ⟨l, hl, Sl, ht⟩ := w.truncated hw.quiet Sc.lower (div_pos he' hd)
  have hg : slice w.E l H s - slice w.E l H z ≤ ε / 3 := by
    have h : ε / 3 / (s - z + 1) * (s - z) ≤ ε / 3 :=
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
        (div_pos he' hd).le).trans (div_mul_cancel₀ _ hd.ne').le
    refine le_trans (increase_le hzs (fun u hu => ?_)) h
    have hu' := hu.2.trans_lt hs
    exact ⟨_, (le_add_of_nonneg_right (sq_nonneg _)).trans (ht u hu'), Sl.deriv w.nice_E hu'⟩

  have Slc : Shell l c := ⟨Sl.lower, hl, Sc.le.trans_lt Sc.upper⟩
  have thin : slice w.E l c z ≤ ε / 3 := by
    have h := Slc.bound (fun u hu => bound u (hu.2.trans Sc.le)) hz
    refine ((le_abs_self _).trans h).trans ?_
    exact (le_div_iff₀' hM).mp ((sub_le_self _ Sl.lower.le).trans (min_le_left ..))

  have Sla : Shell l a := ⟨Sl.lower, hl.trans hca, S.le.trans_lt S.upper⟩
  have hpos := Sla.nonneg (fun _ h => w.E_nonneg (h.2.trans S.le)) hs
  rw [← Sla.add S w.nice_E hs, ← Slc.add Sc w.nice_E hz] at hg
  linear_combination hg + hsmall + hpos + thin

end Wave

end

/-!
## Sideways energy

On a compact shell adjoining the horizon we obtain a dissipative estimate, with
input there only. No uniformity in the shell or potential is required. Treat
`(u,p)` and `q` as transported close to the horizon, respectively across the
horizon and tangent to it. The second component enjoys a favorable redshift
term. To make the first coercive too and absorb couplings, choose our signs as
for evolution radially away from the horizon (this need not be a timelike
energy) and insert a steep exponential radial weight.
-/

section
variable [Strip]

def W (σ L : ℝ) : Scalar := fun y => Real.exp (L * (1 - σ * F y))

lemma W_pos (σ L : ℝ) (y : Base) : 0 < W σ L y := Real.exp_pos _

lemma one_le_W {σ L} (hσ : σ = 1 ∨ σ = -1) (hL : 0 < L) (y : Base) : 1 ≤ W σ L y := by
  refine Real.one_le_exp (mul_nonneg hL.le ?_)
  rw [F_apply]
  rcases hσ with rfl | rfl <;> linarith only [x_pos y, x_lt_one y]

lemma nice_W (σ L : ℝ) : Nice (W σ L) :=
  Nice.comp_x (g := fun z => Real.exp (L * (1 - σ * (H - z)))) (by fun_prop)

lemma W_deriv (σ L : ℝ) :
    T (W σ L) = 0 ∧ X (W σ L) = (fun _ => L * σ) * W σ L := by
  let f (z : ℝ) := Real.exp (L * (1 - σ * (H - z)))
  have hd (z) : HasDerivAt f (L * σ * f z) z := by
    rw [mul_comm]
    simpa only [mul_neg_one, neg_neg] using
      (((((hasDerivAt_id' z).const_sub H).const_mul σ).const_sub 1).const_mul L).exp
  exact ⟨T_radial (fun z _ => (hd z).differentiableAt),
    X_radial (g' := fun z => L * σ * f z) (fun z _ => hd z)⟩

namespace Wave

variable (w : Wave)

def Z : Scalar := w.u ^ 2 + w.p ^ 2
def Y : Scalar := w.Z + w.q ^ 2

def raw (σ : ℝ) : Scalar := density ((fun _ => σ) * w.Z) (w.q ^ 2)
def current (σ : ℝ) : Scalar := flux ((fun _ => σ) * w.Z) (w.q ^ 2)
def R (σ L : ℝ) : Scalar := W σ L * w.raw σ
def I (σ L : ℝ) : Scalar := W σ L * w.current σ

lemma nice_Z : Nice w.Z := w.nice_u.sq.add w.nice_p.sq
lemma nice_Y : Nice w.Y := w.nice_Z.add w.nice_q.sq

lemma Z_nonneg (y) : 0 ≤ w.Z y := add_nonneg (sq_nonneg _) (sq_nonneg _)
lemma Y_nonneg (y) : 0 ≤ w.Y y := add_nonneg (w.Z_nonneg y) (sq_nonneg _)

lemma nice_raw (σ) : Nice (w.raw σ) :=
  nice_density ((Nice.const σ).mul w.nice_Z) w.nice_q.sq

lemma nice_current (σ) : Nice (w.current σ) :=
  nice_flux ((Nice.const σ).mul w.nice_Z) w.nice_q.sq

lemma nice_R (σ L) : Nice (w.R σ L) := (nice_W ..).mul (w.nice_raw _)
lemma nice_I (σ L) : Nice (w.I σ L) := (nice_W ..).mul (w.nice_current _)

lemma div_raw (σ : ℝ) :
    T (w.raw σ) + X (w.current σ) =
      2 * w.u * (((fun _ => σ) * r ^ 2 + w.v) * w.q +
        ((fun _ => σ) * w.v) * w.p) - w.q ^ 2 := by
  rw [raw, current, divergence ((Nice.const σ).mul w.nice_Z) w.nice_q.sq,
    w.D_q_sq, N_mul (.const σ) w.nice_Z.reg, N_const, zero_mul, zero_add,
    mul_left_comm r, Z, map_add, mul_add r, w.N_p_sq, N_sq w.nice_u, w.N_u]
  ring

lemma div_weighted (σ L : ℝ) :
    T (w.R σ L) + X (w.I σ L) =
      W σ L * (T (w.raw σ) + X (w.current σ) +
        (fun _ => L * σ) * w.current σ) := by
  rw [R, I, T_mul (nice_W ..).reg (w.nice_raw _).reg,
    X_mul (nice_W ..).reg (w.nice_current _).reg,
    (W_deriv ..).1, (W_deriv ..).2]
  ring

lemma current_sign {σ} (hσ : σ = 1 ∨ σ = -1) {y} (hy : 0 ≤ σ * F y) :
    σ * w.current σ y ≤ -w.Z y := by
  change σ * (-(σ * w.Z y) - F y * w.q y ^ 2) ≤ _
  rcases hσ with rfl | rfl <;> linear_combination (w.q y) ^ 2 * hy

lemma I_sign {σ} (hσ : σ = 1 ∨ σ = -1) {y} (hy : 0 ≤ σ * F y) (L : ℝ) :
    σ * w.I σ L y ≤ 0 := by
  rw [I, Pi.mul_apply, mul_left_comm]
  exact mul_nonpos_of_nonneg_of_nonpos (W_pos ..).le
    ((w.current_sign hσ hy).trans (neg_nonpos.mpr (w.Z_nonneg y)))

lemma I_horizon (σ L) {y} (hy : x y = H) :
    w.I σ L y = Real.exp L * (-(σ * w.Z y)) := by
  change Real.exp (L * (1 - σ * F y)) * (-(σ * w.Z y) - F y * w.q y ^ 2) = _
  rw [F_horizon hy, zero_mul, mul_zero, sub_zero, sub_zero, mul_one]

omit [Strip] in
lemma absorb (u p q A B L : ℝ) (hL : 2 + 2 * A ^ 2 + B ^ 2 ≤ L) :
    (2 * u * (A * q + B * p) - q ^ 2) - L * (u ^ 2 + p ^ 2) ≤
      -(1 / 2 * (u ^ 2 + p ^ 2 + q ^ 2)) := by
  have h : 2 ≤ L := by linarith only [hL, sq_nonneg A, sq_nonneg B]
  linear_combination u ^ 2 * hL + p ^ 2 * h + sq_nonneg (q - 2 * u * A) / 2 +
    sq_nonneg (p - u * B) + 3 / 2 * sq_nonneg u + sq_nonneg p / 2

variable {l h : ℝ}

lemma radial (S : Shell l h) {σ} (hσ : σ = 1 ∨ σ = -1)
    (side : ∀ y, x y ∈ Icc l h → 0 ≤ σ * F y) :
    ∃ L, ∀ s < Strip.top,
      slice (T (w.R σ L)) l h s + 1 / 2 * slice w.Y l h s ≤
        out (w.I σ L) (s, l) - out (w.I σ L) (s, h) := by
  let A := (fun _ => σ) * r ^ 2 + w.v
  let B := (fun _ => σ) * w.v
  have na : Nice A := ((Nice.const σ).mul nice_r.sq).add w.nice_v
  have nb : Nice B := (Nice.const σ).mul w.nice_v
  obtain ⟨L, hL, bound⟩ := (((Nice.const 2).add ((Nice.const 2).mul na.sq)).add
    nb.sq).bd.bound S.lower S.upper
  refine ⟨L, fun s hs => S.budget (w.nice_R ..) (w.nice_I ..) w.nice_Y _ (fun y hy => ?_) hs⟩
  have hc := mul_le_mul_of_nonneg_left (w.current_sign hσ (side y hy)) hL.le
  rw [← mul_assoc, mul_neg] at hc
  rw [← Pi.add_apply, w.div_weighted, w.div_raw, ← le_sub_iff_add_le, zero_sub, Pi.mul_apply]
  refine le_trans ?_ ((mul_le_mul_of_nonpos_right (one_le_W hσ hL y) ?_).trans (one_mul _).le)
  · apply mul_le_mul_of_nonneg_left _ (W_pos ..).le
    rw [Pi.add_apply]
    refine (add_le_add le_rfl hc).trans (absorb (w.u y) (w.p y) (w.q y) (A y) (B y) L ?_)
    exact (le_abs_self _).trans (bound y hy)
  · exact neg_nonpos.mpr (mul_nonneg (by norm_num) (w.Y_nonneg _))

lemma null_of_radial (S : Shell l h) {σ L : ℝ} {cost : ℝ → ℝ}
    (hn : Null Strip.top cost)
    (bdg : ∀ s < Strip.top,
      slice (T (w.R σ L)) l h s + 1 / 2 * slice w.Y l h s ≤ cost s) :
    Null Strip.top (slice w.Y l h) := by
  have n := null_neg_deriv (S.bd (w.nice_R σ L)) (fun _ hs => S.deriv (w.nice_R ..) hs)
  refine ((hn.add n).const_mul (by norm_num : (0 : ℝ) < 2)).mono fun s hs => ?_
  linear_combination 2 * bdg s hs

lemma null_quad (S : Shell l h) (hn : Null Strip.top (slice w.Y l h))
    {f a b c : Scalar} (hf : Nice f) (ha : Nice a) (hb : Nice b) (hc : Nice c)
    (he : f = a * w.u ^ 2 + b * w.p ^ 2 + c * w.q ^ 2) :
    Null Strip.top (slice f l h) := by
  obtain ⟨A, hA, h1⟩ := ha.bd.bound S.lower S.upper
  obtain ⟨B, _, h2⟩ := hb.bd.bound S.lower S.upper
  obtain ⟨C, _, h3⟩ := hc.bd.bound S.lower S.upper
  let M := max A (max B C)
  have hM : 0 < M := lt_max_of_lt_left hA
  refine (hn.const_mul hM).mono fun s hs => ?_
  rw [slice, slice, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on S.le (S.int hf.reg0 hs)
    ((S.int w.nice_Y.reg0 hs).const_mul M) fun z hz => ?_
  let y : Base := ⟨_, S.pair hs hz⟩
  rw [out_mem _ y.prop, out_mem _ y.prop, he]
  change a y * w.u y ^ 2 + b y * w.p y ^ 2 + c y * w.q y ^ 2 ≤
    M * (w.u y ^ 2 + w.p y ^ 2 + w.q y ^ 2)
  rw [mul_add, mul_add]
  refine add_le_add (add_le_add ?_ ?_) ?_
  all_goals apply mul_le_mul_of_nonneg_right _ (sq_nonneg _); apply le_trans (le_abs_self _)
  · exact le_max_of_le_left (h1 y hz)
  · exact le_max_of_le_right (le_max_of_le_left (h2 y hz))
  · exact le_max_of_le_right (le_max_of_le_right (h3 y hz))

/-- Mean vanishing horizon data propagate across the exterior. -/
lemma exterior_null (hw : Quiet w)
    (hn : Null Strip.top (fun s => out w.u (s, H) ^ 2)) (S : Shell l H) :
    Null Strip.top (slice w.E l H) := by
  obtain ⟨L, h⟩ := w.radial S (.inl rfl)
    (fun _ hy => mul_nonneg zero_le_one (F_nonneg hy.2))
  have n := (hn.add (w.null_horizon_p hw)).const_mul (Real.exp_pos L)
  have ny : Null Strip.top (slice w.Y l H) := by
    refine w.null_of_radial (σ := 1) (L := L) S n (fun s hs => (h s hs).trans ?_)
    let y : Base := ⟨_, S.left hs⟩
    have np := w.I_sign (y := y) (.inl rfl) (mul_nonneg zero_le_one (F_nonneg S.le)) L
    rw [one_mul] at np
    rw [out_mem _ y.prop, out_mem _ (S.right hs),
        out_mem _ (S.right hs), out_mem _ (S.right hs),
        w.I_horizon _ _ (y := ⟨_, S.right hs⟩) rfl, one_mul, mul_neg, sub_neg_eq_add]
    exact add_le_of_nonpos_left np
  refine w.null_quad S ny w.nice_E w.nice_v nice_α (nice_β.mul nice_F) ?_
  rw [w.E_eq]; ring

lemma R_inside (L : ℝ) :
    w.R (-1) L = W (-1) L * (α * w.Z + β * w.q ^ 2) := by
  rw [R, raw, density]
  change W _ _ * (-(α * (-1 * w.Z)) + β * w.q ^ 2) = _
  rw [neg_one_mul, mul_neg, neg_neg]

lemma R_inside_nonneg (L) (y) : 0 ≤ w.R (-1) L y := by
  rw [w.R_inside]
  exact mul_nonneg (W_pos ..).le (add_nonneg
    (mul_nonneg (α_pos _).le (w.Z_nonneg y)) (mul_nonneg (β_pos _).le (sq_nonneg _)))

lemma R_inside_zero {L y} (hz : w.R (-1) L y = 0) : w.u y = 0 := by
  rw [w.R_inside] at hz
  by_contra hn
  exact (mul_pos (W_pos (-1) L y) (add_pos_of_pos_of_nonneg
    (mul_pos (α_pos y) (add_pos_of_pos_of_nonneg
      (sq_pos_of_ne_zero hn) (sq_nonneg (w.p y))))
    (mul_nonneg (β_pos y).le (sq_nonneg (w.q y))))).ne' hz

/-- Vanishing horizon data imply vanishing behind the horizon. -/
lemma inside (hor : ∀ y, x y = H → w.u y = 0 ∧ w.p y = 0)
    {y} (hy : H < x y) : w.u y = 0 := by
  let h := x y
  have S : Shell H h := ⟨H_pos, hy.le, (x_mem y).2⟩
  have side (z) (hz : x z ∈ Icc H h) : 0 ≤ -1 * F z := by
    rw [neg_one_mul]
    exact neg_nonneg.mpr (sub_nonpos.mpr hz.1)
  obtain ⟨L, bdg⟩ := w.radial S (.inr rfl) side
  have dec (s) (hs : s < Strip.top) :
      slice (T (w.R (-1) L)) H h s + 1 / 2 * slice w.Y H h s ≤ 0 := by
    apply (bdg s hs).trans
    let z : Base := ⟨_, S.left hs⟩
    obtain ⟨hu, hp⟩ := hor z rfl
    have hZ : w.Z z = 0 := by change w.u z ^ 2 + w.p z ^ 2 = _; rw [hu, hp]; norm_num
    rw [out_mem _ z.prop, out_mem _ (S.right hs), w.I_horizon _ _ rfl, hZ,
      mul_zero, neg_zero, mul_zero, zero_sub, ← neg_one_mul]
    exact w.I_sign (.inr rfl) (side ⟨_, S.right hs⟩ ⟨S.le, le_rfl⟩) L

  have nr : Null Strip.top (slice (w.R (-1) L) H h) := by
    have ny := w.null_of_radial S (null_nonpos fun _ _ => le_rfl) dec
    have n := nice_W (-1) L
    refine w.null_quad S ny (w.nice_R ..) (n.mul nice_α) (n.mul nice_α) (n.mul nice_β) ?_
    rw [w.R_inside, Z]; ring

  -- The slice cost is both null and nonincreasing.
  refine w.R_inside_zero (L := L) (S.zero (w.nice_R ..)
    (fun z _ => w.R_inside_nonneg L z) hy ⟨S.le, le_rfl⟩ ?_)
  refine le_of_forall_gt_imp_ge_of_dense (fun ε he => ?_)
  obtain ⟨a, ha, hsmall⟩ := nr.small (t_lt y) he
  refine le_trans (sub_nonpos.mp ((increase_le ha ?_).trans (zero_mul _).le)) hsmall
  intro s hs
  have hs' := hs.2.trans_lt (t_lt y)
  have np := S.nonneg (fun z _ => w.Y_nonneg z) hs'
  exact ⟨_, (le_add_of_nonneg_right (mul_nonneg (by norm_num) np)).trans (dec s hs'),
    S.deriv (w.nice_R ..) hs'⟩

end Wave

end

/-!
## Conclusion of ancient scalar rigidity

In the exterior we now get stationarity. The static ODE forces
vanishing: `p*u` is nonincreasing in `x` and zero on the horizon, hence
nonnegative; thus `p^2` is nonincreasing as well, and tends to zero at
infinity by the no-incoming condition. Then use positivity of the potential.
-/

section
variable [Strip]

lemma T_zero {f : Scalar} (hf : Nice f) (y)
    (h : ∀ (s) (hs : 0 < s), f y - f (past hs y) = 0) : T f y = 0 := by
  have hz (z) (hz : z ≤ t y) : out f (z, x y) = f y := by
    rcases hz.eq_or_lt with rfl | hlt
    · exact out_coe f y
    have hs := sub_pos.mpr hlt
    have heq : (past hs y).val = (z, x y) := Prod.ext (sub_sub_cancel ..) rfl
    rw [← heq, out_coe]
    exact (sub_eq_zero.mp (h _ hs)).symm
  have hd := along_t hf.reg (t_lt y) (x_mem y)
  rw [show out (T f) (t y, x y) = _ from out_coe _ y] at hd
  exact UniqueDiffWithinAt.eq_deriv _ (uniqueDiffWithinAt_Iic _)
    hd.hasDerivWithinAt ((hasDerivAt_const _ (f y)).hasDerivWithinAt.congr hz (hz _ le_rfl))

lemma X_zero {f : Scalar} (hf : Nice f) (h : ∀ y, x y ≤ H → f y = 0)
    {y} (hy : x y ≤ H) : X f y = 0 := by
  have hz (z) (hz : z ∈ Ioc 0 H) : out f (t y, z) = 0 := by
    have hm : (t y, z) ∈ strip := ⟨t_lt y, hz.1, hz.2.trans_lt Strip.horizon⟩
    rw [out_mem _ hm]
    exact h _ hz.2
  have hd := along_x hf.reg (t_lt y) (x_mem y)
  rw [show out (X f) (t y, x y) = _ from out_coe _ y] at hd
  have hy' : x y ∈ Ioc 0 H := ⟨x_pos y, hy⟩
  exact UniqueDiffWithinAt.eq_deriv _ (uniqueDiffOn_Ioc _ _ _ hy')
    hd.hasDerivWithinAt ((hasDerivAt_const _ 0).hasDerivWithinAt.congr hz (hz _ hy'))

lemma radial_le {f : Scalar} (hf : Nice f) (h : ∀ y, x y ≤ H → X f y ≤ 0)
    {y z} (ht : t y = t z) (hy : x y ≤ H) (hz : x z ≤ x y) : f y ≤ f z := by
  have hle : out f (t y, x y) - out f (t y, x z) ≤ 0 := by
    refine (increase_le (f := fun u => out f (t y, u)) hz ?_).trans (zero_mul _).le
    intro u hu
    have hm : u ∈ Ioo 0 Strip.edge :=
      ⟨(x_pos z).trans_le hu.1, hu.2.trans_lt (x_mem y).2⟩
    refine ⟨_, ?_, along_x hf.reg (t_lt y) hm⟩
    rw [out_mem _ (show (t y, u) ∈ strip from ⟨t_lt y, hm⟩)]
    exact h _ (hu.2.trans hy)
  rw [show out f (t y, x y) = _ from out_coe _ y, ht,
      show out f (t z, x z) = _ from out_coe _ z] at hle
  exact sub_nonpos.mp hle

namespace Wave
variable (w : Wave) (hw : Prepared w)
include hw

lemma stationary {y} (hy : x y ≤ H) : T w.u y = 0 ∧ T w.p y = 0 := by
  have h (s) (hs : 0 < s) : (w.diff hs).u y = 0 ∧ (w.diff hs).p y = 0 := by
    have tight := hw.2 s hs
    exact (w.diff hs).tight_vanish tight (fun _ =>
      (w.diff hs).exterior_null tight.quiet (w.null_horizon_diff hw.1 hs)) hy
  refine ⟨T_zero w.nice_u y (fun s hs => (h s hs).1),
    T_zero w.nice_p y (fun s hs => ?_)⟩
  have hp := (h s hs).2
  rw [diff_p] at hp
  exact hp

lemma static {y} (hy : x y ≤ H) :
    w.p y = F y * w.q y ∧
    X w.u y = -(r y ^ 2 * w.q y) ∧
    X w.p y = -(w.v y * w.u y) := by
  obtain ⟨htu, htp⟩ := w.stationary hw hy
  have hx (f : Scalar) (ht : T f y = 0) : X f y = -((r * N f) y) := by
    rw [N_scaled, Pi.sub_apply, Pi.neg_apply, Pi.mul_apply, ht, mul_zero, neg_zero,
      zero_sub, neg_neg]
  rw [hx _ htu, hx _ htp, w.N_u, w.N_p, ← mul_assoc r x, r_mul_x, one_mul,
      ← mul_assoc, sq]
  rw [w.T_u] at htu
  exact ⟨sub_eq_zero.mp htu, rfl, rfl⟩

lemma pu_nonneg {y} (hy : x y ≤ H) : 0 ≤ w.p y * w.u y := by
  have hd (z) (hz : x z ≤ H) : X (w.p * w.u) z ≤ 0 := by
    obtain ⟨hp, hu, hxp⟩ := w.static hw hz
    rw [X_mul w.nice_p.reg w.nice_u.reg, Pi.add_apply, Pi.mul_apply, Pi.mul_apply,
        hp, hu, hxp]
    have hv := w.v_pos hz
    have hf := F_nonneg hz
    linear_combination w.v z * sq_nonneg (w.u z) +
      F z * r z ^ 2 * sq_nonneg (w.q z)
  let z : Base := ⟨(t y, H), t_lt y, H_mem⟩
  have hp := (w.static hw (y := z) le_rfl).1
  have h := radial_le (y := z) (z := y) (w.nice_p.mul w.nice_u) hd rfl le_rfl hy
  rw [Pi.mul_apply, hp, F_horizon (y := z) rfl, zero_mul, zero_mul] at h
  exact h

lemma p_zero {y} (hy : x y ≤ H) : w.p y = 0 := by
  have hd (z) (hz : x z ≤ H) : X (w.p ^ 2) z ≤ 0 := by
    rw [X_sq w.nice_p, Pi.mul_apply, Pi.mul_apply, (w.static hw hz).2.2]
    change 2 * _ * _ ≤ _
    have hv := w.v_pos hz
    linear_combination 2 * w.v z * w.pu_nonneg hw hz
  have hp : Tendsto (fun z => w.p z ^ 2) atFar (𝓝 0) := by
    have h := hw.1
    unfold Quiet at h
    simpa using h.pow 2
  apply sq_eq_zero_iff.mp
  apply le_antisymm _ (sq_nonneg _)
  refine le_of_forall_gt_imp_ge_of_dense fun ε he => ?_
  obtain ⟨a, ha, h⟩ := eventually_atFar.mp (hp.eventually (eventually_le_nhds he))
  let z : Base := ⟨(t y, min (x y) a), t_lt y, lt_min (x_pos y) ha,
    (min_le_left ..).trans_lt (x_mem y).2⟩
  exact (radial_le (y := y) (z := z) w.nice_p.sq hd rfl hy
    (min_le_left ..)).trans (h z (min_le_right ..))

lemma u_zero {y} (hy : x y ≤ H) : w.u y = 0 := by
  have hx := X_zero w.nice_p (fun _ => w.p_zero hw) hy
  rw [(w.static hw hy).2.2, neg_eq_zero] at hx
  exact (mul_eq_zero.mp hx).resolve_left (w.v_pos hy).ne'

lemma rigidity : w.u = 0 := by
  funext y
  rcases le_or_gt (x y) H with h | h
  · exact w.u_zero hw h
  · exact w.inside (fun _ hz => ⟨w.u_zero hw hz.le, w.p_zero hw hz.le⟩) h

end Wave
end

/-- Ancients with positive potential and no incoming radiation are trivial. -/
public theorem vanish [Strip] {ψ : Scalar}
    (V : ℝ → ℝ) (V_cont : ContDiffOn ℝ 1 V (Ico 0 Strip.edge))
    (V_pos : ∀ u ∈ Ioc (0:ℝ) (1/2), 0 < V u)
    (reg : Regular 2 ψ) (bound : Bdd ψ) (boundD : Bdd (D ψ)) (boundN : Bdd (N ψ))
    (wave : N (D ψ) - D ψ = (V ∘ x) * ψ)
    {a c δ : ℝ} (ha : 0 < a) (hc : 0 ≤ c) (hδ : 0 < δ) (hδ' : δ < 1)
    (far : Far δ (x * (((fun _ => a) + c • x) * (D (D ψ) - D ψ / 2) +
      a • (2 * F * D ψ)))) :
    ψ = 0 := by
  let w : Wave := ⟨V, V_cont, V_pos, ψ, reg, bound, boundD, boundN, wave⟩
  exact w.rigidity (w.prepare ha hc hδ hδ' far)

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Ancient.Liouville
