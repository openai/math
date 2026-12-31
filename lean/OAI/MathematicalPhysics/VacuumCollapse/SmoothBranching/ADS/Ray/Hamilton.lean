module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WallDirectRayAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ray.RayHamilton
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODEPath
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNearJet
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WallBoundaryFace
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManVel
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorBilinearSmooth

/-!
# Hamilton-flow transport through a propagation chart

Provider for `Hamilton.API`. The argument, used through the long leg and
through the outer layers (ADe, ADl), has three parts here:

* For Hamiltonian as in `Hamilton`, root identities, a criterion for
  small jets, flow estimates at monads of transverse phase points, and
  preservation of the canonical form.
* Lifting to an actual null immersion at a label: exact argument and
  formulas at endpoints.
* Motion of launch labels via the estimates; application on a whole
  incoming cut and representation of the outgoing graph.

Roadmap (private names):

* `Chart.Root.pair` gives lowered velocity in chart coordinates: for
  longitudinal time `t`, the negative of the covector `(-H,p)`
  divided by the square root of the discriminant.
* Slow time by `t = slow r s`, with positive derivative
  `rate r s`; see `motor` for choice of tilt parameter `r`.
  `Chart.Route.contact`: the pulled-back canonical form along the
  flow in these parameters is the initial momentum form.
* `Job` collects chart, tilt and starting cut to generate sheet `F`.
  `Regular.null` is tangential nullity (initial momentum annihilates
  angular variations; apply contact with pair). `Run` hypotheses ensure
  this works along an immersed column. At end seams `Run.port` we read
  the momentum in polar coordinates directly; on arrival at the wall
  `Run.normal` gives transverse hit using positivity on the near side
  in chart time.
* `Transit` works near one label on a limiting cut. This gives `run`,
  including verifying noncaustic behavior by `rank`: the differential
  in initial transverse position tends to identity in position component.
  `ray` propagates the stamps by choosing the cut according to each stamp;
  fix the ambiguity of the angular momentum so that it returns the exact
  input vector at the starting seam (`stamp_read`), hence a near vector
  at the next seam. `Horizon.graph` works over all angles, inverting the
  near-identity relabeling by endpoint angle.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ray.Hamilton

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

noncomputable section

open Cone.Extensions SmoothBranching.Extensions Ultra.NearJet.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open _root_.Filter _root_.Set Ultra
open scoped Topology _root_.ContDiff _root_.Matrix
open scoped FastInstances FastInstances.Normed
open scoped Matrix.Norms.Elementwise

sb_fix_matrix

/-!
## Part 1. The ray Hamiltonian: estimates and flow

Pointwise jet bounds to any finite order, on normalizing the quadratic
(coefficients and unknown). The normalized equation has tiny constant term.

Hamiltonian identities give null lifts and characterize their momenta.
We prove convergence of the flow in slowed longitudinal time. This is
to use an open-domain ODE theorem without requiring any uniform estimates
outside the actual propagation region. We prove exact preservation of the
canonical form along the flow, also for variations of initial data.
Cf. ADe and ADl.
-/

def delta (v : ℝ × ℝ × ℝ) : ℝ :=
  v.2.1 ^ 2 - v.1 * v.2.2

def factor (v : ℝ × ℝ × ℝ) : ℝ :=
  (-v.2.1 + Real.sqrt (delta v))⁻¹

lemma cd_delta {v : ℝ × ℝ × ℝ} {k : ℕ∞ω} :
    ContDiffAt ℝ k delta v :=
  ((contDiffAt_id.snd.fst.pow 2).sub (contDiffAt_id.fst.mul contDiffAt_id.snd.snd))

lemma cd_factor {v : ℝ × ℝ × ℝ} {k : ℕ∞ω}
    (hd : v.2.1 < 0) (hp : 0 < delta v) :
    ContDiffAt ℝ k factor v :=
  (contDiffAt_id.snd.fst.neg.add (cd_delta.sqrt hp.ne')).inv
    (add_pos (neg_pos.mpr hd) (Real.sqrt_pos.mpr hp)).ne'

lemma factor_eq (q : Quad) (a d c σ L : ℝ)
    (hL : 0 < L) (ha : σ * q.a = L * a) (hd : q.d = L * d)
    (hc : q.c = σ * L * c) :
    (d < 0 → 0 < delta (a, d, c) → q.Good) ∧
    q.root = σ * factor (a, d, c) * -c := by
  have Δ : q.disc = L ^ 2 * delta (a, d, c) := by
    rw [Quad.disc, hd, hc]
    change _ = _ * (d ^ 2 - a * c)
    linear_combination - L * c * ha
  constructor
  · intro hd' hp
    unfold Quad.Good
    rw [hd, Δ]
    exact ⟨mul_neg_of_pos_of_neg hL hd', mul_pos (pow_pos hL _) hp⟩
  · unfold Quad.root factor
    rw [hd, hc, Δ, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hL.le,
      ← mul_neg L d, ← mul_add, div_eq_mul_inv, mul_inv]
    dsimp
    linear_combination - σ * c * (-d + Real.sqrt (delta (a, d, c)))⁻¹ *
      mul_inv_cancel₀ hL.ne'

theorem tiny {C : Hy Chart} {k : ℕ} {x : Hy Param}
    (σ a d c : Hy (Param → ℝ))
    (he : Ev (∀ᶠ u in 𝓝 x, 0 < σ u ∧ ∃ L : ℝ, 0 < L ∧
      σ u * (C.quad u).a = L * a u ∧
      (C.quad u).d = L * d u ∧
      (C.quad u).c = σ u * L * c u))
    (hs : JetAt .base k 1 σ x)
    (ha : JetAt .base k 1 a x)
    (hd : JetAt .base k 1 d x)
    (neg : ∃ l : ℝ, l < 0 ∧ Near (𝓝 l) (d x))
    (hc : Ev (ContDiffAt ℝ k c x))
    (hc' : Near (𝓝 0) (jnorm k c x)) : Tiny C k x := by
  obtain ⟨l, hl, td⟩ := neg
  obtain ⟨a₀, ta⟩ : ∃ a₀, Near (𝓝 a₀) (a x) := by
    obtain ⟨K, hK⟩ := bound_one_iff.mp (Budget.bound_base.mp ha.val)
    exact exists_near_of_norm_le (hK.mono fun hi => (le_abs_self _).trans hi)
  let ε : Hy ℝ := jnorm k c x
  have hε : ε ≺ 1 := near_zero_iff.mp hc'
  have jc : JetAt .base k ε c x := ⟨hc, .rfl⟩
  have tc : Near (𝓝 0) (c x) := by
    rw [near_nhds_iff]
    simp only [dist_zero_right]
    exact (Budget.bound_base.mp jc.val).trans_strict hε

  let v : Hy (Param → ℝ × ℝ × ℝ) := fun u => (a u, d u, c u)
  have tv : Near (𝓝 (a₀, l, 0)) (v x) := ta.prodMk (td.prodMk tc)
  have dp : 0 < delta (a₀, l, 0) := by simpa [delta] using sq_pos_of_ne_zero hl.ne
  have vp : Ev (0 < delta (v x)) :=
    (tv.map_nhds (cd_delta (k := 0)).continuousAt).ev_pos dp
  have good : Ev (C.quad x).Good := by
    filter_upwards [he, td.ev_lt (.const 0) hl, vp] with i hi di pi
    obtain ⟨_, L, hL, e₁, e₂, e₃⟩ := hi.self_of_nhds
    exact (factor_eq _ _ _ _ _ L hL e₁ e₂ e₃).1 di pi

  have jv : JetAt .base k 1 v x :=
    ha.prodMk (hd.prodMk (jc.mono (Budget.bound_base.mpr hε.bound)))
  have jf : JetAt .base k 1 (fun u => factor (v u)) x :=
    jv.comp_left (.of_near (cd_factor hl dp) tv) (.const k)
  have j : JetAt .base k ε C.H x := by
    have j := (hs.mul jf (.const k)).mul jc.neg (.const k)
    simp only [one_mul] at j
    apply j.congr
    filter_upwards [he] with i hi
    filter_upwards [hi] with u hu
    obtain ⟨_, L, hL, e₁, e₂, e₃⟩ := hu
    exact (factor_eq _ _ _ _ _ L hL e₁ e₂ e₃).2
  exact ⟨good, j.cd, near_zero_iff.mpr ((Budget.bound_base.mp j.bound).trans_strict hε)⟩

/-! ### Root and its first derivatives -/

lemma tx_dot {n : ℕ} (a : ℝ) (x : V n) (b : ℝ) (z : V n) :
    tx a x ⬝ᵥ tx b z = a * b + x ⬝ᵥ z := by
  rw [dotProduct, Fin.sum_univ_succ]
  simp only [tx_zero, tx_succ]
  rfl

abbrev Phase := V 3 × V 3

/-- Dual coordinates via Euclidean dot. -/
def dualV : (V 3 →L[ℝ] ℝ) →L[ℝ] V 3 :=
  .pi fun i => .apply ℝ ℝ (Pi.single i 1)

lemma dot_dualV (L : V 3 →L[ℝ] ℝ) (v : V 3) :
    v ⬝ᵥ dualV L = L v :=
  (clm_apply_eq_sum L v).symm

open ContinuousLinearMap in
/-- From differential of Hamiltonian to flow vector. -/
def skew : (Param →L[ℝ] ℝ) →L[ℝ] Phase :=
  let P : V 3 →L[ℝ] Param := .prod 0 (inr ℝ _ _)
  let Y : V 3 →L[ℝ] Param := .prod 0 (inl ℝ _ _)
  (dualV.comp (P.precomp ℝ)).prod (-(dualV.comp (Y.precomp ℝ)))

namespace Chart

variable (C : Chart)

/-- Hamiltonian vector field. -/
def rhs (z : Param) : Phase := skew (fderiv ℝ C.H z)

lemma dot_rhs (z : Param) (v : V 3) :
    v ⬝ᵥ (C.rhs z).1 = fderiv ℝ C.H z (0, 0, v) :=
  dot_dualV ((fderiv ℝ C.H z).comp (.prod 0 (.inr ℝ _ _))) v

lemma dH (z : Param) (v w : V 3) :
    fderiv ℝ C.H z (0, v, w) = w ⬝ᵥ (C.rhs z).1 - v ⬝ᵥ (C.rhs z).2 := by
  rw [dot_rhs]
  let L := (fderiv ℝ C.H z).comp (ContinuousLinearMap.prod 0 (.inl ℝ _ _))
  change _ = _ - v ⬝ᵥ (-dualV L)
  rw [dotProduct_neg, dot_dualV, sub_neg_eq_add]
  change _ = _ + fderiv ℝ C.H z (0, v, 0)
  rw [← map_add]
  simp

def cov (z : Param) := tx (-C.H z) z.2.2

def speed (z : Param) := Real.sqrt (C.quad z).disc

structure Root (z : Param) : Prop where
  lor : Lorentz (C.g.mat (tx z.1 z.2.1))
  good : ∀ᶠ z' in 𝓝 z, (C.quad z').Good
  diff : DifferentiableAt ℝ C.H z

variable {C} {z : Param}

lemma Root.pos (h : C.Root z) : 0 < C.speed z :=
  Real.sqrt_pos.mpr h.good.self_of_nhds.2

lemma q_eq (q : Quad) (h : q.Good) :
    (-q.root) ^ 2 * q.a + 2 * (-q.root * q.d) + q.c = 0 ∧
    -q.root * q.a + q.d = -Real.sqrt q.disc := by
  have hp := (add_pos (neg_pos.mpr h.1) (Real.sqrt_pos.mpr h.2)).ne'
  have e : q.root * (-q.d + Real.sqrt q.disc) = -q.c := div_mul_cancel₀ _ hp
  have s := Real.sq_sqrt h.2.le
  conv_rhs at s => rw [Quad.disc]
  have e' : -q.root * q.a + q.d = -Real.sqrt q.disc := by
    apply mul_right_cancel₀ hp
    linear_combination s - q.a * e
  exact ⟨by linear_combination e - q.root * e', e'⟩

lemma tx_split (a : ℝ) (v : V 3) :
    tx a v = a • tx 1 0 + tx 0 v := by
  rw [← tx_smul, ← tx_add, mul_one, add_zero, smul_zero, zero_add]

lemma algebra (hl : Lorentz (C.g.mat (tx z.1 z.2.1))) (hg : (C.quad z).Good) :
    bil (C.g.mat (tx z.1 z.2.1))⁻¹ (C.cov z) (C.cov z) = 0 ∧
    bil (C.g.mat (tx z.1 z.2.1))⁻¹ (tx 1 0) (C.cov z) = -C.speed z := by
  unfold cov
  rw [tx_split (-C.H z), bil_add_self hl.isSymm.inv, bil_smul_smul, bil_smul_left,
    bil_add_right, bil_smul_right]
  exact q_eq _ hg

/-- Differentiate the null identity in momentum. -/
lemma cov_perp (h : C.Root z) (v : V 3) :
    bil (C.g.mat (tx z.1 z.2.1))⁻¹ (tx (-(v ⬝ᵥ (C.rhs z).1)) v) (C.cov z) = 0 := by
  let A := (C.g.mat (tx z.1 z.2.1))⁻¹
  let f (s : ℝ) : Param := (z.1, z.2.1, z.2.2 + s • v)
  have e : f 0 = z := by simp [f]
  have dp : HasDerivAt (fun s => (f s).2.2) v 0 := by
    simpa only [one_smul] using
      ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add z.2.2
  have df : HasDerivAt f (0, 0, v) 0 :=
    (hasDerivAt_const ..).prodMk ((hasDerivAt_const ..).prodMk dp)
  have dh := (show HasFDerivAt C.H (fderiv ℝ C.H z) (f 0) by
    rw [e]; exact h.diff.hasFDerivAt).comp_hasDerivAt _ df
  rw [← dot_rhs] at dh
  let u := tx (-(v ⬝ᵥ (C.rhs z).1)) v
  have dq : HasDerivAt (fun s => C.cov (f s)) u 0 := dh.neg.tx dp
  have dz := (hasDerivAt_const (0 : ℝ) A).bil dq dq
  have ez : (fun s => bil A (C.cov (f s)) (C.cov (f s))) =ᶠ[𝓝 0] fun _ => 0 := by
    have t := df.continuousAt.tendsto
    rw [e] at t
    exact (t.eventually h.good).mono fun s hs => (algebra (z := f s) h.lor hs).1
  have eq := dz.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq ez)
  have bz : bil 0 (C.cov z) (C.cov z) = 0 := by simp [bil]
  have sym : A.IsSymm := h.lor.isSymm.inv
  rw [e, bz, sym.bil_comm (C.cov z)] at eq
  change bil A u (C.cov z) = 0
  linear_combination eq/2

lemma cov_dot (h : C.Root z) (t : ℝ) (v : V 3) :
    bil (C.g.mat (tx z.1 z.2.1))⁻¹ (tx t v) (C.cov z) =
      -C.speed z * (t + v ⬝ᵥ (C.rhs z).1) := by
  have qs := (algebra h.lor h.good.self_of_nhds).2
  have qp := cov_perp h v
  rw [tx_split (-(v ⬝ᵥ (C.rhs z).1)), bil_add_left, bil_smul_left, qs] at qp
  rw [tx_split t, bil_add_left, bil_smul_left, qs]
  linear_combination qp

lemma Root.euler (h : C.Root z) : z.2.2 ⬝ᵥ (C.rhs z).1 = C.H z := by
  have q := cov_dot h (-C.H z) z.2.2
  have e := q.symm.trans (algebra h.lor h.good.self_of_nhds).1
  exact (neg_add_eq_zero.mp ((mul_eq_zero.mp e).resolve_left
    (neg_ne_zero.mpr h.pos.ne'))).symm

lemma Root.raise (h : C.Root z) :
    (C.g.mat (tx z.1 z.2.1))⁻¹ *ᵥ C.cov z = -C.speed z • tx 1 (C.rhs z).1 := by
  apply dotProduct_eq_iff.mp
  intro w
  rw [dotProduct_comm _ w, dotProduct_comm _ w]
  rw [← tx_sp w, dotProduct_smul, tx_dot, mul_one, smul_eq_mul]
  exact cov_dot h _ _

lemma Root.pair (h : C.Root z) (t : ℝ) (v : V 3) :
    bil (C.g.mat (tx z.1 z.2.1)) (tx 1 (C.rhs z).1) (tx t v) =
      -(C.speed z)⁻¹ * (-C.H z * t + z.2.2 ⬝ᵥ v) := by
  have e := h.lor.bil_raise_left (C.cov z) (tx t v)
  rw [h.raise, bil_smul_left, cov, tx_dot] at e
  rw [← e, ← mul_assoc, neg_mul_neg, inv_mul_cancel₀ h.pos.ne', one_mul]

end Chart

/-! ### Slowing near longitudinal endpoints

To apply the ordinary open-domain ODE convergence theorem, we slow
longitudinal time near both endpoints of the closed chart interval.
In the limit this is a smooth transition, mapping all times back to
the interval. Add a tiny positive tilt to retain a genuinely regular
parameter. We control this perturbation even a little way past both
endpoints by choosing it sufficiently small (using continuity for
each individual metric, not a uniform extension estimate).
-/

def slow (r s : ℝ) := (1 - r) * Real.smoothTransition s + r * s
def rate (r s : ℝ) := (1 - r) * deriv Real.smoothTransition s + r
def shift (r : ℝ) (z : Param) : Param := (slow r z.1, z.2)

lemma cd_slow (k : ℕ) : ContDiff ℝ k (Function.uncurry slow) :=
  ((contDiff_const.sub contDiff_fst).mul
    (Real.smoothTransition.contDiff.comp contDiff_snd)).add
    (contDiff_fst.mul contDiff_snd)

lemma cd_rate (k : ℕ) : ContDiff ℝ k (Function.uncurry rate) :=
  ((contDiff_const.sub contDiff_fst).mul
    ((ContDiff.deriv' Real.smoothTransition.contDiff).comp contDiff_snd)).add contDiff_fst

lemma cd_shift (k : ℕ) : ContDiff ℝ k (Function.uncurry shift) :=
  ((cd_slow k).comp (contDiff_fst.prodMk contDiff_snd.fst)).prodMk contDiff_snd.snd

lemma slow_d (r s : ℝ) : HasDerivAt (slow r) (rate r s) s := by
  have h := ((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) s).hasDerivAt
  simpa only [mul_one] using! (h.const_mul (1-r)).add ((hasDerivAt_id' s).const_mul r)

lemma slow_limit (s : ℝ) : slow 0 s ∈ Icc 0 1 := by
  rw [slow, sub_zero, one_mul, zero_mul, add_zero]
  exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

lemma slow_zero (r : ℝ) : slow r 0 = 0 := by
  rw [slow, Real.smoothTransition.zero_of_nonpos le_rfl, mul_zero, mul_zero, add_zero]

lemma slow_one (r : ℝ) : slow r 1 = 1 := by
  rw [slow, Real.smoothTransition.one_of_one_le le_rfl, mul_one, mul_one, sub_add_cancel]

lemma rate_pos {r : ℝ} (hr : r ∈ Ioc 0 1) (s : ℝ) : 0 < rate r s :=
  add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hr.2)
    Real.smoothTransition.monotone.deriv_nonneg) hr.1

lemma slow_mono {r : ℝ} (hr : r ∈ Ioc 0 1) : StrictMono (slow r) :=
  fun _ _ h => add_lt_add_of_le_of_lt
    (mul_le_mul_of_nonneg_left (Real.smoothTransition.monotone h.le) (sub_nonneg.mpr hr.2))
    (mul_lt_mul_of_pos_left h hr.1)

/-- Continuity control after a sufficiently small tilt, uniformly at
points with a little room for differentiability. -/
lemma perturb (C : Chart) (k : ℕ) (ε : ℝ) (he : 0 < ε) :
    ∃ r ∈ Ioc 0 1, r ≤ ε ∧
      ∀ z : Param, ‖z‖ * ε ≤ 1 →
        (∀ w ∈ Metric.ball z ε, ContDiffAt ℝ k C.H (shift 0 w)) →
        ContDiffAt ℝ k C.H (shift r z) ∧
        dist (jnorm k C.H (shift r z)) (jnorm k C.H (shift 0 z)) < ε := by
  let P (r : ℝ) (z : Param) :=
    (∀ w ∈ Metric.ball z ε, ContDiffAt ℝ k C.H (shift 0 w)) →
    ContDiffAt ℝ k C.H (shift r z) ∧
    dist (jnorm k C.H (shift r z)) (jnorm k C.H (shift 0 z)) < ε
  have loc (z : Param) : ∀ᶠ u in 𝓝 ((0 : ℝ), z), P u.1 u.2 := by
    by_cases h : ContDiffAt ℝ k C.H (shift 0 z)
    · have t : Tendsto (fun u : ℝ × Param => shift u.1 u.2) (𝓝 (0, z)) (𝓝 (shift 0 z)) :=
        (cd_shift k).continuous.continuousAt
      have t' : Tendsto (fun u : ℝ × Param => shift 0 u.2) (𝓝 (0, z)) (𝓝 (shift 0 z)) :=
        t.comp (tendsto_const_nhds.prodMk_nhds (continuous_snd.tendsto (0, z)))
      have d := (h.continuousAt_jnorm.tendsto.comp t).dist (h.continuousAt_jnorm.tendsto.comp t')
      rw [dist_self] at d
      filter_upwards [t.eventually (h.eventually (by simp)), d.eventually (gt_mem_nhds he)]
        with u hu du using fun _ => ⟨hu, du⟩
    · filter_upwards [continuousAt_snd.eventually (Metric.eventually_nhds_iff.mpr
        ⟨ε, he, fun _ hd => hd⟩)] with u hu using
        fun huv => (h (huv z (Metric.mem_ball'.mpr hu))).elim
  have ev := (isCompact_closedBall 0 (1 / ε)).eventually_forall_of_forall_eventually
    (P := P) fun z _ => loc z
  obtain ⟨r, hr, hr'⟩ := ((ev.filter_mono (nhdsWithin_le_nhds (s := Ioi 0))).and
    (Ioc_mem_nhdsGT (lt_min zero_lt_one he))).exists
  refine ⟨r, ⟨hr'.1, le_trans hr'.2 (min_le_left ..)⟩, le_trans hr'.2 (min_le_right ..),
    fun z hz => hr z ?_⟩
  rwa [Metric.mem_closedBall, dist_zero_right, le_div_iff₀ he]

/-- Small Hamiltonian near a fixed transverse phase point. -/
def Ready (C : Hy Chart) (k : ℕ) (a : Phase) : Prop :=
  ∀ u : Hy Phase, Near (𝓝 a) u → ∀ t : Hy ℝ, Ev (t ∈ Icc 0 1) → Tiny C (k + 2) (t, u)

lemma infinitesimal_of_le {a b : Hy ℝ} (hb : Near (𝓝 0) b)
    (hp : Ev (0 ≤ a)) (h : Ev (a ≤ b)) : Near (𝓝 0) a :=
  near_zero_iff.mpr ((Bound.of_le hp h).trans_strict (near_zero_iff.mp hb))

lemma tilt (C : Hy Chart) (k : ℕ) :
    ∃ r : Hy ℝ, Ev (r ∈ Ioc 0 1) ∧ Near (𝓝 0) r ∧
      ∀ z₀ : Param, Ready C k z₀.2 → ∀ z : Hy Param, Near (𝓝 z₀) z →
        NearJet (k + 2) C.H (fun _ => 0) (shift r z) (shift 0 z₀) := by
  obtain ⟨ε, he⟩ := exists_near (𝓝[>] (0 : ℝ))
  obtain ⟨r, hr⟩ := ev_exists.mp (he.mem_of_within.mono fun h => perturb C (k + 2) ε h)
  have nr : Near (𝓝 0) r := infinitesimal_of_le he.of_within
    (hr.left.mono fun h => h.1.le) hr.right.left
  refine ⟨r, hr.left, nr, fun z₀ ready z nz => ?_⟩
  have hb : Ev (‖z‖ * ε ≤ 1) := by
    have h := nz.norm.mul he.of_within
    rw [mul_zero] at h
    exact h.ev (ge_mem_nhds zero_lt_one)

  have tiny (w : Hy Param) (nw : Near (𝓝 z₀) w) : Tiny C (k + 2) (shift 0 w) :=
    ready _ nw.snd _ (.of_forall (slow_limit _))
  have cd : Ev (∀ w ∈ Metric.ball z ε, ContDiffAt ℝ ((k + 2 : ℕ) : ℕ∞ω) C.H (shift 0 w)) := by
    refine ev_forall.mpr fun w => ev_imp.mpr fun hw => (tiny w (nz.trans_dist ?_)).cd
    exact infinitesimal_of_le he.of_within (.of_forall dist_nonneg)
      (hw.mono fun h => (Metric.mem_ball'.mp h).le)
  have pert : Ev (ContDiffAt ℝ ((k + 2 : ℕ) : ℕ∞ω) C.H (shift r z) ∧
      dist (jnorm (k + 2) C.H (shift r z)) (jnorm (k + 2) C.H (shift 0 z)) < ε) := by
    filter_upwards [hr, hb, cd] with i h b d using h.2.2 z b d
  apply NearJet.of_jnorm
    ((nr.prodMk nz).map_nhds (cd_shift 0).continuous.continuousAt) pert.left
  refine (tiny z nz).near.trans_dist (infinitesimal_of_le he.of_within
    (.of_forall dist_nonneg) (pert.right.mono fun h => ?_))
  exact le_trans (dist_comm ..).le h.le

namespace Chart

variable (C : Chart) (r : ℝ)

/-- Slowed ODE. -/
def field (z : Param) : Phase := rate r z.1 • C.rhs (shift r z)

def flow (z : Param) : Phase := (odeC (C.field r)).flow 0 z.2 z.1

def Lives (z : Param) : Prop := (odeC (C.field r)).Lives 0 z.2 z.1

lemma flow_zero (a : Phase) : C.flow r (0, a) = a :=
  Evolution.flow_self ..

end Chart

lemma field_jet (C : Hy Chart) (k : ℕ) {r : Hy ℝ} (nr : Near (𝓝 0) r)
    (z₀ : Param) (z : Hy Param) (nz : Near (𝓝 z₀) z)
    (h : NearJet (k + 2) C.H (fun _ => 0) (shift r z) (shift 0 z₀)) :
    NearJet k (C.field r) (fun _ => 0) z z₀ := by
  have jf : NearJet k C.rhs (fun _ => 0) (shift r z) (shift 0 z₀) := by
    have d := (h.fderiv_right (show k + 1 ≤ k + 2 by omega)).clm skew
    simpa only [fderiv_fun_const, Pi.zero_apply, map_zero] using! d
  have jr : NearJet k (fun _ => r) (fun _ => 0) z z₀ := .const nr nz
  have js : NearJet k (shift r) (shift 0) z z₀ :=
    (jr.prodMk (.id nz)).post (cd_shift k).contDiffAt
  have jd : NearJet k (fun u => rate r u.1) (fun u => rate 0 u.1) z z₀ :=
    (jr.prodMk (.fst (.id nz))).post (cd_rate k).contDiffAt
  simpa only [smul_zero] using! jd.smul (js.andThen jf)

/-- A good slowing works near every required transverse phase point. -/
structure Motor (C : Hy Chart) (k : ℕ) (r : Hy ℝ) : Prop where
  tilt : Ev (r ∈ Ioc 0 1)
  run : ∀ {z₀ : Param}, Ready C k z₀.2 → ∀ z : Hy Param, Near (𝓝 z₀) z →
    NearJet k (C.flow r) Prod.snd z z₀ ∧ Ev (C.Lives r z)

lemma motor (C : Hy Chart) (k : ℕ) (hk : 1 ≤ k) :
    ∃ r : Hy ℝ, Motor C k r := by
  obtain ⟨r, hr, nr, jt⟩ := tilt C k
  refine ⟨r, hr, ?_⟩
  intro z₀ ready z nz
  let F : Hy (Param → Phase) := C.field r
  let f₀ : Param → Phase := fun _ => 0
  let D : Hy (Set Param) := {p | ContDiffAt ℝ 1 F p}

  have sol (a : Phase) : (odeC f₀).Sol (fun _ => a) univ :=
    fun s _ => ⟨show ContDiffAt ℝ 1 f₀ _ from contDiffAt_const,
      (hasDerivAt_const s a).hasDerivWithinAt⟩
  have stat (s t : ℝ) (a : Phase) : (odeC f₀).flow s a t = a :=
    (odeC_good f₀).eq_of_sol isPreconnected_univ (sol a) trivial trivial
  have lives : (odeC f₀).Lives 0 z₀.2 z₀.1 :=
    (odeC_good f₀).lives_of_sol isPreconnected_univ (sol z₀.2) trivial trivial

  have hf (u : ℝ) : TendsCAt k uf @F f₀ (u, (odeC f₀).flow 0 z₀.2 u) := by
    rw [stat]
    exact TendsCAt.of_nearJet fun v nv => field_jet C k nr _ _ nv (jt (u, z₀.2) ready v nv)
  have hk' : 1 ≤ (k : ℕ∞ω) := by exact_mod_cast hk
  obtain ⟨flow, ok⟩ := (odeC_good f₀).tendsCAt_flowMap (l := uf) (w := @F) (D' := @D)
    lives (Eventually.of_forall fun i => odeC_good (@F i)) hk' (by simp)
    (fun u _ => (hf u).eventually_contDiffAt hk' (by simp)) (fun u _ => hf u)
  let e (w : Param) := ((0 : ℝ), w.2, w.1)
  have je : NearJet k e e z z₀ :=
    (.prodMk (.fixed nz) (.prodMk (.snd (.id nz)) (.fst (.id nz))))
  have j := je.andThen (flow.nearJet je.near)
  have e₀ : (fun w => (odeC f₀).flowMap (e w)) = Prod.snd := funext fun _ => stat ..
  exact ⟨by rw [← e₀]; exact j, je.near.index_pair.ev ok⟩

/-! ### Preservation of the canonical form -/

namespace Chart

variable {C : Chart} {r t : ℝ} {a : Phase}

lemma velY {f : ℝ → Phase} {v : Phase} (h : HasDerivAt f v t) :
    HasDerivAt (fun s => (f s).1) v.1 t :=
  (ContinuousLinearMap.fst ℝ (V 3) (V 3)).hasFDerivAt.comp_hasDerivAt t h

lemma velP {f : ℝ → Phase} {v : Phase} (h : HasDerivAt f v t) :
    HasDerivAt (fun s => (f s).2) v.2 t :=
  (ContinuousLinearMap.snd ℝ (V 3) (V 3)).hasFDerivAt.comp_hasDerivAt t h

/-- Infinitesimal invariance: differentiate Euler's identity at fixed time. -/
lemma field_invariance
    (hr : ∀ᶠ b in 𝓝 a, C.Root (slow r t, b))
    (hd : ContDiffAt ℝ 1 (C.field r) (t, a)) (v : Phase) :
    (C.field r (t, a)).2 ⬝ᵥ v.1 + a.2 ⬝ᵥ (odeDx (C.field r) (t, a) v).1 = 0 := by
  let b (s : ℝ) := a + s • v
  have db : HasDerivAt b v 0 := by
    simpa only [one_smul] using! ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add a
  have e : b 0 = a := by simp [b]
  have df : HasDerivAt (fun s => C.field r (t, b s)) (odeDx (C.field r) (t, a) v) 0 :=
    (hasFDerivAt_odeDx hd).comp_hasDerivAt_of_eq 0 db e.symm
  have ds := (velP db).dotProduct (velY df)
  rw [e] at ds
  have dh := (hr.self_of_nhds.diff.hasFDerivAt.comp_hasDerivAt_of_eq 0
    ((hasDerivAt_const 0 (slow r t)).prodMk db)
    (congrArg (Prod.mk (slow r t)) e.symm)).const_mul (rate r t)
  have eg : (fun s => (b s).2 ⬝ᵥ (C.field r (t, b s)).1) =ᶠ[𝓝 (0 : ℝ)]
      fun s => rate r t * C.H (slow r t, b s) := by
    have nb := db.continuousAt.tendsto
    rw [e] at nb
    filter_upwards [nb.eventually hr] with s hs
    change _ ⬝ᵥ (rate r t • (C.rhs (slow r t, b s)).1) = _
    rw [dotProduct_smul, ← hs.euler]
    rfl
  have q := ds.unique (dh.congr_of_eventuallyEq eg)
  rw [show (0, v) = ((0 : ℝ), v.1, v.2) from rfl, dH, mul_sub] at q
  have q' : v.2 ⬝ᵥ (C.field r (t, a)).1 + a.2 ⬝ᵥ (odeDx (C.field r) (t, a) v).1 =
      v.2 ⬝ᵥ (C.field r (t, a)).1 - v.1 ⬝ᵥ (C.field r (t, a)).2 := by
    rw [q]
    simp only [field, shift, Prod.smul_fst, Prod.smul_snd, dotProduct_smul, smul_eq_mul]
  rw [dotProduct_comm _ v.1]
  linear_combination q'

/-- The phase path, including time. -/
def track (C : Chart) (r : ℝ) (z : Param) : Param := (slow r z.1, C.flow r z)

structure Step (C : Chart) (r : ℝ) (z : Param) : Prop where
  lives : C.Lives r z
  cd : ContDiffAt ℝ 1 (C.flow r) z
  around : ∀ᶠ u in 𝓝 (C.track r z), C.Root u

/-- Route as far as a given time; the parameter stores initial phase. -/
def Route (C : Chart) (r : ℝ) (z : Param) : Prop :=
  ∀ s ∈ uIcc 0 z.1, C.Step r (s, z.2)

variable {z : Param}

lemma Route.step (h : C.Route r z) : C.Step r z := h _ right_mem_uIcc

lemma Route.root (h : C.Route r z) : C.Root (C.track r z) :=
  h.step.around.self_of_nhds

lemma Step.open (h : C.Step r z) : ∀ᶠ w in 𝓝 z, C.Step r w := by
  have th : ContinuousAt (C.track r) z :=
    ((slow_d r z.1).continuousAt.comp continuousAt_fst).prodMk h.cd.continuousAt
  have te : ContinuousAt (fun u : Param => ((0 : ℝ), u.2, u.1)) z :=
    continuousAt_const.prodMk (continuousAt_snd.prodMk continuousAt_fst)
  filter_upwards [th.eventually h.around.eventually_nhds, h.cd.eventually (by simp),
    te.eventually ((odeC_good (C.field r)).isOpen_flowSet.mem_nhds h.lives)]
    with w root cd hw using ⟨hw, cd, root⟩

lemma Route.open (h : C.Route r z) : ∀ᶠ w in 𝓝 z, C.Route r w := by
  have e (w : Param) : C.Route r w ↔ ∀ s ∈ Icc 0 1, C.Step r (s * w.1, w.2) := by
    rw [Route, ← segment_eq_uIcc, segment_eq_image', forall_mem_image]
    simp only [sub_zero, smul_eq_mul, zero_add]
  simp only [e] at h ⊢
  refine isCompact_Icc.eventually_forall_of_forall_eventually fun s hs => ?_
  have t : ContinuousAt (fun p : Param × ℝ => (p.2 * p.1.1, p.1.2)) (z, s) :=
    (continuousAt_snd.mul continuousAt_fst.fst).prodMk continuousAt_fst.snd
  exact t.eventually (h s hs).open

/-- Along the flow, canonical momentum on a variation of initial
data is constant. -/
lemma Step.invariance (h : C.Step r (t, a)) (v : Phase) :
    HasDerivAt (fun s => (C.flow r (s, a)).2 ⬝ᵥ (odeDx (C.flow r) (s, a) v).1) 0 t := by
  have hg := odeC_good (C.field r)
  have hf : ContDiffAt ℝ 1 (C.field r) (t, C.flow r (t, a)) := hg.finish h.lives
  have hr : ∀ᶠ u in 𝓝 (C.flow r (t, a)), C.Root (slow r t, u) :=
    (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually h.around
  have dv := hg.hasDerivAt_stateDeriv_apply h.lives
    (fun _ hu => hg.finish (hg.uIcc_life h.lives hu)) v
  exact ((velP (hg.hasDerivAt h.lives)).dotProduct (velY dv)).congr_deriv
    (field_invariance hr hf _)

lemma Route.invariant (h : C.Route r (t, a)) (v : Phase) :
    (C.flow r (t, a)).2 ⬝ᵥ (odeDx (C.flow r) (t, a) v).1 = a.2 ⬝ᵥ v.1 := by
  have b := (convex_uIcc 0 t).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f' := fun _ => 0)
    (fun s hs => ((h s hs).invariance v).hasDerivWithinAt)
    (fun _ _ => (norm_zero (E := ℝ)).le) left_mem_uIcc right_mem_uIcc
  have i : odeDx (C.flow r) (0, a) = .id ℝ Phase :=
    (odeC (C.field r)).stateDeriv_self 0 a
  rwa [flow_zero, i, ContinuousLinearMap.id_apply, zero_mul, norm_le_zero_iff, sub_eq_zero] at b

lemma Route.dot (h : C.Route r z) :
    fderiv ℝ (C.flow r) z (1, 0) = rate r z.1 • C.rhs (C.track r z) :=
  (h.step.cd.differentiableAt_one.hasFDerivAt.comp_hasDerivAt_of_eq z.1
    ((hasDerivAt_id' z.1).prodMk (hasDerivAt_const z.1 z.2)) rfl).unique
    ((odeC_good _).hasDerivAt h.step.lives)

lemma Route.contact (h : C.Route r z) (s : ℝ) (v : Phase) :
    -C.H (C.track r z) * (rate r z.1 * s) +
        (C.flow r z).2 ⬝ᵥ (fderiv ℝ (C.flow r) z (s, v)).1 =
      z.2.2 ⬝ᵥ v.1 := by
  have e : odeDx (C.flow r) z =
      (fderiv ℝ (C.flow r) z).comp (.inr ℝ _ _) :=
    (hasFDerivAt_odeDx h.step.cd).unique
      (h.step.cd.differentiableAt_one.hasFDerivAt.comp (f := Prod.mk z.1) z.2
        ((hasFDerivAt_const z.1 z.2).prodMk (hasFDerivAt_id z.2)))
  have ev : fderiv ℝ (C.flow r) z (0, v) = odeDx (C.flow r) z v :=
    congrArg (· v) e.symm
  have ee : (C.flow r z).2 ⬝ᵥ (C.rhs (C.track r z)).1 = C.H (C.track r z) :=
    h.root.euler
  have q := Route.invariant (t := z.1) (a := z.2) h v
  change (C.flow r z).2 ⬝ᵥ (odeDx (C.flow r) z v).1 = _ at q
  rw [show (s, v) = s • ((1, 0) : Param) + (0, v) by simp,
    map_add, map_smul, ev, h.dot, Prod.fst_add, Prod.smul_fst, Prod.smul_fst,
    dotProduct_add, q, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, ee]
  ring

end Chart

/-!
## Part 2. The lifted sheet

From a cut in retarded time define the function `potential` on transverse
Cartesian space, with zero level the cut. Its gradient has radial component
one. Launch the Hamilton flow with these initial momenta. The canonical
identity gives nullity of the lifted rulings, even through endpoints.

This part is exact, working with one label on the graph. Estimates in a
separate part ensure the hypotheses here, in particular nonsingularity
of the ray projection. We read off endpoint markers including momenta.
-/

/-! ### Polar coordinates -/

def label (b : ℝ) (v : V 3) : cyl := (rad v - b, sph.toSph v)

lemma y_label (b : ℝ) (v : V 3) : y b (label b v) = v := by
  simpa only [y, label, sub_add_cancel] using! sph.rad_smul_incl_toSph v

lemma rad_y {b : ℝ} {z : cyl} (h : 0 < z.1 + b) : rad (y b z) = z.1 + b := by
  rw [y, rad_smul, abs_of_pos h, rad_eq_one.mpr z.2.2, mul_one]

lemma label_y {b : ℝ} {z : cyl} (h : 0 < z.1 + b) : label b (y b z) = z := by
  rw [label, rad_y h, add_sub_cancel_right, y, sph.toSph_smul h]
  exact Prod.ext rfl (sph.toSph_incl _)

lemma y_ne {b : ℝ} {z : cyl} (h : 0 < z.1 + b) : y b z ≠ 0 :=
  rad_pos_iff.mp ((rad_y h).symm ▸ h)

lemma cdY (k : ℕ∞ω) (b : ℝ) : Cd cyl (flat 3) k (y b) :=
  fun _ => ((cd_fst reg_line).cdAt.add cdAt_const).smul
    ((sph.cd_incl _).comp (cd_snd (sph.reg 2 _))).cdAt

lemma cdLabel {v : V 3} (h : v ≠ 0) (k : ℕ∞ω) (b : ℝ) :
    CdAt (flat 3) cyl k (label b) v :=
  ((cdAt_iff_contDiffAt (flat 3) line).mpr
    ((contDiffAt_rad h).sub contDiffAt_const)).prodMk (sph.cdAt_toSph h)

lemma vel_fst {f : ℝ → cyl} {v : V 3} {t : ℝ} (h : HasVelAt cyl f v t) :
    HasDerivAt (fun s => (f s).1) (v 0) t := by
  have d := hasVelAt_line_iff.mp h.fst
  rw [vprod_symm_fst] at d
  exact d

lemma vel_snd {f : ℝ → cyl} {v : V 3} {t : ℝ} (h : HasVelAt cyl f v t) :
    HasVelAt (sph 2) (fun s => (f s).2) (sp v) t := by
  have e : ((vprod 1 2).symm v).2 = sp v := by
    funext i
    rw [vprod_symm_snd]
    fin_cases i <;> rfl
  exact e ▸ h.snd

lemma jacY (b : ℝ) (z : cyl) (v : V 3) :
    jac cyl (flat 3) (y b) z *ᵥ v =
      (z.1 + b) • (sph.frame z.2 *ᵥ sp v) + v 0 • z.2.1 := by
  obtain ⟨f, rfl, h⟩ := exists_hasVelAt 0 z v
  have dj := hasVelAt_flat_iff.mp
    (((cdY 1 b).cdAt.hasJacAt le_rfl).comp_hasVelAt 0 h)
  have ds := hasVelAt_flat_iff.mp ((sph.hasJacAt_incl _).comp_hasVelAt 0 (vel_snd h))
  exact dj.unique (((vel_fst h).add_const b).smul ds)

lemma jacY_time (b : ℝ) (z : cyl) :
    jac cyl (flat 3) (y b) z *ᵥ Pi.single 0 1 = z.2.1 := by
  rw [jacY, sp_single_zero, Matrix.mulVec_zero, smul_zero, Pi.single_eq_same, one_smul, zero_add]

lemma jacY_inj {b : ℝ} {z : cyl} (h : 0 < z.1 + b) :
    Function.Injective (jac cyl (flat 3) (y b) z).mulVec := by
  have e : label b ∘ y b =ᶠ[𝓝 z] id :=
    ((continuousAt_fst.add continuousAt_const).eventually (lt_mem_nhds h)).mono
      fun _ => label_y
  have q := jac_comp z (cdLabel (y_ne h) 1 b) (cdY 1 b).cdAt
  rw [jac_congr e, jac_id] at q
  intro u v eqn
  rw [← Matrix.one_mulVec u, ← Matrix.one_mulVec v, q, ← Matrix.mulVec_mulVec, eqn,
    Matrix.mulVec_mulVec]

/-! ### Initial phase -/

def potential (b : ℝ) (d : sph 2 → ℝ) (u : V 3) :=
  (label b u).1 - d (label b u).2

def initial (b : ℝ) (d : sph 2 → ℝ) (u : V 3) : Phase :=
  (u, dualV (fderiv ℝ (potential b d) u))

def start (b : ℝ) (d : sph 2 → ℝ) (x : sph 2) := y b (d x, x)

section Start

variable {b : ℝ} {d : sph 2 → ℝ} {z : cyl} {x : sph 2}

lemma d_potential (b : ℝ) (d : sph 2 → ℝ) (u v : V 3) :
    fderiv ℝ (potential b d) u v = (initial b d u).2 ⬝ᵥ v := by
  rw [dotProduct_comm _ v]
  exact (dot_dualV _ _).symm

lemma seam_initial (hp : 0 < z.1 + b)
    (hd : DifferentiableAt ℝ (potential b d) (y b z))
    (hs : CdAt (sph 2) line 1 d z.2) (v : V 3) :
    (initial b d (y b z)).2 ⬝ᵥ (jac cyl (flat 3) (y b) z *ᵥ v) =
      v 0 - (jac (sph 2) line d z.2 *ᵥ sp v) 0 := by
  obtain ⟨f, rfl, h⟩ := exists_hasVelAt 0 z v
  have dj := hasVelAt_flat_iff.mp
    (((cdY 1 b).cdAt.hasJacAt le_rfl).comp_hasVelAt 0 h)
  have ds := hasVelAt_line_iff.mp
    ((hs.hasJacAt le_rfl).comp_hasVelAt 0 (vel_snd h))
  rw [← d_potential]
  apply (hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 dj rfl).unique
  apply ((vel_fst h).sub ds).congr_of_eventuallyEq
  filter_upwards [(h.continuousAt.fst.add continuousAt_const).eventually
    (lt_mem_nhds hp)] with t ht
  change potential b d (y b (f t)) = _
  rw [potential, label_y ht]
  rfl

lemma radial_initial (hp : 0 < d x + b)
    (hd : DifferentiableAt ℝ (potential b d) (start b d x))
    (hs : CdAt (sph 2) line 1 d x) :
    (initial b d (start b d x)).2 ⬝ᵥ x.1 = 1 := by
  have q := seam_initial (z := (d x, x)) hp hd hs (Pi.single 0 1)
  rwa [jacY_time, Pi.single_eq_same, sp_single_zero, Matrix.mulVec_zero, Pi.zero_apply,
    sub_zero] at q

lemma cdStart {k : ℕ∞ω} (b : ℝ) (hd : CdAt (sph 2) line k d x) :
    CdAt (sph 2) (flat 3) k (start b d) x :=
  (cdY k b).cdAt.comp x (hd.prodMk (sph.reg 2 k x))

lemma start_initial (hp : 0 < d x + b)
    (hd : DifferentiableAt ℝ (potential b d) (start b d x))
    (hs : CdAt (sph 2) line 1 d x) (v : V 2) :
    (initial b d (start b d x)).2 ⬝ᵥ
      (jac (sph 2) (flat 3) (start b d) x *ᵥ v) = 0 := by
  obtain ⟨f, rfl, h⟩ := exists_hasVelAt 0 x v
  have dj := hasVelAt_flat_iff.mp (((cdStart b hs).hasJacAt le_rfl).comp_hasVelAt 0 h)
  rw [← d_potential]
  apply (hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 dj rfl).unique
  apply (hasDerivAt_const 0 (0 : ℝ)).congr_of_eventuallyEq
  filter_upwards [h.continuousAt.eventually
    ((hs.continuousAt.add continuousAt_const).eventually (lt_mem_nhds hp))] with t ht
  change potential b d (start b d (f t)) = 0
  rw [potential, start, label_y (z := (d (f t), f t)) ht, sub_self]

lemma jacStart_inj (hp : 0 < d x + b) (hs : CdAt (sph 2) line 1 d x) :
    Function.Injective (jac (sph 2) (flat 3) (start b d) x).mulVec := by
  let l (u : V 3) := (label b u).2
  have e : l ∘ start b d =ᶠ[𝓝 x] id := by
    filter_upwards [(hs.continuousAt.add continuousAt_const).eventually (lt_mem_nhds hp)]
      with w hw using congrArg Prod.snd (label_y (z := (d w, w)) hw)
  have ne : start b d x ≠ 0 := y_ne hp
  have hl : CdAt (flat 3) (sph 2) 1 l (start b d x) := (cdLabel ne 1 b).snd
  have q := jac_comp x hl (cdStart b hs)
  rw [jac_congr e, jac_id] at q
  intro u v eqn
  rw [← Matrix.one_mulVec u, ← Matrix.one_mulVec v, q, ← Matrix.mulVec_mulVec, eqn,
    Matrix.mulVec_mulVec]

end Start

/-- Data used to launch a sheet. -/
structure Job where
  C : Chart
  r : ℝ
  b : ℝ
  d : sph 2 → ℝ

namespace Job

variable (J : Job)

/-- Starting transverse point. -/
def u (x : sph 2) := start J.b J.d x

def launch (q : cyl) : Param := (q.1, initial J.b J.d (J.u q.2))

def orbit (q : cyl) := J.C.track J.r (J.launch q)

def time (q : cyl) := slow J.r q.1
def Y (q : cyl) := (J.orbit q).2.1
def P (q : cyl) := (J.orbit q).2.2

def here (q : cyl) : V 4 := tx (J.time q) (J.Y q)

/-- Sheet in spacetime. -/
def F (q : cyl) : flat 4 := J.C.Φ (J.here q)

def tag (q : cyl) := label J.b (J.Y q)

/-- Regularity for tracking this launch, as a germ. -/
structure Regular (k : ℕ) (q : cyl) : Prop where
  k1 : 1 ≤ k
  pos : 0 < J.d q.2 + J.b
  cut : CdAt (sph 2) line k J.d q.2
  pot : ContDiffAt ℝ 1 (potential J.b J.d) (J.u q.2)
  init : ContDiffAt ℝ k (initial J.b J.d) (J.u q.2)
  route : J.C.Route J.r (J.launch q)
  flow : ContDiffAt ℝ k (J.C.flow J.r) (J.launch q)
  chart : ContDiffAt ℝ k J.C.Φ (J.here q)

variable {J} {k : ℕ} {q : cyl}

namespace Regular

variable (h : J.Regular k q)
include h

lemma low : 1 ≤ (k : ℕ∞ω) := by exact_mod_cast h.k1

lemma cdU : CdAt (sph 2) (flat 3) k J.u q.2 := cdStart _ h.cut

lemma cdLaunch :
    CdAt cyl (line ×ᵐ flat 3 ×ᵐ flat 3) k J.launch q :=
  (cd_fst reg_line).cdAt.prodMk
    (((cdAt_iff_contDiffAt (flat 3) (flat 3 ×ᵐ flat 3)).mpr h.init).comp q
      (h.cdU.comp q (cd_snd (sph.reg 2 _)).cdAt))

lemma cdHere : CdAt cyl (flat 4) k J.here q := by
  have ts := ((cdAt_iff_contDiffAt (line ×ᵐ line) line).mpr
    ((cd_slow k).contDiffAt (x := (J.r, q.1)))).comp q
    (cdAt_const.prodMk (cd_fst reg_line).cdAt)
  exact cdAt_tx ts ((((cdAt_iff_contDiffAt (line ×ᵐ flat 3 ×ᵐ flat 3)
    (flat 3 ×ᵐ flat 3)).mpr h.flow).comp q h.cdLaunch).fst)

lemma cd : CdAt cyl (flat 4) k J.F q :=
  ((cdAt_iff_contDiffAt (flat 4) (flat 4)).mpr h.chart).comp q h.cdHere

lemma germ : ∀ᶠ q' in 𝓝 q, J.Regular k q' := by
  have t : Tendsto (fun q' : cyl => J.u q'.2) (𝓝 q) (𝓝 (J.u q.2)) :=
    h.cdU.continuousAt.tendsto.comp continuousAt_snd
  have s : ∀ᶠ x in 𝓝 q.2, 0 < J.d x + J.b ∧ CdAt (sph 2) line k J.d x :=
    ((h.cut.continuousAt.add continuousAt_const).eventually (lt_mem_nhds h.pos)).and
      (h.cut.eventually (sph.reg 2 _) reg_line (by simp))
  filter_upwards [(continuous_snd.tendsto q).eventually s,
    t.eventually (h.pot.eventually (by simp)), t.eventually (h.init.eventually (by simp)),
    h.cdLaunch.continuousAt.tendsto.eventually (h.route.open.and (h.flow.eventually (by simp))),
    h.cdHere.continuousAt.tendsto.eventually (h.chart.eventually (by simp))]
    with q' hc hp hi hr hφ using ⟨h.k1, hc.1, hc.2, hp, hi, hr.1, hr.2, hφ⟩

end Regular

def du (J : Job) (q : cyl) (v : V 3) :=
  jac (sph 2) (flat 3) J.u q.2 *ᵥ sp v

def varia (J : Job) (q : cyl) (s : ℝ) (w : V 3) :=
  (fderiv ℝ (J.C.flow J.r) (J.launch q)
    (s, fderiv ℝ (initial J.b J.d) (J.u q.2) w)).1

def jacΦ (J : Job) (q : cyl) := jac (flat 4) (flat 4) J.C.Φ (J.here q)

namespace Regular

variable (h : J.Regular k q)
include h

lemma jacF (v : V 3) :
    jac cyl (flat 4) J.F q *ᵥ v =
      J.jacΦ q *ᵥ tx (rate J.r q.1 * v 0) (J.varia q (v 0) (J.du q v)) := by
  have cdφ := (cdAt_iff_contDiffAt (flat 4) (flat 4)).mpr (h.chart.of_le h.low)
  change jac cyl (flat 4) (J.C.Φ ∘ J.here) q *ᵥ v = _
  rw [jac_comp q cdφ (h.cdHere.of_le h.low), ← Matrix.mulVec_mulVec]
  refine congrArg (J.jacΦ q *ᵥ ·) ?_
  obtain ⟨f, rfl, df⟩ := exists_hasVelAt 0 q v
  apply (hasVelAt_flat_iff.mp ((h.cdHere.hasJacAt h.low).comp_hasVelAt 0 df)).unique
  have du := hasVelAt_flat_iff.mp ((h.cdU.hasJacAt h.low).comp_hasVelAt 0 (vel_snd df))
  have di := (h.init.of_le h.low).differentiableAt_one.hasFDerivAt.comp_hasDerivAt_of_eq 0 du rfl
  have dY := Chart.velY
    ((h.flow.of_le h.low).differentiableAt_one.hasFDerivAt.comp_hasDerivAt_of_eq 0
      ((vel_fst df).prodMk di) rfl)
  exact ((slow_d _ _).comp 0 (vel_fst df)).tx dY

lemma dotF :
    dot J.F q = J.jacΦ q *ᵥ
      (rate J.r q.1 • tx 1 (J.C.rhs (J.orbit q)).1) := by
  rw [dot, h.jacF, du, sp_single_zero, Matrix.mulVec_zero, Pi.single_eq_same, varia, map_zero,
    h.route.dot, Prod.smul_fst, ← tx_smul]
  rfl

lemma pair (s : ℝ) (v : V 3) :
    bil (J.C.W.h.mat (J.F q)) (dot J.F q) (J.jacΦ q *ᵥ tx s v) =
      rate J.r q.1 * (-(J.C.speed (J.orbit q))⁻¹ *
        (-J.C.H (J.orbit q) * s + J.P q ⬝ᵥ v)) := by
  rw [h.dotF, ← bil_pull, bil_smul_left]
  exact congrArg _ (h.route.root.pair s v)

lemma null (v : V 3) :
    bil (J.C.W.h.mat (J.F q)) (dot J.F q) (jac cyl (flat 4) J.F q *ᵥ v) = 0 := by
  let w := fderiv ℝ (initial J.b J.d) (J.u q.2) (J.du q v)
  have e : w.1 = J.du q v := by
    have q' := (h.init.of_le h.low).differentiableAt_one.hasFDerivAt.fst.unique
      (hasFDerivAt_id (J.u q.2))
    exact congrArg (fun L => L (J.du q v)) q'
  rw [h.jacF, h.pair]
  have c : -J.C.H (J.orbit q) * (rate J.r q.1 * v 0) +
      J.P q ⬝ᵥ J.varia q (v 0) (J.du q v) = 0 := by
    refine (h.route.contact (v 0) w).trans ?_
    rw [e]
    exact start_initial h.pos h.pot.differentiableAt_one (h.cut.of_le h.low) _
  rw [c, mul_zero, mul_zero]

end Regular

/-! ### One launch -/

/-- Snapshot hypotheses on a single ruling. -/
structure Snap (J : Job) (k : ℕ) (q : cyl) : Prop where
  reg : J.Regular k q
  span : ∀ᶠ z in 𝓝 (J.tag q), J.C.Span k J.b z
  ne : J.Y q ≠ 0
  sign : 0 < J.P q ⬝ᵥ (J.tag q).2.1
  rank : ∀ w, J.varia q 0 w = 0 → w = 0

structure Run (J : Job) (k : ℕ) (x : sph 2) : Prop where
  low : 2 ≤ k
  tilt : J.r ∈ Ioc 0 1
  around : ∃ j, J.C.W.Around j J.C.K
  snap : ∀ s ∈ Icc 0 1, J.Snap k (s, x)

lemma y_tag (J : Job) (q : cyl) : y J.b (J.tag q) = J.Y q :=
  y_label ..

lemma tag_pos (h : J.Y q ≠ 0) : 0 < (J.tag q).1 + J.b :=
  (rad_pos_iff.mpr h).trans_eq (sub_add_cancel ..).symm

variable {x : sph 2} {s : ℝ}

lemma Y_zero (J : Job) (x : sph 2) : J.Y (0, x) = J.u x :=
  congrArg Prod.fst (J.C.flow_zero _ _)

lemma P_zero (J : Job) (x : sph 2) :
    J.P (0, x) = (initial J.b J.d (J.u x)).2 :=
  congrArg Prod.snd (J.C.flow_zero _ _)

namespace Run

variable (h : J.Run k x)
include h

lemma time_mem (hs : s ∈ Icc 0 1) : J.time (s, x) ∈ Icc 0 1 :=
  ⟨(slow_zero J.r).ge.trans ((slow_mono h.tilt).monotone hs.1),
    ((slow_mono h.tilt).monotone hs.2).trans (slow_one J.r).le⟩

lemma left : J.Snap k (0, x) := h.snap _ (left_mem_Icc.mpr zero_le_one)

lemma right : J.Snap k (1, x) := h.snap _ (right_mem_Icc.mpr zero_le_one)

lemma tag_zero : J.tag (0, x) = (J.d x, x) := by
  rw [tag, Y_zero]
  exact label_y h.left.reg.pos

lemma mem (hs : s ∈ Icc 0 1) : J.F (s, x) ∈ J.C.K := by
  have m := (h.snap s hs).span.self_of_nhds.mem _ (h.time_mem hs)
  rwa [y_tag] at m

lemma phys (hs : s ∈ Ico 0 1) : 0 < J.C.W.Ω (J.F (s, x)) := by
  have hl := Ico_subset_Icc_self hs
  have m := (h.snap s hl).span.self_of_nhds.phys _
    ⟨(h.time_mem hl).1, (slow_mono h.tilt hs.2).trans_eq (slow_one _)⟩
  rwa [y_tag] at m

lemma det (hs : s ∈ Icc 0 1) : (J.jacΦ (s, x)).det ≠ 0 := by
  have m := (h.snap s hs).span.self_of_nhds.det _ (h.time_mem hs)
  rwa [y_tag] at m

lemma immersion (hs : s ∈ Icc 0 1) :
    Function.Injective (jac cyl (flat 4) J.F (s, x)).mulVec := by
  have hi : Function.Injective (J.jacΦ (s, x)).mulVec :=
    Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr
      (isUnit_iff_ne_zero.mpr (h.det hs)))
  have m := h.snap _ hs
  suffices ∀ v, jac cyl (flat 4) J.F (s, x) *ᵥ v = 0 → v = 0 from
    fun _ _ e => sub_eq_zero.mp (this _ (by rw [Matrix.mulVec_sub]; exact sub_eq_zero.mpr e))
  intro v e
  rw [m.reg.jacF] at e
  have et := hi (e.trans (Matrix.mulVec_zero _).symm)
  have ez : rate J.r s * v 0 = 0 := congrFun et 0
  have e0 := (mul_eq_zero.mp ez).resolve_left (rate_pos h.tilt _).ne'
  rw [e0] at et
  have ed : J.du (s, x) v = 0 := m.rank _ (by
    simpa only [sp_tx, sp_zero] using congrArg (sp (n := 3)) et)
  have ev : sp v = 0 :=
    jacStart_inj m.reg.pos (m.reg.cut.of_le m.reg.low) (ed.trans (Matrix.mulVec_zero _).symm)
  rw [← tx_sp v, ev, e0, tx_zero_zero]

lemma zero_temp : J.C.temporal (J.here (0, x)) := by
  have t := h.left.span.self_of_nhds.forward
  rwa [here, time, slow_zero, ← y_tag]

end Run
end Job

lemma Chart.local_cone {C : Chart} {p : V 4} (ha : ∃ j, C.W.Around j C.K)
    (hp : p ∈ C.K) :
    (C.W.h.cone p).Good ∧ ContinuousAt C.W.h.cone p ∧
      ∀ᶠ u in 𝓝 p, (C.W.h.cone u).Good := by
  obtain ⟨_, _, hU, hs⟩ := ha
  obtain ⟨_, hs', h⟩ := hU.regularNear
  have m := hs' (hs hp)
  have n := h.isOpen.mem_nhds m
  exact ⟨h.good p m, (Lor.goodOn_flat.mp h.toGoodOn).2.continuousAt n,
    eventually_of_mem n (fun u => h.good u)⟩

namespace Job
namespace Run

variable {J : Job} {k : ℕ} {x : sph 2} (h : J.Run k x) {s : ℝ}
include h

lemma good (hs : s ∈ Icc 0 1) :
    (J.C.g.cone (J.here (s, x))).Good :=
  (Chart.local_cone h.around (h.mem hs)).1.pull (h.det hs)

lemma initial_future : J.C.W.h.causal (J.F (0, x)) (dot J.F (0, x)) := by
  have hs := left_mem_Icc.mpr (show (0 : ℝ) ≤ 1 from zero_le_one)
  rw [h.left.reg.dotF]
  apply (Cone.pull_causal _ (h.det hs)).mp
  apply ((h.good hs).causal_iff_temporal h.zero_temp).mpr
  constructor
  · have e : bil (J.C.W.h.mat (J.F (0, x))) (dot J.F (0, x)) (dot J.F (0, x)) = 0 :=
      h.left.reg.null _
    rw [h.left.reg.dotF, ← bil_pull] at e
    exact e.le
  · rw [dotProduct_smul, tx_dot, zero_dotProduct, add_zero, mul_one, smul_eq_mul, mul_one]
    exact (rate_pos h.tilt _).le

lemma continuous_dot :
    ContinuousOn (fun s => dot J.F (s, x)) (Icc 0 1) := by
  let g (s : ℝ) : V 4 := J.F (s, x)
  have ht (s) (hs : s ∈ Icc 0 1) := (h.snap s hs).reg.cd.of_le (h.snap s hs).reg.low
  have cd (s) (hs : s ∈ Icc 0 1) : ContDiffAt ℝ 1 g s :=
    (cdAt_iff_contDiffAt line (flat 4)).mp ((ht s hs).comp
      (M := line) (N := cyl) (f := fun t => (t, x)) s
      ((reg_line s).prodMk cdAt_const))
  have cv : ContinuousOn (deriv g) (Icc 0 1) :=
    fun s hs => (((cd s hs).continuousAt_fderiv one_ne_zero).clm_apply
      (continuousAt_const (y := 1))).continuousWithinAt
  apply cv.congr
  intro s hs
  have v : HasVelAt cyl (fun t => (t, x)) (Pi.single 0 1) s := by
    have eq : (vprod 1 2) (1, 0) = Pi.single 0 1 := by
      funext i
      fin_cases i <;> rfl
    rw [← eq]
    exact (hasVelAt_line_iff.mpr (hasDerivAt_id' _)).prodMk hasVelAt_const
  exact (hasVelAt_flat_iff.mp (((ht s hs).hasJacAt le_rfl).comp_hasVelAt s v)).deriv.symm

lemma future (hs : s ∈ Icc 0 1) : J.C.W.h.causal (J.F (s, x)) (dot J.F (s, x)) := by
  let f (t : ℝ) := (J.C.W.h.cone (J.F (t, x)), dot J.F (t, x))
  have hf : ContinuousOn f (Icc 0 1) :=
    fun t ht => ((Chart.local_cone h.around (h.mem ht)).2.1.comp (f := fun t => J.F (t, x))
      ((h.snap _ ht).reg.cd.continuousAt.comp (f := fun t => (t, x))
        (continuousAt_id.prodMk continuousAt_const))).continuousWithinAt.prodMk
          (h.continuous_dot t ht)
  rcases (Chart.local_cone h.around (h.mem hs)).1.causal_or_neg
    (v := dot J.F (s, x)) ((h.snap s hs).reg.null (Pi.single 0 1)).le with g | g
  · exact g
  have split := isPreconnected_closed_iff.mp (isPreconnected_Icc.image _ hf) _ _
    Cone.isClosed_causal
    (Cone.isClosed_causal.preimage (continuous_fst.prodMk continuous_snd.neg))
  have union (t) (ht : t ∈ Icc 0 1) :=
    (Chart.local_cone h.around (h.mem ht)).1.causal_or_neg
      (v := dot J.F (t, x)) ((h.snap t ht).reg.null (Pi.single 0 1)).le
  obtain ⟨_, ⟨t, ht, rfl⟩, p, n⟩ := split (image_subset_iff.mpr union)
    ⟨f 0, mem_image_of_mem _ (left_mem_Icc.mpr zero_le_one), h.initial_future⟩
    ⟨f s, mem_image_of_mem _ hs, g⟩
  have e := h.immersion ht (((Chart.local_cone h.around (h.mem ht)).1.eq_zero
    (v := dot J.F (t, x)) p n).trans (Matrix.mulVec_zero _).symm)
  simpa using congrFun e 0

end Run

def tangent (J : Job) (q : cyl) : Tangent (flat 4) :=
  ⟨J.F q, dot J.F q⟩

variable {J : Job} {k : ℕ} {x : sph 2}

lemma Run.link [Ray.API] (h : J.Run k x) :
    Link J.C.W J.C.K (J.tangent (0, x)) (J.tangent (1, x)) := by
  obtain ⟨j, hj⟩ := h.around
  apply Link.of_sheet hj J.F x (fun _ => h.mem) (fun _ => h.phys) _
    (fun _ => h.immersion) (fun t ht => (h.snap t ht).reg.null) _ h.initial_future
  · exact fun t ht => (h.snap t ht).reg.cd.of_le (by exact_mod_cast h.low)
  · exact fun t ht => ((h.snap t (Ioo_subset_Icc_self ht)).reg.germ.mono fun _ g => g.null)

lemma sheet (h : ∀ x, J.Run k x) : Sheet J.C.W J.C.K k J.F where
  maps := fun q => (h q.2).mem
  phys := fun q => (h q.2).phys
  cd := fun q ht => ((h q.2).snap q.1 ht).reg.cd
  immersion := fun q => (h q.2).immersion
  ruled := fun q ht => ⟨(h q.2).future ht, ((h q.2).snap q.1 ht).reg.null⟩
  germ := fun q ht _ => (((h q.2).snap q.1 ht).reg.germ.mono fun _ g => g.null)

/-! ### Seams -/

/-- Momentum and position on a chart seam. -/
structure Port (J : Job) (q : cyl) (e : cyl → flat 4) : Prop where
  eqn : J.F q = e (J.tag q)
  space : Space J.C.W e (J.tag q)
  mom : ∃ c : ℝ, 0 < c ∧ ∀ v : V 3,
    bil (J.C.W.h.mat (J.F q)) (dot J.F q)
      (jac cyl (flat 4) e (J.tag q) *ᵥ v) =
        -(c * (J.P q ⬝ᵥ (jac cyl (flat 3) (y J.b) (J.tag q) *ᵥ v)))
  sign : 0 < J.P q ⬝ᵥ (J.tag q).2.1

variable {q : cyl} {e : cyl → flat 4}

lemma Port.neg (p : J.Port q e) :
    bil (J.C.W.h.mat (J.F q)) (dot J.F q) (dot e (J.tag q)) < 0 := by
  obtain ⟨_, hc, eq⟩ := p.mom
  change bil _ (dot J.F q) (jac cyl (flat 4) e (J.tag q) *ᵥ Pi.single 0 1) < 0
  rw [eq, jacY_time]
  exact neg_neg_of_pos (mul_pos hc p.sign)

lemma Port.latch (p : J.Port q e) (m : V 3) (b : ℝ) (hb : 0 < b)
    (hm : ∀ v, J.P q ⬝ᵥ (jac cyl (flat 3) (y J.b) (J.tag q) *ᵥ v) =
      b * (tx 1 m ⬝ᵥ (jac cyl (flat 4) cylMap (J.tag q) *ᵥ v))) :
    Latch J.C.W e (J.tag q, m) (J.tangent q) := by
  obtain ⟨c, hc, eq⟩ := p.mom
  refine ⟨p.space, p.eqn, c * b, mul_pos hc hb, fun v => (eq v).trans ?_⟩
  rw [hm, ← mul_assoc]

/-- Through seam at the endpoint of this ruling. -/
def through (J : Job) (x : sph 2) : Prop :=
  J.C.temporal (tx 1 (J.Y (1, x))) ∧ 0 < J.C.W.Ω (J.C.β (J.tag (1, x)))

def face (J : Job) (x : sph 2) : Prop := J.C.W.Ω (J.C.β (J.tag (1, x))) = 0

namespace Run

variable (h : J.Run k x)
include h

lemma port {s : ℝ} (hs : s ∈ Icc 0 1)
    (he : e =ᶠ[𝓝 (J.tag (s, x))] fun z => J.C.Φ (tx (J.time (s, x)) (y J.b z)))
    (ht : J.C.temporal (J.here (s, x))) (hp : 0 < J.C.W.Ω (J.F (s, x))) :
    J.Port (s, x) e := by
  let q : cyl := (s, x)
  let z := J.tag q
  have m := h.snap _ hs
  let f (w : cyl) := tx (J.time q) (y J.b w)
  have eq : f z = J.here q := by rw [here, ← y_tag]
  have ee : e z = J.F q := he.eq_of_nhds.trans (congrArg J.C.Φ eq)
  have cdφ : CdAt (flat 4) (flat 4) 1 J.C.Φ (f z) := by
    rw [eq]
    exact (cdAt_iff_contDiffAt (flat 4) (flat 4)).mpr (m.reg.chart.of_le m.reg.low)
  have cf : CdAt cyl (flat 4) 1 f z := cdAt_tx cdAt_const (cdY 1 J.b).cdAt
  change e =ᶠ[𝓝 z] J.C.Φ ∘ f at he
  have je (v) : jac cyl (flat 4) e z *ᵥ v =
      J.jacΦ q *ᵥ tx 0 (jac cyl (flat 3) (y J.b) z *ᵥ v) := by
    rw [jac_congr he, jac_comp z cdφ cf, eq, ← Matrix.mulVec_mulVec,
      jac_tx_mulVec cdAt_const (cdY 1 J.b).cdAt, jac_const, Matrix.zero_mulVec]
    rfl
  have mom : ∃ c : ℝ, 0 < c ∧ ∀ v : V 3,
      bil (J.C.W.h.mat (J.F q)) (dot J.F q) (jac cyl (flat 4) e z *ᵥ v) =
        -(c * (J.P q ⬝ᵥ (jac cyl (flat 3) (y J.b) z *ᵥ v))) := by
    refine ⟨_, mul_pos (rate_pos h.tilt s) (inv_pos.mpr m.reg.route.root.pos), fun v => ?_⟩
    rw [je, m.reg.pair, mul_zero, zero_add, neg_mul, mul_neg, ← mul_assoc]
    rfl
  refine ⟨ee.symm, ⟨(cdφ.comp z cf).congr_of_eventuallyEq he, ?_, ee.symm ▸ hp⟩, mom, m.sign⟩
  change (pull (J.C.W.h.mat (e z)) (jac cyl (flat 4) e z)).PosDef
  rw [ee, posDef_iff_bil]
  have hg := (Chart.local_cone h.around (h.mem hs)).1
  refine ⟨hg.isSymm.pull _, fun v hv => ?_⟩
  rw [bil_pull, je, ← bil_pull]
  apply (h.good hs).temporal_spacelikeKer ht
  · rw [tx_dot, mul_zero, zero_dotProduct, zero_add]
  · intro e0
    apply mulVec_ne_zero (jacY_inj (tag_pos m.ne)) hv
    simpa only [sp_tx, sp_zero] using congrArg (sp (n := 3)) e0

lemma leftPort : J.Port (0, x) J.C.α := by
  apply h.port (left_mem_Icc.mpr zero_le_one) _ h.zero_temp
    (h.phys (left_mem_Ico.mpr zero_lt_one))
  simp only [time, slow_zero]
  exact h.left.span.mono fun _ g => g.start

lemma finish : J.F (1, x) = J.C.β (J.tag (1, x)) := by
  rw [h.right.span.self_of_nhds.finish, y_tag, F, here, time, slow_one]

lemma rightPort (he : J.through x) : J.Port (1, x) J.C.β := by
  apply h.port (right_mem_Icc.mpr zero_le_one)
  · simp only [time, slow_one]
    exact h.right.span.mono fun _ g => g.finish
  · simpa only [here, time, slow_one] using he.1
  · rw [h.finish]
    exact he.2

end Run

/-! ### Arrival on the face -/

lemma strict {A : Mat 1 4} {B : Mat 4 4} (ha : A ≠ 0) (hb : B.det ≠ 0)
    (h : ∀ v : V 4, 0 < v 0 → (A *ᵥ (B *ᵥ v)) 0 ≤ 0)
    (v : V 4) (hv : 0 < v 0) : (A *ᵥ (B *ᵥ v)) 0 < 0 := by
  apply lt_of_le_of_ne (h v hv)
  intro e
  have le (u) : (A *ᵥ u) 0 ≤ 0 := by
    obtain ⟨w, rfl⟩ := (Matrix.mulVec_surjective_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det B).mpr (isUnit_iff_ne_zero.mpr hb))) u
    let s := w 0 / v 0 - 1
    have hv' : 0 < (w - s • v) 0 := by
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, s]
      rwa [sub_mul, div_mul_cancel₀ _ hv.ne', one_mul, sub_sub_cancel]
    have hw := h _ hv'
    simpa only [Matrix.mulVec_sub, Matrix.mulVec_smul, Pi.sub_apply, Pi.smul_apply,
      e, smul_zero, sub_zero] using hw
  apply ha
  ext i j
  rw [Subsingleton.elim i 0]
  let u : V 4 := Pi.single j 1
  have eq : (A *ᵥ u) 0 = 0 :=
    le_antisymm (le u) (by simpa [Matrix.mulVec_neg] using le (-u))
  rw [Matrix.mulVec_single_one] at eq
  exact eq

lemma sign {f : V 4 → ℝ} {p : V 4} (hf : CdAt (flat 4) line 1 f p)
    (hp : f p = 0) (hs : ∀ᶠ u in 𝓝 p, u 0 < p 0 → 0 < f u)
    (v : V 4) (hv : 0 < v 0) :
    (jac (flat 4) line f p *ᵥ v) 0 ≤ 0 := by
  let g (s : ℝ) := p + s • v
  have e : g 0 = p := by simp [g]
  have d : HasDerivAt g v 0 := by
    simpa only [one_smul] using! ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add p
  have dh := (((cdAt_iff_contDiffAt (flat 4) line).mp hf).differentiableAt_one.hasFDerivAt
    |>.comp_hasDerivAt_of_eq 0 d e.symm)
  have t : Tendsto g (𝓝[<] 0) (𝓝 p) := e ▸ d.continuousAt.continuousWithinAt
  rw [jac_mulVec]
  apply le_of_tendsto dh.tendsto_slope_zero_left
  filter_upwards [t.eventually hs, self_mem_nhdsWithin] with s hs h0
  have sl : g s 0 < p 0 := add_lt_of_neg_right _ (mul_neg_of_neg_of_pos h0 hv)
  simp only [Function.comp_apply, zero_add, e, hp, sub_zero]
  exact (mul_neg_of_neg_of_pos (inv_neg''.mpr h0) (hs sl)).le

lemma Run.normal (h : J.Run k x) (hf : J.face x) :
    J.C.W.Ω (J.F (1, x)) = 0 ∧
    (jac (flat 4) line J.C.W.Ω (J.F (1, x)) *ᵥ dot J.F (1, x)) 0 < 0 := by
  let p := J.here (1, x)
  have pt : p 0 = 1 := by unfold p; rw [here, time, slow_one, tx_zero]
  have close : Tendsto (fun v => label J.b (sp v)) (𝓝 p) (𝓝 (J.tag (1, x))) := by
    have e : sp p = J.Y (1, x) := sp_tx ..
    have t := continuous_sp.tendsto p
    rw [e] at t
    exact (cdLabel h.right.ne 1 J.b).continuousAt.tendsto.comp t
  have hs : ∀ᶠ v in 𝓝 p, v 0 < p 0 → 0 < J.C.W.Ω (J.C.Φ v) := by
    filter_upwards [close.eventually h.right.span, ((continuous_apply 0).tendsto p).eventually
      (le_mem_nhds (pt.symm ▸ zero_lt_one))] with v hv vp
    intro hl
    have g := hv.phys (v 0) ⟨vp, hl.trans_eq pt⟩
    rwa [y_label, tx_sp] at g
  have e : J.C.W.Ω (J.F (1, x)) = 0 := h.finish.symm ▸ hf
  refine ⟨e, ?_⟩
  have endpt : (1 : ℝ) ∈ Icc 0 1 := right_mem_Icc.mpr zero_le_one
  obtain ⟨j, U, hU, m⟩ := h.around
  have hw := m (h.mem endpt)
  rw [h.right.reg.dotF]
  apply strict (hU.transverse _ ⟨hw, e⟩) (h.det endpt)
  · have ca : CdAt (flat 4) line 1 J.C.W.Ω (J.C.Φ p) :=
      (hU.cdNear.cdAt hw).of_le ((by decide : (1 : ℕ∞ω) ≤ 2).trans hU.low)
    have cb : CdAt (flat 4) (flat 4) 1 J.C.Φ p :=
      (cdAt_iff_contDiffAt (flat 4) (flat 4)).mpr (h.right.reg.chart.of_le h.right.reg.low)
    intro v hv
    have g := sign (ca.comp (M := flat 4) p cb) e hs v hv
    rw [jac_comp (M := flat 4) p ca cb, ← Matrix.mulVec_mulVec] at g
    exact g
  · rw [Pi.smul_apply, tx_zero, smul_eq_mul, mul_one]
    exact rate_pos h.tilt _

end Job

/-! ### Reading stamps -/

/-- Convert transverse momentum to a representative angular momentum.
We fix the ambiguity by asking for the same radial component as
the given input vector (using the current angle). -/
def angular (b : ℝ) (p : V 3) (z : cyl) (P : V 3) :=
  ((z.1 + b) / (P ⬝ᵥ z.2.1)) • P +
  (p ⬝ᵥ z.2.1 - (z.1 + b)) • z.2.1

lemma Job.Port.latchAngular {J : Job} {q : cyl} {e : cyl → flat 4}
    (h : J.Port q e) (p : V 3) :
    Latch J.C.W e
      (J.tag q, angular J.b p (J.tag q) (J.P q)) (J.tangent q) := by
  refine h.latch _ _ h.sign fun v => ?_
  rw [jacY, jac_cylMap, tx_dot, angular, add_dotProduct, smul_dotProduct,
    smul_dotProduct, show (J.tag q).2.1 ⬝ᵥ _ = _ from sph.dot_frame _ _, smul_zero,
    add_zero, smul_eq_mul, one_mul, dotProduct_add, dotProduct_smul, dotProduct_smul,
    smul_eq_mul, smul_eq_mul]
  linear_combination
    -(J.P q ⬝ᵥ sph.frame (J.tag q).2 *ᵥ sp v) *
      div_mul_cancel₀ ((J.tag q).1 + J.b) h.sign.ne'

/-- Initial cut making the normal momentum match the given stamp. -/
def stamped (s : Stamp) (x : sph 2) :=
  s.1.1 - s.2 ⬝ᵥ (x.1 - s.1.2.1)

lemma stamped_eq (s : Stamp) : stamped s s.1.2 = s.1.1 := by simp [stamped]

lemma jac_stamped {d : sph 2 → ℝ} {x} (cd : CdAt (sph 2) line 1 d x)
    (s : Stamp) (e : d = stamped s) (v : V 2) :
    (jac (sph 2) line d x *ᵥ v) 0 = -(s.2 ⬝ᵥ (sph.frame x *ᵥ v)) := by
  obtain ⟨f, rfl, h⟩ := exists_hasVelAt 0 x v
  apply (hasVelAt_line_iff.mp ((cd.hasJacAt le_rfl).comp_hasVelAt 0 h)).unique
  have df := hasVelAt_flat_iff.mp ((sph.hasJacAt_incl _).comp_hasVelAt 0 h)
  rw [e]
  simpa only [zero_dotProduct, zero_add, zero_sub] using!
    ((hasDerivAt_const (0 : ℝ) s.2).dotProduct (df.sub_const s.1.2.1)).const_sub s.1.1

lemma stamp_read {J : Job} {k : ℕ} (s : Stamp)
    (h : J.Run k s.1.2) (e : J.d = stamped s) :
    J.tag (0, s.1.2) = s.1 ∧
      angular J.b s.2 s.1 (J.P (0, s.1.2)) = s.2 := by
  have eq : (J.d s.1.2, s.1.2) = s.1 := by rw [e, stamped_eq]
  refine ⟨h.tag_zero.trans eq, ?_⟩
  have r := h.left.reg
  have cd := r.cut.of_le r.low
  have hp := r.pot.differentiableAt_one
  have sp : 0 < s.1.1 + J.b := (congrArg Prod.fst eq) ▸ r.pos
  have yu : J.u s.1.2 = y J.b s.1 := congrArg _ eq
  have rad : (initial J.b J.d (J.u s.1.2)).2 ⬝ᵥ s.1.2.1 = 1 :=
    radial_initial r.pos hp cd
  rw [angular, J.P_zero, rad, div_one, yu]
  rw [yu] at hp
  apply dotProduct_eq_iff.mp
  intro w
  obtain ⟨v, rfl⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr
    (Matrix.mulVec_injective_iff_isUnit.mp (jacY_inj sp)) w
  rw [add_dotProduct, smul_dotProduct, smul_dotProduct, seam_initial sp hp cd,
    jac_stamped cd s e, jacY, dotProduct_add, dotProduct_smul, dotProduct_smul,
    show s.1.2.1 ⬝ᵥ _ = _ from sph.dot_frame _ _, s.1.2.2, dotProduct_add,
    dotProduct_smul, dotProduct_smul]
  simp only [smul_eq_mul]
  ring

lemma Job.Run.latch {J : Job} {k : ℕ} (s : Stamp)
    (h : J.Run k s.1.2) (e : J.d = stamped s) :
    Latch J.C.W J.C.α s (J.tangent (0, s.1.2)) := by
  obtain ⟨ht, ha⟩ := stamp_read s h e
  have l := h.leftPort.latchAngular s.2
  rwa [ht, ha] at l

/-! ### Outgoing cut as a graph -/

namespace Job

def relabel (J : Job) (x : sph 2) := (J.tag (1, x)).2

/-- Global graph endpoint of the lifted sheet. -/
structure Graph (J : Job) (k : ℕ) (d' : sph 2 → ℝ) : Prop where
  run : ∀ x, J.Run k x
  onto : Function.Surjective J.relabel
  relabelCd : Cd (sph 2) (sph 2) k J.relabel
  cd : Cd (sph 2) line 1 d'
  eqn : ∀ x, (J.tag (1, x)).1 = d' (J.relabel x)

namespace Graph

variable {J : Job} {k : ℕ} {d' : sph 2 → ℝ} (h : J.Graph k d')
include h

lemma left : Cut J.C.W J.F 0 id J.C.α J.d := by
  refine ⟨fun x => (h.run x).left.reg.cut.of_le (h.run x).left.reg.low, ?_, ?_, ?_⟩
  · intro x
    rw [← (h.run x).tag_zero]
    exact (h.run x).leftPort.space
  · intro x
    rw [id_eq, ← (h.run x).tag_zero]
    exact (h.run x).leftPort.eqn
  · intro x
    rw [id_eq, ← (h.run x).tag_zero]
    exact (h.run x).leftPort.neg

lemma end_tag (x : sph 2) : J.tag (1, x) = (d' (J.relabel x), J.relabel x) :=
  Prod.ext (h.eqn x) rfl

lemma sail (he : ∀ x, J.through x) :
    Sail J.C.W J.C.K k J.C.α J.d J.C.β d' := by
  have hp (x) := (h.run x).rightPort (he x)
  refine ⟨J.F, sheet h.run, h.left, J.relabel, h.relabelCd, h.onto, h.cd, ?_, ?_, ?_⟩
  · intro y
    obtain ⟨x, rfl⟩ := h.onto y
    rw [← h.end_tag]
    exact (hp x).space
  · intro x
    rw [← h.end_tag]
    exact (hp x).eqn
  · intro x
    rw [← h.end_tag]
    exact (hp x).neg

lemma arrival (he : ∀ x, J.face x) : J.C.Arrival k J.d d' := by
  refine ⟨J.F, sheet h.run, h.left, fun x => (h.run x).normal (he x), ?_⟩
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    exact ⟨J.relabel x, by beta_reduce; rw [← h.end_tag, (h.run x).finish]⟩
  · rintro _ ⟨y, rfl⟩
    obtain ⟨x, rfl⟩ := h.onto y
    exact ⟨x, by beta_reduce; rw [← h.end_tag, (h.run x).finish]⟩

end Graph
end Job

/-!
## Part 3. Motion of launch labels through the chart

The estimates are localized on monads of points of `D`; we follow
a ruling near one such point. The convergence of Hamilton flow to a
stationary transverse flow makes the assumptions of the exact lifting
argument available.
-/

lemma root_germ {C : Chart} {z : Param} (ha : ∃ j, C.W.Around j C.K)
    (hm : C.Φ (tx z.1 z.2.1) ∈ C.K)
    (cf : ContDiffAt ℝ 1 C.Φ (tx z.1 z.2.1))
    (df : (jac (flat 4) (flat 4) C.Φ (tx z.1 z.2.1)).det ≠ 0)
    (ch : ContDiffAt ℝ 1 C.H z)
    (hg : (C.quad z).Good) : ∀ᶠ v in 𝓝 z, C.Root v := by
  let x (u : Param) := tx u.1 u.2.1
  obtain ⟨hw, hc, -⟩ := Chart.local_cone ha hm
  have h : (C.g.cone (x z)).Good := hw.pull df
  have cx : ContinuousAt x z := continuousAt_fst.tx continuousAt_snd.fst
  have cj : ContinuousAt (jac (flat 4) (flat 4) C.Φ) (x z) := by
    simp only [show jac (flat 4) (flat 4) C.Φ = fun y =>
      (linCL (flat 4) (flat 4)).symm (fderiv ℝ C.Φ y)
      from funext fun _ => jac_eq_fderiv ..]
    exact (linCL (flat 4) (flat 4)).symm.continuous.continuousAt.comp
      (cf.continuousAt_fderiv one_ne_zero)
  have cg : ContinuousAt (fun u => C.g.cone (x u)) z :=
    ((hc.tendsto.comp cf.continuousAt.tendsto).cone_pull cj hw df).comp cx.tendsto
  have ca : ContinuousAt (fun u => (C.g.mat (x u))⁻¹) z :=
    (Cone.continuous_g.continuousAt.comp (f := fun u => C.g.cone (x u)) cg).matrix_inv h.det_ne
  have cp : ContinuousAt (fun u : Param => tx 0 u.2.2) z :=
    continuousAt_const.tx continuousAt_snd.snd
  have ce : ContinuousAt (fun _ => tx 1 (0 : V 3)) z := continuousAt_const
  have cd : ContinuousAt (fun u => (C.quad u).d) z := ca.bil ce cp
  have cs : ContinuousAt (fun u => (C.quad u).disc) z :=
    (cd.pow 2).sub ((ca.bil ce ce).mul (ca.bil cp cp))
  have eg : ∀ᶠ v in 𝓝 z, (C.quad v).Good :=
    (cd.eventually (gt_mem_nhds hg.1)).and (cs.eventually (lt_mem_nhds hg.2))
  filter_upwards [ch.eventually (by simp), eg.eventually_nhds,
    cg.eventually (Cone.isOpen_good.mem_nhds h)]
    with u cu gu (hu : (C.g.cone (x u)).Good)
  exact ⟨hu.toLorentz, gu, cu.differentiableAt_one⟩

/-- Data for a single near label. -/
structure Transit where
  k : ℕ
  C : Hy Chart
  D : Set cyl
  b : ℝ
  r : Hy ℝ
  f : sph 2 → ℝ
  d : Hy (sph 2 → ℝ)
  x₀ : sph 2
  x : Hy (sph 2)
  pass : Passable C k b D
  motor : Motor C k r
  cut : CutTends (k + 1) d f
  near : Near (𝓝 x₀) x
  mem : (f x₀, x₀) ∈ D

namespace Transit

variable (T : Transit)

def job : Hy Job := ⟨T.C, T.r, T.b, T.d⟩

def z₀ : cyl := (T.f T.x₀, T.x₀)
def y₀ := y T.b T.z₀
def a₀ := initial T.b T.f T.y₀
def p₀ := T.a₀.2

lemma low : 1 ≤ T.k := le_trans (by decide) T.pass.low
lemma pos : 0 < T.z₀.1 + T.b := T.pass.pos _ T.mem
lemma ne : T.y₀ ≠ 0 := y_ne T.pos

lemma launch_label : Near (𝓝 T.z₀) (T.d T.x, T.x) :=
  (T.cut.eval_near T.near).prodMk T.near

lemma near_u : Near (𝓝 T.y₀) (T.job.u T.x) :=
  T.launch_label.map_nhds ((cdY 1 T.b) T.z₀).continuousAt

lemma pot :
    NearJet (T.k + 1) (potential T.b T.d) (potential T.b T.f) (T.job.u T.x) T.y₀ :=
  (((contDiffAt_rad T.ne).sub (contDiffAt_const (c := T.b))).nearJet T.near_u).sub
    ((T.cut T.y₀ T.ne).nearJet T.near_u)

lemma init :
    NearJet T.k (initial T.b T.d) (initial T.b T.f) (T.job.u T.x) T.y₀ :=
  (.prodMk (.id T.near_u) ((T.pot.fderiv_right le_rfl).clm dualV))

end Transit

/-- Recover convergence-given differentiability in preferred sphere charts. -/
lemma cutCd {d : sph 2 → ℝ} {x : sph 2} {k : ℕ∞ω}
    (cd : ContDiffAt ℝ k (d ∘ sph.toSph) (sph.incl x)) :
    CdAt (sph 2) line k d x := by
  have e : d = (d ∘ sph.toSph) ∘ sph.incl :=
    funext fun _ => (congrArg d (sph.toSph_incl _)).symm
  rw [e]
  exact ((cdAt_iff_contDiffAt (flat 3) line).mpr cd).comp x (sph.cd_incl k x)

lemma CutCd_near {k : ℕ} {f : sph 2 → ℝ} {d : Hy (sph 2 → ℝ)} (h : CutTends k d f)
    {x₀ : sph 2} {x : Hy (sph 2)} (nx : Near (𝓝 x₀) x) :
    Ev (CdAt (sph 2) line k d x) :=
  ((h _ (sph.incl_ne_zero x₀)).nearJet
    (nx.map_nhds (sph.cd_incl 1 x₀).continuousAt)).cd.mono cutCd

namespace Transit
open Ultra.Extensions

variable (T : Transit)

lemma sign₀ : T.p₀ ⬝ᵥ T.z₀.2.1 = 1 := by
  have le : (1 : ℕ∞ω) ≤ ((T.k + 1 : ℕ) : ℕ∞ω) := by exact_mod_cast (Nat.succ_pos T.k)
  exact radial_initial T.pos (T.pot.cd₀.of_le le).differentiableAt_one
    (cutCd ((T.cut _ (sph.incl_ne_zero T.x₀)).contDiffAt.of_le le))

lemma near_label {u : Hy (V 3)} (n : Near (𝓝 T.y₀) u) :
    Near (𝓝 T.z₀) (label T.b u) := by
  have h := n.map_nhds (cdLabel T.ne 1 T.b).continuousAt
  have e : label T.b T.y₀ = T.z₀ := label_y T.pos
  rwa [e] at h

lemma ready : Ready T.C T.k T.a₀ := by
  intro a na t ht
  have pos : 0 < T.z₀.2.1 ⬝ᵥ T.p₀ := by
    rw [dotProduct_comm, T.sign₀]
    exact zero_lt_one
  have q := T.pass.tiny _ T.mem (label T.b a.1) (T.near_label na.fst)
    T.p₀ pos a.2 na.snd t ht
  simpa only [y_label] using q

variable {s₀ : ℝ} {s : Hy ℝ} (ns : Near (𝓝 s₀) s)
include ns

lemma launch : Near (𝓝 (s₀, T.a₀)) (T.job.launch (s, T.x)) :=
  ns.prodMk T.init.near

lemma flow :
    NearJet T.k (T.C.flow T.r) Prod.snd (T.job.launch (s, T.x)) (s₀, T.a₀) :=
  (T.motor.run (z₀ := (s₀, T.a₀)) T.ready _ (T.launch ns)).1

lemma near_Y : Near (𝓝 T.y₀) (T.job.Y (s, T.x)) := (T.flow ns).near.fst

lemma near_P : Near (𝓝 T.p₀) (T.job.P (s, T.x)) := (T.flow ns).near.snd

lemma tag : Near (𝓝 T.z₀) (T.job.tag (s, T.x)) :=
  T.near_label (T.near_Y ns)

lemma sign : Ev (0 < T.job.P (s, T.x) ⬝ᵥ (T.job.tag (s, T.x)).2.1) := by
  have a := (T.tag ns).snd.map_nhds continuous_subtype_val.continuousAt
  have n : Near (𝓝 (T.p₀ ⬝ᵥ T.z₀.2.1)) (T.job.P (s, T.x) ⬝ᵥ (T.job.tag (s, T.x)).2.1) :=
    Filter.Tendsto.dotProduct (T.near_P ns) a
  exact n.ev_pos (T.sign₀.symm ▸ zero_lt_one)

lemma span : Ev (∀ᶠ z in 𝓝 (T.job.tag (s, T.x)), T.C.Span T.k T.b z) := by
  have h := (eventually_prod_near (l := 𝓝 T.z₀) (T.C.Span T.k T.b)).mpr
    (T.pass.span _ T.mem)
  obtain ⟨A, ha, B, hb, g⟩ := mem_prod_iff.mp h
  have t := (T.tag ns).ev (eventually_eventually_nhds.mpr hb)
  filter_upwards [ha, t] with i hi ti
  exact ti.mono fun z hz => g (a := (i, z)) ⟨hi, hz⟩

lemma rank : Ev (∀ w, T.job.varia (s, T.x) 0 w = 0 → w = 0) := by
  have unit : Ev (∀ w, ‖w‖ = 1 → T.job.varia (s, T.x) 0 w ≠ 0) := by
    refine ev_forall.mpr fun w => ev_imp.mpr fun hw => ?_
    obtain ⟨v, nv⟩ := exists_near_of_norm_le (hw.mono fun h => h.le)
    have ne : v ≠ 0 := norm_ne_zero_iff.mp (by rw [nv.norm.eq_of_const hw]; exact one_ne_zero)
    have ni := (T.init.near_fderiv T.low).clm_apply nv
    have nf := (T.flow ns).near_fderiv T.low
    rw [fderiv_snd] at nf
    have n := (nf.clm_apply ((Near.const 0).prodMk ni)).fst
    have pi := T.init.cd₀.differentiableAt
      (ne_of_gt (by exact_mod_cast T.low))
    have e : ((fderiv ℝ (initial T.b T.f) T.y₀) v).1 = v :=
      congrArg (fun L => L v) (pi.hasFDerivAt.fst.unique (hasFDerivAt_id _))
    exact n.ev_ne (.const 0) (fun ez => ne (e.symm.trans ez))
  filter_upwards [unit] with i hi
  intro w hw
  by_contra hn
  let r := ‖w‖⁻¹
  have eq : ‖r • w‖ = 1 := by
    simp only [r, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hn)]
  apply hi _ eq
  have a (v : Phase) : (0, r • v) = r • ((0 : ℝ), v) := by simp
  unfold Job.varia at hw ⊢
  rw [map_smul, a, map_smul, Prod.smul_fst, hw, smul_zero]

lemma stage (hs : Ev (s ∈ Icc 0 1)) :
    Ev (T.C.Step T.r (T.job.launch (s, T.x)) ∧
      ContDiffAt ℝ T.k T.C.Φ (T.job.here (s, T.x))) := by
  have ht : Ev (T.job.time (s, T.x) ∈ Icc 0 1) := by
    filter_upwards [T.motor.tilt, hs] with i hr hi
    exact ⟨(slow_zero T.r).ge.trans ((slow_mono hr).monotone hi.1),
      ((slow_mono hr).monotone hi.2).trans (slow_one T.r).le⟩
  have tiny : Tiny T.C (T.k + 2) (T.job.orbit (s, T.x)) :=
    T.ready _ (T.flow ns).near _ ht
  have lives := (T.motor.run (z₀ := (s₀, T.a₀)) T.ready _ (T.launch ns)).2
  filter_upwards [T.span ns, ht, tiny.good, tiny.cd, T.pass.around, (T.flow ns).cd, lives]
    with i ha t g c ar f l
  have sp := ha.self_of_nhds
  have m := sp.mem _ t
  have p := sp.cd _ t
  have d := sp.det _ t
  rw [show y T.b (T.job.tag (s, T.x)) = _ from T.job.y_tag _] at m p d
  have low : (1 : ℕ∞ω) ≤ T.k := by exact_mod_cast T.low
  exact ⟨⟨l, f.of_le low, root_germ (z := T.job.orbit (s, T.x)) ar m (p.of_le low) d
    (c.of_le (by exact_mod_cast (show 1 ≤ T.k + 2 by omega))) g⟩, p⟩

lemma snap (hs : Ev (s ∈ Icc 0 1)) : Ev (T.job.Snap T.k (s, T.x)) := by
  have hall : Ev (∀ t ∈ Icc 0 1, T.C.Step T.r (T.job.launch (t, T.x))) := by
    refine ev_forall.mpr fun t => ev_imp.mpr fun ht => ?_
    obtain ⟨t₀, _, nt⟩ := isCompact_Icc.exists_near ht
    exact (T.stage nt ht).left
  have pos : Ev (0 < T.d T.x + T.b) :=
    (T.launch_label.fst.add (.const T.b)).ev_pos T.pos
  filter_upwards [T.span ns, T.sign ns, T.rank ns, (T.near_Y ns).ev_ne (.const 0) T.ne,
    pos, CutCd_near (T.cut.of_le (Nat.le_add_right ..)) T.near, T.pot.cd, T.init.cd,
    (T.flow ns).cd, (T.stage ns hs).right, hall, hs]
    with i sp sg r ny p d pot ini f c a hs
  refine ⟨⟨T.low, p, d, pot.of_le (by exact_mod_cast (Nat.succ_pos T.k)), ini, ?_, f, c⟩,
    sp, ny, sg, r⟩
  intro t ht
  change t ∈ uIcc 0 s at ht
  rw [uIcc_of_le hs.1] at ht
  exact a t ⟨ht.1, ht.2.trans hs.2⟩

omit ns

lemma run : Ev (T.job.Run T.k T.x) := by
  have h : Ev (∀ s ∈ Icc 0 1, T.job.Snap T.k (s, T.x)) := by
    refine ev_forall.mpr fun t => ev_imp.mpr fun ht => ?_
    obtain ⟨_, _, nt⟩ := isCompact_Icc.exists_near ht
    exact T.snap nt ht
  filter_upwards [T.motor.tilt, T.pass.around, h] with i hr a hs using
    ⟨T.pass.low, hr, a, hs⟩

lemma through (e : Through T.C T.b T.D) : Ev (T.job.through T.x) := by
  filter_upwards [e T.z₀ T.mem _ (T.tag (.const 1))] with i h
  rwa [show y T.b (T.job.tag (1, T.x)) = _ from T.job.y_tag _] at h

lemma face (e : Face T.C T.D) : Ev (T.job.face T.x) :=
  e T.z₀ T.mem _ (T.tag (.const 1))

end Transit

/-! ### Individual rays -/

lemma cd_dir {k : ℕ∞ω} {v : V 3} (h : v ≠ 0) :
    ContDiffAt ℝ k (sph.incl ∘ sph.toSph) v :=
  (cdAt_iff_contDiffAt (flat 3) (flat 3)).mp
    ((sph.cd_incl k _).comp v (sph.cdAt_toSph h))

lemma stamped_cut {s₀ : Stamp} {s : Hy Stamp} (ns : Near (𝓝 s₀) s) (k : ℕ) :
    CutTends k (stamped s) (stamped s₀) := by
  intro v hv
  have n := ns.fst.snd.map_nhds continuous_subtype_val.continuousAt
  have dp : TendsCAt k uf
      (fun i w => ((@s i).2, (sph.toSph w).1 - (@s i).1.2.1))
      (fun w => (s₀.2, (sph.toSph w).1 - s₀.1.2.1)) v :=
    (tendsCAt_const ns.snd).prodMk
      ((cd_dir hv).tendsCAt.sub (tendsCAt_const n))
  exact (tendsCAt_const ns.fst.fst).sub
    (dp.post (contDiffAt_id.fst.dotProduct contDiffAt_id.snd))

lemma ray [Ray.API] {C : Hy Chart} {k b D} (h : Passable C k b D)
    (s₀ : Stamp) (hm : s₀.1 ∈ D) (s : Hy Stamp) (ns : Near (𝓝 s₀) s) :
    ∃ s' : Hy Stamp, Near (𝓝 s₀) s' ∧
      (Through C b D → Ev (∃ p q, Latch C.W C.α s p ∧ Link C.W C.K p q ∧
        Latch C.W C.β s' q)) ∧
      (Face C D → Ev (∃ p q, Latch C.W C.α s p ∧ Link C.W C.K p q ∧
        q.base = C.β s'.1 ∧ Hit C.W univ q)) := by
  obtain ⟨r, m⟩ := motor C k (le_trans (by decide) h.low)
  have eq : (stamped s₀ s₀.1.2, s₀.1.2) = s₀.1 := Prod.ext (stamped_eq _) rfl
  let T : Transit := ⟨k, C, D, b, r, stamped s₀, stamped s, s₀.1.2, s.1.2, h, m,
    stamped_cut ns _, ns.fst.snd, eq.symm ▸ hm⟩
  let sent : Hy (ℝ → Stamp) := fun t =>
    (T.job.tag (t, T.x), angular b s.2 (T.job.tag (t, T.x)) (T.job.P (t, T.x)))
  let lim : Stamp := (T.z₀, angular b s₀.2 T.z₀ T.p₀)
  have n (t : ℝ) : Near (𝓝 lim) (sent t) := by
    have z := T.tag (.const t)
    have p := T.near_P (.const t)
    have v := z.snd.map_nhds continuous_subtype_val.continuousAt
    have l := z.fst.add (.const b)
    have d : Near (𝓝 (s₀.2 ⬝ᵥ T.z₀.2.1)) (s.2 ⬝ᵥ (T.job.tag (t, T.x)).2.1) :=
      Filter.Tendsto.dotProduct ns.snd v
    exact z.prodMk (((l.div (Filter.Tendsto.dotProduct p v)
      (T.sign₀.symm ▸ one_ne_zero)).smul p).add ((d.sub l).smul v))
  have i : Ev (sent 0 = s) := by
    filter_upwards [T.run] with i hi
    obtain ⟨e, a⟩ := stamp_read s hi rfl
    change (T.job.tag (0, s.1.2), angular T.job.b s.2
      (T.job.tag (0, s.1.2)) (T.job.P (0, s.1.2))) = _
    rw [e, a]
  refine ⟨sent 1, (n 0).eq_of_eq ns i ▸ n 1, fun he => ?_, fun he => ?_⟩
  · filter_upwards [T.run, T.through he] with i hi e
    exact ⟨_, _, Job.Run.latch s hi rfl, hi.link, (hi.rightPort e).latchAngular s.2⟩
  · filter_upwards [T.run, T.face he] with i hi e
    exact ⟨_, _, Job.Run.latch s hi rfl, hi.link, hi.finish,
      (hi.normal e).1, (hi.normal e).2, trivial⟩

/-! ### Endpoint relabeling -/

/-- Extend a sphere map homogeneously. -/
def extend (f : sph 2 → sph 2) (v : V 3) := rad v • (f (sph.toSph v)).1

lemma extend_incl (f : sph 2 → sph 2) (x : sph 2) :
    extend f (sph.incl x) = sph.incl (f x) := by
  rw [extend, sph.rad_incl, one_smul, sph.toSph_incl]
  rfl

lemma extend_dir {v : V 3} (h : v ≠ 0) (f : sph 2 → sph 2) :
    sph.toSph (extend f v) = f (sph.toSph v) := by
  rw [extend, sph.toSph_smul (rad_pos_iff.mpr h)]
  exact sph.toSph_incl _

lemma extend_left {f g : sph 2 → sph 2} (h : Function.LeftInverse g f) (v : V 3) :
    extend g (extend f v) = v := by
  by_cases hv : v = 0
  · simp [extend, hv]
  have r : rad (extend f v) = rad v := by
    rw [extend, rad_smul, abs_of_nonneg (rad_nonneg _),
      rad_eq_one.mpr (f (sph.toSph v)).2, mul_one]
  rw [extend, r, extend_dir hv, h]
  exact sph.rad_smul_incl_toSph _

lemma id_invert (v : V 3) : (fderiv ℝ id v).IsInvertible := by
  rw [fderiv_id]
  exact ⟨ContinuousLinearEquiv.refl ℝ _, rfl⟩

lemma relabel {k : ℕ} {g : Hy (sph 2 → sph 2)}
    (hk : (1 : ℕ∞ω) ≤ k)
    (h : ∀ v : V 3, v ≠ 0 → TendsCAt k uf (fun i => extend (@g i)) id v) :
    Ev (Function.Injective g) ∧ Ev (Function.Surjective g) ∧ Ev (Cd (sph 2) (sph 2) k g) := by
  have incl {x₀ : sph 2} {x : Hy (sph 2)} (nx : Near (𝓝 x₀) x) :
      Near (𝓝 (sph.incl x₀)) (sph.incl x) :=
    nx.map_nhds (sph.cd_incl 1 x₀).continuousAt
  refine ⟨?_, ?_, ?_⟩
  · change Ev (∀ ⦃x y⦄, g x = g y → x = y)
    refine ev_forall.mpr fun x => ev_forall.mpr fun y => ev_imp.mpr fun he => ?_
    obtain ⟨a, na⟩ := exists_near_of_compactSpace x
    obtain ⟨b, nb⟩ := exists_near_of_compactSpace y
    have ia := incl na
    have ib := incl nb
    have eq : Ev (extend g (sph.incl x) = extend g (sph.incl y)) :=
      he.mono fun e => by rw [extend_incl, extend_incl, e]
    have ha := h _ (sph.incl_ne_zero a)
    have hb := h _ (sph.incl_ne_zero b)
    obtain rfl : a = b := Subtype.ext ((ha.near ia).eq_of_eq (hb.near ib) eq)
    obtain ⟨U, m, j⟩ := ha.eventually_injOn hk (id_invert _)
    filter_upwards [j, ia.mem m, ib.mem m, eq] with i ji xa yb e
    exact Subtype.ext (ji xa yb e)
  · refine ev_forall.mpr fun x => ?_
    obtain ⟨a, n⟩ := exists_near_of_compactSpace x
    have sur : ∀ᶠ u : UIdx × V 3 in uf ×ˢ 𝓝 (sph.incl a),
        ∃ y, @g u.1 y = sph.toSph u.2 := by
      have m := (h _ (sph.incl_ne_zero a)).map_eq hk (id_invert _)
      rw [id_eq] at m
      rw [← m, eventually_map]
      filter_upwards [tendsto_snd.eventually (eventually_ne_nhds (sph.incl_ne_zero a))]
        with z hz using ⟨_, (extend_dir hz _).symm⟩
    filter_upwards [(incl n).index_pair.ev sur] with i hi
    simpa only [sph.toSph_incl] using hi
  · refine ev_forall.mpr fun x => ?_
    obtain ⟨a, n⟩ := exists_near_of_compactSpace x
    filter_upwards [((h _ (sph.incl_ne_zero a)).nearJet (incl n)).cd] with i cd
    have c := ((cdAt_iff_contDiffAt (flat 3) (flat 3)).mpr cd).comp x (sph.cd_incl _ x)
    have e : extend g ∘ sph.incl = sph.incl ∘ g := funext fun _ => extend_incl ..
    rw [e] at c
    exact sph.cdAt_iff_incl.mpr c

/-- Data along a whole incoming graph. -/
structure Horizon where
  k : ℕ
  C : Hy Chart
  D : Set cyl
  b : ℝ
  r : Hy ℝ
  f : sph 2 → ℝ
  d : Hy (sph 2 → ℝ)
  pass : Passable C k b D
  motor : Motor C k r
  cut : CutTends (k + 1) d f
  mem : ∀ x, (f x, x) ∈ D

namespace Horizon

variable (H : Horizon)

def job : Hy Job := ⟨H.C, H.r, H.b, H.d⟩

lemma low : (1 : ℕ∞ω) ≤ H.k := by exact_mod_cast (le_trans (by decide : 1 ≤ 2) H.pass.low)

def ride {x₀ : sph 2} {x : Hy (sph 2)} (n : Near (𝓝 x₀) x) : Transit :=
  ⟨H.k, H.C, H.D, H.b, H.r, H.f, H.d, x₀, x, H.pass, H.motor, H.cut, n, H.mem x₀⟩

lemma endY (v : V 3) (hv : v ≠ 0) :
    TendsCAt H.k uf (fun i w => (@H.job i).Y (1, sph.toSph w))
      (fun w => start H.b H.f (sph.toSph w)) v := by
  refine TendsCAt.of_nearJet fun w n => ?_
  have x := n.map_nhds (sph.continuousAt_toSph hv)
  let T := H.ride x
  have f := ((H.cut.of_le (Nat.le_succ _)) v hv).nearJet n
  have u : NearJet H.k (H.job.u ∘ sph.toSph) (start H.b H.f ∘ sph.toSph) w v :=
    (f.add (.fixed n)).smul ((cd_dir hv).nearJet n)
  exact ((NearJet.prodMk (.fixed (c := 1) n) (u.andThen T.init)).andThen
    (T.flow (.const 1))).fst

lemma endJet (v : V 3) (hv : v ≠ 0) :
    TendsCAt H.k uf (fun i => extend (@H.job i).relabel) id v ∧
      TendsCAt H.k uf (fun i w => ((@H.job i).tag (1, sph.toSph w)).1) (H.f ∘ sph.toSph) v := by
  let lim (w : V 3) := start H.b H.f (sph.toSph w)
  have pos x := H.pass.pos _ (H.mem x)
  have ne : lim v ≠ 0 := y_ne (pos _)
  have eq (w) : label H.b (lim w) = (H.f (sph.toSph w), sph.toSph w) :=
    label_y (pos _)
  have y := H.endY v hv
  constructor
  · have e : (fun w => rad w • ((sph.incl ∘ sph.toSph) (lim w))) = id := by
      funext w
      change rad w • (label H.b (lim w)).2.1 = w
      rw [eq]
      exact sph.rad_smul_incl_toSph _
    rw [← e]
    exact (contDiffAt_rad hv).tendsCAt.smul (y.post (cd_dir ne))
  · have e : (fun w => rad (lim w) - H.b) = H.f ∘ sph.toSph :=
      funext fun w => congrArg Prod.fst (eq w)
    rw [← e]
    exact y.post ((contDiffAt_rad ne).sub contDiffAt_const)

lemma graph :
    ∃ d' : Hy (sph 2 → ℝ), CutTends H.k d' H.f ∧ Ev (H.job.Graph H.k d') := by
  let g : Hy (sph 2 → sph 2) := H.job.relabel
  let inv : Hy (sph 2 → sph 2) := Function.invFun g
  let endcut : Hy (sph 2 → ℝ) := fun x => (H.job.tag (1, x)).1
  have j (v : V 3) (hv : v ≠ 0) :
      TendsCAt H.k uf (fun i => extend (@g i)) id v :=
    (H.endJet v hv).1
  obtain ⟨inj, sur, cd⟩ := relabel H.low j
  have left : Ev (Function.LeftInverse inv g) :=
    inj.mono fun i => Function.leftInverse_invFun i
  let d' : Hy (sph 2 → ℝ) := endcut ∘ inv
  have cut : CutTends H.k d' H.f := by
    intro v hv
    have ji : TendsCAt H.k uf (fun i => extend (@inv i)) id v := by
      apply (j v hv).inverse H.low (id_invert v)
      · filter_upwards [tendsto_fst.eventually left] with w hw using extend_left hw _
      · exact Eventually.of_forall fun _ => rfl
    apply (ji.andThen (H.endJet v hv).2).congr _ (.of_forall fun _ => rfl)
    filter_upwards [tendsto_snd.eventually (eventually_ne_nhds hv)]
      with w hw using congrArg (@endcut w.1) (extend_dir hw _)
  have dcd : Ev (Cd (sph 2) line 1 d') := by
    refine ev_forall.mpr fun x => ?_
    obtain ⟨_, n⟩ := exists_near_of_compactSpace x
    exact (CutCd_near cut n).mono fun c => c.of_le H.low
  have runs : Ev (∀ x, H.job.Run H.k x) := by
    refine ev_forall.mpr fun x => ?_
    obtain ⟨_, n⟩ := exists_near_of_compactSpace x
    exact (H.ride n).run
  refine ⟨d', cut, ?_⟩
  filter_upwards [runs, sur, cd, dcd, left] with i r s c d l using
    ⟨r, s, c, d, fun x => congrArg endcut (l x).symm⟩

lemma through (e : Through H.C H.b H.D) : Ev (∀ x, H.job.through x) := by
  refine ev_forall.mpr fun x => ?_
  obtain ⟨_, n⟩ := exists_near_of_compactSpace x
  exact (H.ride n).through e

lemma face (e : Face H.C H.D) : Ev (∀ x, H.job.face x) := by
  refine ev_forall.mpr fun x => ?_
  obtain ⟨_, n⟩ := exists_near_of_compactSpace x
  exact (H.ride n).face e

end Horizon

public theorem makeAPI [Ray.API] : API where
  stamp h e s₀ hm s ns := by
    obtain ⟨s', n, g, -⟩ := ray h s₀ hm s ns
    exact ⟨s', n, g e⟩
  stamp_face h e s₀ hm s ns := by
    obtain ⟨s', n, -, g⟩ := ray h s₀ hm s ns
    exact ⟨s'.1, n.fst, g e⟩
  sail {C k b D} h e f d hf hd := by
    obtain ⟨r, m⟩ := motor C k (le_trans (by decide) h.low)
    let H : Horizon := ⟨k, C, D, b, r, f, d, h, m, hd, hf⟩
    obtain ⟨d', cut, g⟩ := H.graph
    refine ⟨d', cut, ?_⟩
    filter_upwards [g, H.through e] with i G t using G.sail t
  arrival {C k b D} h e f d hf hd := by
    obtain ⟨r, m⟩ := motor C k (le_trans (by decide) h.low)
    let H : Horizon := ⟨k, C, D, b, r, f, d, h, m, hd, hf⟩
    obtain ⟨d', cut, g⟩ := H.graph
    refine ⟨d', cut, ?_⟩
    filter_upwards [g, H.face e] with i G t using G.arrival t
  tiny := tiny

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ray.Hamilton.makeAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ray.Hamilton
