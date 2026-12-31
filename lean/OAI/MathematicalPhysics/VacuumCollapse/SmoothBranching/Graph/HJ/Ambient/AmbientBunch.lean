module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Graph.HJ.Ambient.Ambient
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Graph.HJ.LinearModel
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Graph.NS.StationNS
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.SphereField.ManODESphereFlow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODEShift
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsIntegral
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Artificial ambient bunching

The graph-transform bunching tests are on angular derivatives of the
generator flow on the sphere. Extend them to the ambient model by:

* exact radial splitting with backward contraction;
* artificial damping away from the sphere (doesn't change the
  sphere Hamiltonian).

We give first the result for one model (for the tangent end).
We also make the block length and damping *uniform* for a compact path
of periodic models satisfying the same tests at each point (for Ak).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Graph.HJ.Ambient

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped FastInstances FastInstances.Normed

open SmoothBranching.Extensions
open scoped RealArith

open Set _root_.Filter Linear
open scoped Topology _root_.ContDiff

local notation "X" => V 3
local notation "Q" => ℝ × X

/-- Sphere data for the ambient bunching calculation. -/
structure SphereTests (b : Q → X) (a : Q → ℝ) (P : ℝ) (R : ℕ) : Prop where
  pos : 0 < P
  cd : ContDiff ℝ 3 (B b)
  field : SphereField.Good (B b) 1 univ
  a_cd : ∀ t x, rad x = 1 → ContDiffAt ℝ 3 a (t, x)
  nonpos : ∀ t x, rad x = 1 → a (t, x) ≤ 0
  bunch : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ x, rad x = 1 →
    ∀ j ∈ Icc 1 R, gain (B b) a 0 (n * P) x * ‖NS.jacStep (B b) (n * P) 0 x‖ ^ j < ε

/-- Ambient tests for `Linear.Good.seam`. -/
def Tests (b : Q → X) (a : Q → ℝ) (T : ℝ) (R : ℕ) (K ε : ℝ) : Prop :=
  ∀ x, ‖x‖ ≤ 10 → ∀ j ∈ Icc 1 R,
    gain (B b) (A K a) 0 T x * (2 * ‖fderiv ℝ (foot (B b) T) x‖) ^ j < ε

variable {b : Q → X} {a : Q → ℝ} {P T K ε : ℝ} {R : ℕ} {x : X}

private lemma B_radial (t : ℝ) {r : ℝ} (hr : |r - 1| ≤ 1 / 4) (hx : rad x = 1) :
    B b (t, r • x) = r • B b (t, x) + (r - 1) • x := by
  have hp : 0 < r := by rarith [(abs_le.mp hr).1]
  have e : rad (r • x) = r := by rw [rad_smul, hx, abs_of_pos hp, mul_one]
  have he : |rad (r • x) - 1| ≤ 1 / 4 := by rwa [e]
  rw [B_eq hx]
  change chi _ • b _ + beta _ = _
  rw [chi_eq he, beta_eq he, e, dir_smul hp, dir_eq hx]

namespace SphereTests

variable (h : SphereTests b a P R)
include h

lemma linear (K : ℝ) : Linear.Good (B b) (A K a) :=
  ⟨h.cd, contDiff_A (by decide) h.a_cd,
    fun _ _ hx => B_zero (chi_far (by rarith [hx]))⟩

lemma lives (s : ℝ) (x : X) (t : ℝ) : (odeC (B b)).Lives s x t :=
  (h.linear 0).lives s x t

lemma foot_cd (T : ℝ) : ContDiff ℝ 3 (foot (B b) T) :=
  (h.linear 0).foot_cd.comp (contDiff_const.prodMk contDiff_id)

lemma gain_eq (K s t : ℝ) (hx : rad x = 1) :
    gain (B b) (A K a) s t x = gain (B b) a s t x :=
  congrArg Real.exp (intervalIntegral.integral_congr fun _ _ =>
    A_eq (h.field.rad_flow (mem_univ _) (mem_univ _) hx))

lemma foot_eq (hT : 0 ≤ T) (hx : |rad x - 1| ≤ 1 / 4) :
    foot (B b) T x = (1 + Real.exp (-T) * (rad x - 1)) • foot (B b) T (dir x) := by
  let r (t : ℝ) := 1 + Real.exp (t - T) * (rad x - 1)
  let γ := (odeC (B b)).flow T (dir x)
  have hx' : x ≠ 0 := rad_pos_iff.mp (by rarith [(abs_le.mp hx).1])
  have sol : (odeC (B b)).Sol (r • γ) (Iic T) := by
    intro t ht
    have hr : |r t - 1| ≤ 1 / 4 := by
      rw [show r t - 1 = Real.exp (t - T) * (rad x - 1) from add_sub_cancel_left ..,
        abs_mul, abs_of_pos (Real.exp_pos _)]
      exact (mul_le_of_le_one_left (abs_nonneg _)
        (Real.exp_le_one_iff.mpr (sub_nonpos.mpr ht))).trans hx
    have dr : HasDerivAt r (r t - 1) t := by
      simpa only [r, add_sub_cancel_left, mul_one] using
        ((((hasDerivAt_id' t).sub_const T).exp).mul_const (rad x - 1)).const_add 1
    have dg : HasDerivAt γ (B b (t, γ t)) t := (odeC_good _).hasDerivAt (h.lives ..)
    refine ⟨show ContDiffAt ℝ 1 _ _ from (h.cd.of_le (by decide)).contDiffAt, ?_⟩
    rw [Pi.smul_apply', B_radial t hr (h.field.rad_flow (mem_univ _)
      (mem_univ _) (rad_dir hx'))]
    exact (dr.smul dg).hasDerivWithinAt
  have e : (r • γ) T = x := by simp [r, γ, Evolution.flow_self]
  have eq := (odeC_good _).eq_of_sol isPreconnected_Iic sol self_mem_Iic (mem_Iic.mpr hT)
  rwa [e, Pi.smul_apply', show r 0 = _ from congrArg
    (fun z => 1 + Real.exp z * (rad x - 1)) (zero_sub T)] at eq

lemma d_foot_le (hT : 0 ≤ T) (hx : rad x = 1) :
    ‖fderiv ℝ (foot (B b) T) x‖ ≤ ‖NS.jacStep (B b) T 0 x‖ + Real.exp (-T) * √(3 : ℕ) := by
  let f := foot (B b) T
  let g := f ∘ dir
  let r (y : X) := 1 + Real.exp (-T) * (rad y - 1)
  have hx' : x ≠ 0 := rad_pos_iff.mp (hx.symm ▸ zero_lt_one)
  have dg : HasFDerivAt g (NS.jacStep (B b) T 0 x) x :=
    (((h.foot_cd T).differentiable (by decide)).differentiableAt.comp x
      (differentiableAt_dir hx')).hasFDerivAt
  have dr : HasFDerivAt r (Real.exp (-T) • fderiv ℝ rad x) x :=
    (((differentiableAt_rad hx').hasFDerivAt.sub_const _).const_mul _).const_add _
  have e : f =ᶠ[𝓝 x] r • g :=
    (((continuous_rad.sub continuous_const).abs.tendsto x).eventually
      (ge_mem_nhds (show |rad x - 1| < 1 / 4 by rw [hx]; norm_num))).mono fun _ => h.foot_eq hT
  rw [((dr.smul dg).congr_of_eventuallyEq e).fderiv, show r x = 1 by simp [r, hx], one_smul]
  refine (norm_add_le ..).trans (add_le_add le_rfl ?_)
  rw [ContinuousLinearMap.norm_smulRight_apply, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hg : ‖g x‖ ≤ 1 := (norm_le_rad _).trans_eq
    (h.field.rad_flow (mem_univ _) (mem_univ _) (rad_dir hx'))
  refine (mul_le_of_le_one_right (by positivity) hg).trans
    (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) (fun y => ?_)
  rw [Real.norm_eq_abs, fderiv_rad hx']
  exact (abs_dotProduct_le ..).trans (by rw [rad_dir hx', one_mul]; exact rad_le y)

lemma gain_le (hT : 0 ≤ T) (hx : rad x = 1) : gain (B b) a 0 T x ≤ 1 := by
  rw [gain, Real.exp_le_one_iff, intervalIntegral.integral_of_le hT]
  exact MeasureTheory.integral_nonpos fun _ => h.nonpos _ _
    (h.field.rad_flow (mem_univ _) (mem_univ _) hx)

omit h in
private lemma numeric {m d u v : ℝ} {j : ℕ}
    (hm : 0 ≤ m) (hm' : m ≤ 1) (hd : 0 ≤ d) (hd' : d ≤ u + v)
    (hu : m * u ^ j < ε / 4 ^ j) (hv : (4 * v) ^ j < ε) :
    m * (2 * d) ^ j < ε := by
  have hp : 0 ≤ 2 * d := by positivity
  rcases le_total v u with hl | hl
  · have he : 2 * d ≤ 4 * u := by rarith [hd', hl]
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp he j) hm)
    rwa [mul_pow, mul_comm ((4 : ℝ) ^ j), ← mul_assoc, ← lt_div_iff₀ (by positivity)]
  · have he : 2 * d ≤ 4 * v := by rarith [hd', hl]
    exact lt_of_le_of_lt ((mul_le_of_le_one_left (pow_nonneg hp j) hm').trans
      (pow_le_pow_left₀ hp he j)) hv

lemma sphere (he : 0 < ε) {j : ℕ} (hj : j ∈ Icc 1 R) :
    ∀ᶠ n : ℕ in atTop, ∀ x, rad x = 1 →
      gain (B b) a 0 (n * P) x * (2 * ‖fderiv ℝ (foot (B b) (n * P)) x‖) ^ j < ε := by
  have hT := tendsto_natCast_atTop_atTop.atTop_mul_const h.pos
  have hd : Tendsto (fun n : ℕ => Real.exp (-(n * P))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp hT
  have hv := ((hd.mul_const √(3 : ℕ)).const_mul 4).pow j
  rw [zero_mul, mul_zero, zero_pow (Nat.ne_of_gt hj.1)] at hv
  filter_upwards [hv.eventually (gt_mem_nhds he), h.bunch (ε / 4 ^ j) (by positivity)]
    with n hn hb x hx
  have ht : 0 ≤ n * P := mul_nonneg (Nat.cast_nonneg _) h.pos.le
  exact numeric (gain_pos ..).le (h.gain_le ht hx) (norm_nonneg _) (h.d_foot_le ht hx)
    (hb x hx j hj) hn

private lemma damping (hT : 0 < T) (hx : rad x ≠ 1) :
    ∃ c d : ℝ, 0 < d ∧ ∀ K, gain (B b) (A K a) 0 T x = Real.exp (c - K * d) := by
  let γ := (odeC (B b)).flow T x
  let f t := ext a (t, γ t)
  let g t := err (γ t)
  have hγ : Continuous γ := continuous_iff_continuousAt.mpr fun _ =>
    ((odeC_good _).hasDerivAt (h.lives ..)).continuousAt
  have hf : Continuous f :=
    (contDiff_ext (by decide) h.a_cd).continuous.comp (continuous_id.prodMk hγ)
  have hg : Continuous g := (contDiff_err (n := 1)).continuous.comp hγ
  refine ⟨∫ t in 0..T, f t, ∫ t in 0..T, g t, ?_, fun K => ?_⟩
  · refine intervalIntegral.integral_pos hT hg.continuousOn (fun _ _ => err_nonneg _)
      ⟨T, ⟨hT.le, le_rfl⟩, ?_⟩
    rw [show g T = err x from congrArg err (Evolution.flow_self ..)]
    exact lt_of_le_of_ne' (err_nonneg _) (err_zero.not.mpr hx)
  · change Real.exp (∫ t in 0..T, f t - K * g t) = _
    rw [intervalIntegral.integral_sub (hf.intervalIntegrable ..)
        ((hg.const_mul K).intervalIntegrable ..),
      intervalIntegral.integral_const_mul]

lemma gain_anti (hT : 0 < T) (x : X) :
    Antitone (fun K => gain (B b) (A K a) 0 T x) := by
  intro K K' hK
  dsimp only
  by_cases hx : rad x = 1
  · rw [h.gain_eq _ _ _ hx, h.gain_eq _ _ _ hx]
  obtain ⟨c, d, hd, e⟩ := h.damping hT hx
  rw [e, e, Real.exp_le_exp]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_right hK hd.le) c

lemma gain_decay (hT : 0 < T) (hx : rad x ≠ 1) :
    Tendsto (fun K => gain (B b) (A K a) 0 T x) atTop (𝓝 0) := by
  obtain ⟨c, d, hd, e⟩ := h.damping hT hx
  simp_rw [e, sub_eq_add_neg, Real.exp_add]
  have h' : Tendsto (fun K => Real.exp (-(K * d))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.atTop_mul_const hd)
  simpa only [mul_zero] using h'.const_mul (Real.exp c)

omit h in
private lemma continuous_slice {f : ℝ → X → ℝ}
    (hf : Continuous (fun q : Q => f q.1 q.2)) (t : ℝ) : Continuous (f t) :=
  hf.comp (continuous_const.prodMk continuous_id)

lemma continuous_gain (T K : ℝ) : Continuous (gain (B b) (A K a) 0 T) :=
  continuous_slice (h.linear K).gain_cd.continuous T

/-- First choose a sufficiently long block. Then sufficiently large
damping gives ambient bunching. -/
theorem eventual_tests (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ K in atTop, Tests b a (n * P) R K ε := by
  filter_upwards [(finite_Icc 1 R).eventually_all.mpr (fun _ => h.sphere he),
    eventually_gt_atTop 0] with n hs hn
  let t := n * P
  have ht : 0 < t := mul_pos (Nat.cast_pos.mpr hn) h.pos
  let g x (j : ℕ) := (2 * ‖fderiv ℝ (foot (B b) t) x‖) ^ j
  let m K := gain (B b) (A K a) 0 t
  suffices ∀ᶠ K in atTop, ∀ x ∈ Metric.closedBall 0 10, ∀ j ∈ Icc 1 R,
      m K x * g x j < ε from this.mono fun _ hK x hx => hK x (mem_closedBall_zero_iff.mpr hx)
  refine (isCompact_closedBall 0 10).eventually_all fun x _ =>
    (finite_Icc ..).eventually_all.mpr fun j hj => ?_
  obtain ⟨K, hK⟩ : ∃ K, m K x * g x j < ε := by
    by_cases hx : rad x = 1
    · refine ⟨0, ?_⟩
      rw [show m 0 x = _ from h.gain_eq _ _ _ hx]
      exact hs j hj x hx
    have e := (h.gain_decay ht hx).mul_const (g x j)
    rw [zero_mul] at e
    exact (e.eventually (gt_mem_nhds he)).exists
  have hm : Continuous (m K) := h.continuous_gain t K
  have hg : Continuous (fun x => g x j) :=
    (continuous_const.mul ((h.foot_cd t).continuous_fderiv (by decide)).norm).pow j
  have he' : ∀ᶠ y in 𝓝 x, m K y * g y j < ε :=
    ((hm.mul hg).tendsto x).eventually (gt_mem_nhds hK)
  exact ((eventually_ge_atTop K).prod_mk he').mono fun z hz =>
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right (h.gain_anti ht z.2 hz.1)
      (show 0 ≤ g z.2 j by unfold g; positivity)) hz.2

/-- A small cap for the pin test in the tangent case. -/
theorem exists_cap (hfix : foot (B b) T x = x)
    (hx : 2 * ‖fderiv ℝ (foot (B b) T) x‖ < 1)
    {U : Set X} (hU : U ∈ 𝓝 x) :
    ∃ cap : Set X, IsCompact cap ∧ cap ∈ 𝓝 x ∧ cap ⊆ U ∧
      ∀ y ∈ cap, foot (B b) T y ∈ interior cap ∧ 2 * ‖fderiv ℝ (foot (B b) T) y‖ < 1 := by
  let f := foot (B b) T
  have hf : ContDiff ℝ 3 f := h.foot_cd T
  have he : ∀ᶠ y in 𝓝 x, 2 * ‖fderiv ℝ f y‖ < 1 :=
    (((hf.continuous_fderiv (by decide)).norm.const_mul 2).tendsto x).eventually (gt_mem_nhds hx)
  obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (inter_mem hU he)
  refine ⟨_, isCompact_closedBall x r, Metric.closedBall_mem_nhds x hr,
    hsub.trans inter_subset_left, fun y hy => ⟨Metric.ball_subset_interior_closedBall ?_,
      (hsub hy).2⟩⟩
  have bd : ∀ y ∈ Metric.closedBall x r, ‖fderiv ℝ f y‖ ≤ 1 / 2 := by
    intro y hy
    have : 2 * ‖fderiv ℝ f y‖ < 1 := (hsub hy).2
    rarith [this]
  have eq := (convex_closedBall x r).norm_image_sub_le_of_norm_fderiv_le
    (fun _ _ => hf.differentiable (by decide) _) bd (Metric.mem_closedBall_self hr.le) hy
  rw [← dist_eq_norm, ← dist_eq_norm, show f x = x from hfix] at eq
  change dist (f y) x < r
  rarith [eq, Metric.mem_closedBall.mp hy, hr]

end SphereTests

/-! ## Families -/

section
variable {ι : Type*} {l : Filter ι} {n : ℕ∞ω}
  {v : ι → Q → X} {c : ι → Q → ℝ}

lemma tends_ext {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ι → Q → F} {f₀ : Q → F}
    (hn : n ≤ ∞) (hf : ∀ t x, rad x = 1 → TendsCAt n l f f₀ (t, x)) (q : Q) :
    TendsCAt n l (fun i => ext (f i)) (ext f₀) q := by
  by_cases hx : q.2 = 0
  · have he : ∀ᶠ y in 𝓝 q, chi y.2 = 0 := continuous_snd.continuousAt.eventually
      (hx ▸ chi_zero_nhds)
    refine (tendsCAt_const (c₀ := 0) tendsto_const_nhds).congr
      ((tendsto_snd.eventually he).mono fun z hz => ?_) (he.mono fun y hy => ?_)
    · exact (ext_zero (t := z.2.1) hz).symm
    · exact (ext_zero (t := y.1) hy).symm
  exact (tendsCAt_snd.andThen (contDiff_chi.of_le hn).contDiffAt.tendsCAt).smul
    ((tendsCAt_fst.prodMk (tendsCAt_snd.andThen (contDiffAt_dir hx).tendsCAt)).andThen
      (hf _ _ (rad_dir hx)))

lemma tends_B (hn : n ≤ ∞) (hv : ∀ t x, rad x = 1 → TendsCAt n l v b (t, x)) (q : Q) :
    TendsCAt n l (fun i => B (v i)) (B b) q :=
  (tends_ext hn hv q).add
    (tendsCAt_snd.andThen (contDiff_beta.of_le hn).contDiffAt.tendsCAt)

lemma tends_A (hn : n ≤ ∞) (hc : ∀ t x, rad x = 1 → TendsCAt n l c a (t, x)) (K : ℝ) (q : Q) :
    TendsCAt n l (fun i => A K (c i)) (A K a) q :=
  (tends_ext hn hc q).sub ((tendsCAt_const tendsto_const_nhds).mul
    (tendsCAt_snd.andThen contDiff_err.contDiffAt.tendsCAt))

variable (hn : 1 ≤ n) (hn' : n ≠ ω)
  (hl : ∀ s x t, (odeC b).Lives s x t)
  (hv : ∀ q, TendsCAt n l v b q)

include hn hn' hl hv

lemma tends_flow (p : ℝ × X × ℝ) :
    TendsCAt n l (fun i => (odeC (v i)).flowMap) (odeC b).flowMap p :=
  ((odeC_good b).tendsCAt_flowMap (D' := fun i => {q | ContDiffAt ℝ 1 (v i) q})
    (hl p.1 p.2.1 p.2.2) (.of_forall fun _ => odeC_good _) hn hn'
    (fun _ _ => (hv _).eventually_contDiffAt hn (by decide)) (fun _ _ => hv _)).1

lemma tends_gain (hc : ∀ q, TendsCAt n l c a q) (p : ℝ × Q) :
    TendsCAt n l (fun i q => gain (v i) (c i) q.1 q.2.1 q.2.2)
      (fun q => gain b a q.1 q.2.1 q.2.2) p := by
  let r (w : Q → X) (d : Q → ℝ) (q : (ℝ × Q) × ℝ) :=
    d (q.2, (odeC w).flowMap (q.1.2.1, q.1.2.2, q.2))
  refine (TendsCAt.integral (r := fun i => r (v i) (c i)) (r₀ := r b a) (x := p)
    tendsCAt_fst tendsCAt_snd.fst ?_ hn').andThen Real.contDiff_exp.contDiffAt.tendsCAt
  exact fun _ _ => (tendsCAt_snd.prodMk
    ((tendsCAt_fst.snd.fst.prodMk (tendsCAt_fst.snd.snd.prodMk tendsCAt_snd)).andThen
      (tends_flow hn hn' hl hv _))).andThen (hc _)

/-- Partially apply at fixed times. -/
lemma tends_gain_slice (hc : ∀ q, TendsCAt n l c a q) (s t : ℝ) (x : X) :
    TendsCAt n l (fun i => gain (v i) (c i) s t) (gain b a s t) x := by
  have e := tends_gain hn hn' hl hv hc (s, t, x)
  exact ((tendsCAt_const (c₀ := s) tendsto_const_nhds).prodMk
    ((tendsCAt_const (c₀ := t) tendsto_const_nhds).prodMk tendsCAt_id)).andThen e

lemma tends_foot (T : ℝ) (x : X) :
    TendsCAt n l (fun i => foot (v i) T) (foot b T) x :=
  ((tendsCAt_const (c₀ := T) tendsto_const_nhds).prodMk
    (tendsCAt_id.prodMk (tendsCAt_const (c₀ := 0) tendsto_const_nhds))).andThen
    (tends_flow hn hn' hl hv (T, x, 0))

end

namespace SphereTests

private lemma small_mul {m n d e r : ℝ} {j : ℕ}
    (hm : 0 ≤ m) (hn : 0 ≤ n) (hd : 0 ≤ d)
    (hr : 0 ≤ r) (hr' : r ≤ d * e)
    (h₁ : m * (2 * d) ^ j < ε)
    (h₂ : n * (2 * e) ^ j ≤ 1) :
    m * n * (2 * r) ^ j < ε := by
  have b : 2 * r ≤ (2 * d) * (2 * e) := by rarith [hr, hr']
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) b j)
    (by positivity)) ?_
  rw [mul_pow (2 * d), mul_mul_mul_comm]
  exact lt_of_le_of_lt (mul_le_of_le_one_right (by positivity) h₂) h₁

variable (h : SphereTests b a P R)
include h

lemma tests_mono (hT : 0 < T) (ht : Tests b a T R K ε) {K' : ℝ} (hK : K ≤ K') :
    Tests b a T R K' ε :=
  fun x hx j hj => lt_of_le_of_lt
    (mul_le_mul_of_nonneg_right (h.gain_anti hT x hK) (by positivity)) (ht x hx j hj)

lemma foot_bound (T : ℝ) (hx : ‖x‖ ≤ 10) : ‖foot (B b) T x‖ ≤ 10 :=
  flow_mem_support (K := {x | ‖x‖ ≤ 10}) (h.cd.of_le (by decide)) (fun t y hy =>
    B_zero (chi_far (by rarith [lt_of_not_ge (show ¬‖y‖ ≤ 10 from hy)]))) hx (h.lives ..)

lemma tests_add {S : ℝ}
    (hb : ∀ t x, B b (t + T, x) = B b (t, x))
    (ha : ∀ t x, A K a (t + T, x) = A K a (t, x))
    (hs : Tests b a S R K ε) (ht : Tests b a T R K ε) (he : ε ≤ 1) :
    Tests b a (S + T) R K ε := by
  have step (x) : (odeC (B b)).flow (S + T) x T = foot (B b) S x := by
    simpa only [zero_add, foot] using odeC_flow_periodic hb S x 0
  have eq : foot (B b) (S + T) = foot (B b) T ∘ foot (B b) S := by
    funext x
    rw [Function.comp_apply, ← step]
    exact ((odeC_good _).flow_flow (h.lives ..) (h.lives ..)).symm
  intro x hx j hj
  have gain_shift : gain (B b) (A K a) T (S + T) x = gain (B b) (A K a) 0 S x := by
    simpa only [zero_add] using gain_periodic hb ha 0 S x
  rw [← gain_mul (h.lives ..) (h.lives _ _ T)
      (fun _ _ => (h.linear K).coeff.continuous.continuousAt),
    step, gain_shift, eq, fderiv_comp _ ((h.foot_cd T).differentiable (by decide) _)
      ((h.foot_cd S).differentiable (by decide) _)]
  exact small_mul (gain_pos ..).le (gain_pos ..).le (norm_nonneg _)
    (norm_nonneg _) (ContinuousLinearMap.opNorm_comp_le ..)
    (ht _ (h.foot_bound S hx) j hj) ((hs x hx j hj).le.trans he)

lemma tests_periods {n m : ℕ}
    (hb : ∀ t x, B b (t + P, x) = B b (t, x))
    (ha : ∀ t x, A K a (t + P, x) = A K a (t, x))
    (ht : Tests b a (n * P) R K ε) (he : ε ≤ 1)
    (hm : 0 < m) (hn : n ∣ m) :
    Tests b a (m * P) R K ε := by
  have hb' x : Function.Periodic (fun t => B b (t, x)) (n * P) :=
    Function.Periodic.nat_mul (fun t => hb t x) _
  have ha' x : Function.Periodic (fun t => A K a (t, x)) (n * P) :=
    Function.Periodic.nat_mul (fun t => ha t x) _
  obtain ⟨k, rfl⟩ := hn
  have hk : 1 ≤ k := Nat.pos_of_mul_pos_left hm
  clear hm
  induction k, hk using Nat.le_induction with
  | base => rwa [mul_one]
  | succ k _ ih =>
    rw [Nat.mul_succ, Nat.cast_add, add_mul]
    exact h.tests_add (fun _ x => hb' x _) (fun _ x => ha' x _) ih ht he

end SphereTests

variable {ι : Type*} [TopologicalSpace ι]

/-- A continuous family of periodic models. -/
structure Family (v : ι → Q → X) (c : ι → Q → ℝ) (P : ℝ) (R : ℕ) : Prop where
  test : ∀ i, SphereTests (v i) (c i) P R
  b_period : ∀ i t x, B (v i) (t + P, x) = B (v i) (t, x)
  a_period : ∀ K i t x, A K (c i) (t + P, x) = A K (c i) (t, x)
  b_tends : ∀ i q, TendsCAt 1 (𝓝 i) (fun z => B (v z)) (B (v i)) q
  a_tends : ∀ K i q, TendsCAt 1 (𝓝 i) (fun z => A K (c z)) (A K (c i)) q

namespace Family

variable {v : ι → Q → X} {c : ι → Q → ℝ}
  (h : Family v c P R)

include h

lemma gain_tends (K T : ℝ) (i : ι) (x : X) :
    TendsCAt 1 (𝓝 i) (fun z => gain (B (v z)) (A K (c z)) 0 T)
      (gain (B (v i)) (A K (c i)) 0 T) x :=
  tends_gain_slice le_rfl (by decide) (h.test i).lives (h.b_tends i) (h.a_tends K i) 0 T x

lemma foot_tends (T : ℝ) (i : ι) (x : X) :
    TendsCAt 1 (𝓝 i) (fun z => foot (B (v z)) T) (foot (B (v i)) T) x :=
  tends_foot le_rfl (by decide) (h.test i).lives (h.b_tends i) T x

lemma tests_open {i : ι} (ht : Tests (v i) (c i) T R K ε) :
    ∀ᶠ z in 𝓝 i, Tests (v z) (c z) T R K ε := by
  unfold Tests at *
  simp_rw [← mem_closedBall_zero_iff] at ht ⊢
  refine (isCompact_closedBall 0 10).eventually_all fun x hx =>
    (finite_Icc ..).eventually_all.mpr fun j hj => ?_
  have g := (h.gain_tends K T i x).tendsto
  have d := ((h.foot_tends T i x).fderiv_right (m := 0) (by decide)).tendsto.norm
  exact (g.mul ((d.const_mul 2).pow j)).eventually (gt_mem_nhds (ht x hx j hj))

-- The factorial block eventually repeats any good shorter block;
-- that block stays good for larger damping and multiple periods,
-- also nearby in the parameter.

private lemma tests_local (i : ι) (he : 0 < ε) (he' : ε ≤ 1) :
    ∀ᶠ p : ℕ × ι in atTop ×ˢ 𝓝 i,
      Tests (v p.2) (c p.2) (p.1.factorial * P) R p.1 ε := by
  obtain ⟨n, hn, ht⟩ := ((eventually_gt_atTop 0).and ((h.test i).eventual_tests he)).exists
  obtain ⟨k, hk⟩ := ht.exists
  have hg : ∀ᶠ m : ℕ in atTop, k ≤ m :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop k)
  refine (((eventually_ge_atTop n).and hg).prod_mk (h.tests_open hk)).mono ?_
  rintro ⟨m, z⟩ ⟨⟨hm, hk'⟩, hz⟩
  exact (h.test z).tests_periods (h.b_period z) (h.a_period m z)
    ((h.test z).tests_mono (mul_pos (Nat.cast_pos.mpr hn) (h.test z).pos) hz hk')
    he' m.factorial_pos (Nat.dvd_factorial hn hm)

variable [CompactSpace ι]

/-- A compact family with pointwise sphere bunching has common
ambient block and damping. -/
theorem exists_tests (he : 0 < ε) (he' : ε ≤ 1) :
    ∃ n : ℕ, 0 < n ∧ ∃ K > 0, ∀ i, Tests (v i) (c i) (n * P) R K ε := by
  have h' : ∀ᶠ n : ℕ in atTop, ∀ i ∈ univ,
      Tests (v i) (c i) (n.factorial * P) R n ε :=
    isCompact_univ.eventually_all fun _ _ => h.tests_local _ he he'
  obtain ⟨n, hn, ht⟩ := ((eventually_gt_atTop 0).and h').exists
  exact ⟨_, n.factorial_pos, _, Nat.cast_pos.mpr hn, fun i => ht i (mem_univ _)⟩

/-- Small momentum scales, uniformly over a compact family. -/
lemma small_scale (T K : ℝ) :
    ∀ᶠ τ in 𝓝 (0 : ℝ), ∀ i, ∀ x ∈ Metric.closedBall 0 10,
      ‖τ‖ * ‖fderiv ℝ (gain (B (v i)) (A K (c i)) 0 T) x‖ <
        min (gain (B (v i)) (A K (c i)) 0 T x) (1 / 4) := by
  let m i := gain (B (v i)) (A K (c i)) 0 T
  suffices ∀ᶠ τ in 𝓝 (0 : ℝ), ∀ i ∈ univ, ∀ x ∈ Metric.closedBall 0 10,
    ‖τ‖ * ‖fderiv ℝ (m i) x‖ < min (m i x) (1 / 4) from
    this.mono fun _ e i => e i (mem_univ _)

  refine isCompact_univ.eventually_all fun i _ =>
    (isCompact_closedBall 0 10).eventually_all fun x _ => ?_
  let l := (𝓝 (0 : ℝ) ×ˢ 𝓝 i) ×ˢ 𝓝 x
  have ha : Tendsto (fun p => p.1.1) l (𝓝 (0 : ℝ)) := tendsto_fst.comp tendsto_fst
  have hb : Tendsto (fun p => (p.1.2, p.2)) l (𝓝 i ×ˢ 𝓝 x) :=
    (tendsto_snd.comp tendsto_fst).prodMk tendsto_snd
  have hm : TendsCAt 1 (𝓝 i) m (m i) x := h.gain_tends K T i x
  have hd := (hm.fderiv_right (m := 0) (by decide)).tendsto
  refine (ha.norm.mul (hd.comp hb).norm).eventually_lt
    ((hm.tendsto.comp hb).min tendsto_const_nhds) ?_
  rw [norm_zero, zero_mul]
  exact lt_min (gain_pos ..) (by positivity)

end Family

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Graph.HJ.Ambient
