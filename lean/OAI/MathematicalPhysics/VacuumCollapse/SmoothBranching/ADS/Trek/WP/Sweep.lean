module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricLocal
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Trek.WP.WP
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Ein.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDEPrincipalCalc
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealLinear

/-!
# Sweeping the outgoing leg: continuation setup

Preparations toward the Cauchy propagation lemma in `WP`.
We plan to use a periodic quasilinear wave system in swept
coordinates, running it until an extension criterion kicks in.
We need good starting data and prescribed coefficients *everywhere*.
The wave system will have forcing: in zones outside the problem
we arrange for the solution to be a known field. This will suffice,
thanks to the specific sweep used.

First we set up these ingredients (in ordinary coordinates):

* A `seed` metric, extending initial data.
* `post` and `fuel`: gauge and forcing.
* `harbor`, a region where we aimed to reproduce the seed.

In `harbor` the seed solves both gauge and forced reduced equations.
In `reach` (possible solution region for the truncated problems
of interest) we get precisely the wanted gauge, and zero forcing.
All with neighborhoods. The transition to zero forcing uses
the given vacuum solution patches.

Then we construct the sweep chart and analyze the Cauchy problem in
physical variables as solutions advance through swept regions;
we show how the a-priori estimate yields a bound for continuation.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Trek.WP

open scoped VacuumCollapse.Extensions.Matrix

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

sb_fix_matrix

@[expose] public section
noncomputable section

open SmoothBranching.Extensions
open scoped RealLinear

open _root_.Set _root_.Filter Past PDE PDE.Ein
open Past.LR (t)
open scoped _root_.ContDiff Real _root_.Matrix Topology Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

section

lemma Vacuum.transport {Λ : ℝ} {f g : Rep} {p}
    (h : Vacuum Λ g p) (he : f =ᶠ[𝓝 p] g) : Vacuum Λ f p := by
  filter_upwards [h, eventually_eventually_nhds.mpr he] with q hq heq
  rw [Coord.ricci_congr heq, heq.self_of_nhds, hq]

/-! ## Safe metrics -/

lemma safe_spec : 0 < safe ∧
    ∀ G : Mat 4 4, G.IsSymm → ‖G - eta 4‖ ≤ 2 * safe → Sliced G := by
  suffices h : ∃ r, 0 < r ∧
      ∀ G : Mat 4 4, G.IsSymm → ‖G - eta 4‖ ≤ 2 * r → Sliced G from
    Classical.epsilon_spec h
  obtain ⟨r, hr, h⟩ := Metric.mem_nhds_iff.mp (sliced_eta 4).eventually_symm
  refine ⟨r/3, by positivity, fun G hg hG => h ?_ hg⟩
  rw [Metric.mem_ball, dist_eq_norm]
  rlinear [hr, hG]

def vault : Set (Mat 4 4) :=
  {G | G.IsSymm ∧ ‖G - eta 4‖ ≤ safe}

lemma vault_eta : eta 4 ∈ vault :=
  ⟨isSymm_eta 4, by simpa only [sub_self, norm_zero] using safe_spec.1.le⟩

lemma vault_sliced {G} (h : G ∈ vault) : Sliced G :=
  safe_spec.2 G h.1 (by rlinear [h.2, safe_spec.1])

lemma vault_eq : vault = {G | G.IsSymm} ∩ Metric.closedBall (eta 4) safe := by
  ext G
  rw [mem_inter_iff, Metric.mem_closedBall, dist_eq_norm]; rfl

lemma vault_compact : IsCompact vault := by
  rw [vault_eq]
  exact (isCompact_closedBall ..).inter_left
    (isClosed_eq continuous_id.matrix_transpose continuous_id)

lemma vault_convex : Convex ℝ vault := by
  rw [vault_eq]
  refine Convex.inter ?_ (convex_closedBall ..)
  exact fun _ hx _ hy _ _ _ _ _ =>
    (Matrix.IsSymm.smul hx _).add (Matrix.IsSymm.smul hy _)

/-! ## Convergence lemmas -/

section

variable {I E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {l : Filter I} {x : V 4} {k : ℕ∞ω}

lemma tends_pd {f : I → V 4 → E} {g}
    (h : TendsCAt (k + 1) l f g x) (j : Fin 4) :
    TendsCAt k l (fun i => pd j (f i)) (pd j g) x :=
  (h.fderiv_right le_rfl).clm_apply tendsCAt_fixed

lemma tends_grad {f : I → V 4 → E} {g}
    (h : TendsCAt (k + 1) l f g x) :
    TendsCAt k l (fun i => grad (f i)) (grad g) x :=
  TendsCAt.pi (tends_pd h)

lemma tends_principal {a : I → Rep} {b} {f : I → V 4 → E} {g}
    (ha : TendsCAt k l a b x) (hf : TendsCAt (k + 1 + 1) l f g x) :
    TendsCAt k l (fun i p => wavePrincipal (a i p) (f i) p)
      (fun p => wavePrincipal (b p) g p) x :=
  TendsCAt.sum fun i _ => TendsCAt.sum fun j _ =>
    (ha.post (contDiffAt_id.matrix_elem i j)).smul (tends_pd (tends_pd hf j) i)

lemma tends_H {f : I → Rep} {g}
    (hf : TendsCAt (k + 1) l f g x) (hd : (g x).det ≠ 0) :
    TendsCAt k l (fun i => LR.H (f i)) (LR.H g) x :=
  ((hf.of_le le_self_add).prodMk (tends_grad hf)).post
    (gaugePrincipal_cd contDiffAt_id.fst contDiffAt_id.snd hd)

lemma tends_F (Λ : ℝ) {S : I → V 4 → Settings} {R} {f : I → Rep} {g}
    (hS : TendsCAt (k + 1) l S R x)
    (hf : TendsCAt (k + 1 + 1) l f g x) (hd : (g x).det ≠ 0) :
    TendsCAt k l (fun i => FΛ Λ (S i) (f i)) (FΛ Λ R g) x := by
  have h := hf.of_le le_self_add
  have d := ((hS.of_le le_self_add).prodMk (tends_grad hS)).prodMk
    ((h.of_le le_self_add).prodMk (tends_grad h))
  simp only [show FΛ Λ = _ from funext fun _ => funext fun _ => funext fun _ =>
    FΛ_wave ..]
  exact (tends_principal ((h.of_le le_self_add).post (contDiffAt_matrix_inv hd)) hf).sub
    (d.post (PΛ_cd Λ contDiffAt_id.fst.fst contDiffAt_id.fst.snd
      contDiffAt_id.snd.fst contDiffAt_id.snd.snd hd))

end

/-! ## Radial transitions -/

variable {p : V 4} {k : ℕ∞ω}

lemma cd_t : ContDiffAt ℝ k t p :=
  contDiffAt_apply _ _ _ _

lemma ct : Continuous t := continuous_apply 0

lemma cd_sp : ContDiffAt ℝ k sp p :=
  contDiffAt_pi.mpr fun _ => contDiffAt_apply _ _ _ _

lemma cs : Continuous (sp : V 4 → _) :=
  continuous_pi fun _ => continuous_apply _

lemma cu : Continuous u :=
  ct.sub (continuous_rad.comp cs)

open Real.smoothTransition
open Real renaming smoothTransition → st

lemma cd_st : ContDiff ℝ ∞ st := Real.smoothTransition.contDiff

lemma range_st (r : ℝ) : st r ∈ Icc (0 : ℝ) 1 :=
  ⟨nonneg _, le_one _⟩

def ramp (r : ℝ) (p : V 4) : ℝ := st (4 * (u p - r))

lemma ramp_eq_zero {r : ℝ} (h : u p ≤ r) : ramp r p = 0 :=
  zero_of_nonpos (by rlinear [h])

lemma ramp_eq_one {r : ℝ} (h : r + 1/4 ≤ u p) : ramp r p = 1 :=
  one_of_one_le (by rlinear [h])

lemma ramp_one {r : ℝ} (h : r + 1/4 < u p) : ∀ᶠ q in 𝓝 p, ramp r q = 1 :=
  (cu.continuousAt.eventually (lt_mem_nhds h)).mono fun _ hh => ramp_eq_one hh.le

lemma ramp_cd {r : ℝ} (h : r + 1/4 < t p) :
    ContDiffAt ℝ ∞ (ramp r) p := by
  by_cases he : sp p = 0
  · have h' : r + 1/4 < u p := by rwa [u, he, rad_zero, sub_zero]
    exact contDiffAt_const.congr_of_eventuallyEq (ramp_one h')
  · have hu := cd_t.sub ((contDiffAt_rad (k := ∞) he).comp p cd_sp)
    exact cd_st.contDiffAt.comp p (contDiffAt_const.mul (hu.sub contDiffAt_const))

/-! ## The seed -/

namespace Track
variable (s : Track)

/-- Part where the solution should coincide with the seed:
early times or still in the exterior. -/
def harbor (p : V 4) : Prop :=
  t p ≤ 1.05*s.a ∨ s.w p ≤ 0

/-- Sector wanted, with buffer. -/
def reach (p : V 4) : Prop :=
  1 ≤ u p ∧ s.φ p ≤ s.δ

/-- Safety condition at the edge. -/
def safeEdge (p : V 4) (G : Mat 4 4) : Prop :=
  s.φ p ∈ Icc (-1) s.δ → Forward G (grad s.φ p)

def patch (p : V 4) : ℝ :=
  ramp 2 p * st (1.2*s.a + 2 - t p) * st ((3.5*s.δ - 2*s.φ p)/s.δ)

def clay (p : V 4) : Mat 4 4 :=
  eta 4 + ramp 0.125 p • (s.e p - eta 4)

/-- Extended data throughout sweep. -/
def seed (f : Rep) (p : V 4) : Mat 4 4 :=
  s.clay p + s.patch p • (f p - s.clay p)

lemma nhds_interval {p : V 4} (h : t p ∈ s.interval) :
    ∀ᶠ q in 𝓝 p, t q ∈ s.interval :=
  ct.continuousAt.eventually (isOpen_Ioo.mem_nhds h)

variable {s}

lemma clay_agrees (h : 0.5 ≤ u p) :
    s.clay =ᶠ[𝓝 p] s.e := by
  filter_upwards [ramp_one (by rlinear [h] : 0.125 + 1/4 < u p)] with q hq
  rw [clay, hq, one_smul, add_sub_cancel]

lemma clay_flat (h : u p ≤ 0) :
    s.clay =ᶠ[𝓝 p] fun _ => eta 4 := by
  filter_upwards [cu.continuousAt.eventually
    (gt_mem_nhds (by rlinear [h] : u p < 0.125))] with q hq
  rw [clay, ramp_eq_zero hq.le, zero_smul, add_zero]

lemma unit_mul {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hy : y ∈ Icc (0 : ℝ) 1) : x * y ∈ Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg hx.1 hy.1, (mul_le_of_le_one_right hx.1 hy.2).trans hx.2⟩

lemma patch_range : s.patch p ∈ Icc (0 : ℝ) 1 :=
  unit_mul (unit_mul (range_st _) (range_st _)) (range_st _)

namespace Good
variable (h : s.Good k)
include h

lemma a_pos : 0 < s.a := by rlinear [h.late]
lemma ab : s.a ≤ s.b := by rlinear [h.late, h.later]

lemma sub_interval : Icc s.a s.b ⊆ s.interval := by
  intro _
  rlinear (expand := [interval]) [h.late, h.later]

lemma t_high (hp : t p ∈ s.interval) : 90 < t p := by rlinear [hp.1, h.late]

lemma top100 : k + 100 ≤ ∞ :=
  (add_le_add_left h.top _).trans (by decide)

lemma clay_good (hp : t p ∈ s.interval) :
    ContDiffAt ℝ (k + 100) s.clay p ∧ s.clay p ∈ vault := by
  rcases le_or_gt (u p) 0 with hu|hu
  · have hh := clay_flat (s := s) hu
    exact ⟨contDiffAt_const.congr_of_eventuallyEq hh,
      hh.eq_of_nhds.symm ▸ vault_eta⟩
  · obtain ⟨hc, he, hb⟩ := h.background p hp hu
    exact ⟨contDiffAt_const.add
      (((ramp_cd (by rlinear [h.t_high hp])).of_le h.top100).smul (hc.sub contDiffAt_const)),
      vault_convex.add_smul_sub_mem vault_eta ⟨he.isSymm, hb⟩ (range_st _)⟩

lemma patch_cd (hp : t p ∈ s.interval) :
    ContDiffAt ℝ ∞ s.patch p :=
  ((ramp_cd (by rlinear [h.t_high hp])).mul
    (cd_st.contDiffAt.comp p (contDiffAt_const.sub cd_t))).mul
      (cd_st.contDiffAt.comp p
        ((contDiffAt_const.sub (contDiffAt_const.mul (h.phase p hp).1)).div_const _))

lemma out_seed (hp : t p ∈ s.interval) (hs : p ∉ s.start) :
    ∀ᶠ q in 𝓝 p, ∀ f, s.seed f q = s.clay q := by
  suffices hz : ∀ᶠ q in 𝓝 p, s.patch q = 0 by
    filter_upwards [hz] with q hq f
    rw [seed, hq, zero_smul, add_zero]
  by_cases ht : 1.2*s.a + 2 < t p
  · filter_upwards [ct.continuousAt.eventually (lt_mem_nhds ht)] with q hq
    rw [patch, zero_of_nonpos (sub_nonpos.mpr hq.le), mul_zero, zero_mul]
  by_cases hu : u p < 2
  · filter_upwards [cu.continuousAt.eventually (gt_mem_nhds hu)] with q hq
    rw [patch, ramp_eq_zero hq.le, zero_mul, zero_mul]
  have hφ : 2*s.δ < s.φ p := by
    rlinear (expand := [start, early]) [hp.1, hs, ht, hu, h.late]
  filter_upwards [(h.phase p hp).1.continuousAt.eventually (lt_mem_nhds hφ)]
    with q hq
  rw [patch, zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by rlinear [hq, h.margin.1]) h.margin.1.le), mul_zero]

lemma seed_vault (hp : t p ∈ s.interval) {f : Rep} (hf : s.Initial k f) :
    s.seed f p ∈ vault := by
  have hc := (h.clay_good hp).2
  by_cases hs : p ∈ s.start
  · obtain ⟨_, he, hb⟩ := hf.regular p hs
    exact vault_convex.add_smul_sub_mem hc ⟨he.isSymm, hb⟩ patch_range
  rwa [(h.out_seed hp hs).self_of_nhds f]

lemma seed_tends (hp : t p ∈ s.interval)
    {I : Type} {l : Filter I} {f : I → Rep} {g : Rep}
    (hf : TendsCOn (k + 100) l f g s.start) :
    TendsCAt (k + 100) l (fun i => s.seed (f i)) (s.seed g) p := by
  have hc := (h.clay_good hp).1
  by_cases hs : p ∈ s.start
  · exact hc.tendsCAt.add (((h.patch_cd hp).of_le h.top100).tendsCAt.smul
      ((hf p hs).sub hc.tendsCAt))
  have he := h.out_seed hp hs
  exact hc.tendsCAt.congr ((tendsto_snd.eventually he).mono fun z hz => (hz (f z.1)).symm)
    (he.mono fun _ hz => (hz g).symm)

variable {f : Rep} (hf : s.Initial k f)
include hf
omit h in
lemma initial_tends :
    TendsCOn (k + 100) (pure ()) (fun _ => f) f s.start :=
  fun p hp => (hf.regular p hp).1.tendsCAt

lemma seed_cd (hp : t p ∈ s.interval) :
    ContDiffAt ℝ (k + 100) (s.seed f) p :=
  (h.seed_tends hp (initial_tends hf)).contDiffAt

lemma seed_slice (hp : t p ∈ s.interval) : Sliced (s.seed f p) :=
  vault_sliced (h.seed_vault hp hf)

lemma seed_outer (hp : t p ∈ s.interval) (hu : u p ≤ 3) :
    s.seed f =ᶠ[𝓝 p] s.clay := by
  by_cases hs : p ∈ s.start
  · have he : f =ᶠ[𝓝 p] s.clay :=
      (hf.collar p hs hu).trans (clay_agrees (by rlinear [hs.2.1])).symm
    filter_upwards [he] with q hq
    rw [seed, hq, sub_self, smul_zero, add_zero]
  exact (h.out_seed hp hs).mono fun _ hh => hh f

omit hf in
lemma in_start (hp : t p ∈ s.interval) (hr : s.reach p)
    (ht : t p ≤ 1.2*s.a) : p ∈ s.start := by
  rlinear (expand := [start, early, reach]) [hp.1, hr, ht, h.late, h.margin.1]

lemma seed_initial (hp : t p ∈ s.interval) (hr : s.reach p)
    (ht : t p ≤ 1.2*s.a) :
    s.seed f =ᶠ[𝓝 p] f := by
  rcases le_or_gt (u p) 3 with hu|hu
  · exact ((h.seed_outer hf hp hu).trans (clay_agrees (by rlinear [hr.1]))).trans
      (hf.collar p (h.in_start hp hr ht) hu).symm
  have ha : t p < 1.2*s.a + 1 := by rlinear [ht]
  have hd : s.φ p < 1.25*s.δ := by rlinear [hr.2, h.margin.1]
  filter_upwards [ramp_one (by rlinear [hu] : 2+1/4 < u p),
    ct.continuousAt.eventually (gt_mem_nhds ha),
    (h.phase p hp).1.continuousAt.eventually (gt_mem_nhds hd)] with q h1 h2 h3
  rw [seed, patch, h1, one_of_one_le (by rlinear [h2]),
    one_of_one_le ((le_div_iff₀ h.margin.1).mpr (by rlinear [h3])),
    one_mul, one_mul, one_smul, add_sub_cancel]

omit hf in
lemma marker_small (hp : t p ∈ s.interval) (hw : s.w p ≤ 0) : u p < 3 :=
  lt_of_not_ge fun hu => hw.not_gt ((h.marker p hp).2.2 hu)

lemma seed_marker (hp : t p ∈ s.interval) (hw : s.w p = 0) :
    DifferentiableAt ℝ s.w p ∧ Forward (s.seed f p) (grad s.w p) := by
  have hu := (h.marker_small hp hw.le).le
  have hw' : 2 < u p := lt_of_not_ge fun hh => (h.marker p hp).2.1 hh |>.ne hw
  rw [((h.seed_outer hf hp hu).trans (clay_agrees (by rlinear [hw']))).eq_of_nhds]
  exact h.marker_edge p hp hw

lemma seed_safe (hp : t p ∈ s.interval) (hk : s.harbor p) :
    s.safeEdge p (s.seed f p) := by
  intro hφ
  have hu : 4 < u p := lt_of_not_ge fun hh =>
    by rlinear [(h.phase p hp).2.2 hh, hφ]
  have hr : s.reach p := ⟨by rlinear [hu], hφ.2⟩
  have ht := hk.resolve_right (fun hw => by rlinear [h.marker_small hp hw, hu])
  have ht' : t p ≤ 1.2*s.a := by rlinear [ht, h.late]
  rw [(h.seed_initial hf hp hr ht').eq_of_nhds]
  exact hf.outflow p (h.in_start hp hr ht') hφ.1

end Good

/-! ## Gauge and forcing -/

variable (s) (f : Rep)

/-- Gauge settings. -/
def post (p : V 4) : Settings :=
  target (-(LR.H s.clay p + s.fade p • (LR.H (s.seed f) p - LR.H s.clay p)))

def own (p : V 4) : Settings :=
  target (-LR.H (s.seed f) p)

def heat (p : V 4) : Mat 4 4 :=
  FΛ s.Λ (s.own f) (s.seed f) p

/-- Prescribed reduced residual. -/
def fuel (p : V 4) : Mat 4 4 :=
  (1 + ramp 0.5 p * (s.fade p - 1)) • s.heat f p

lemma own_zero (p : V 4) : C (s.own f) (s.seed f) p = 0 := by
  rw [C, own, gauge_target]
  exact add_neg_cancel _

lemma target_cd : ContDiff ℝ k target :=
  contDiff_id.prodMk contDiff_const

lemma fade_cd : ContDiffAt ℝ ∞ s.fade p :=
  cd_st.contDiffAt.comp p (contDiffAt_const.sub
    (contDiffAt_const.mul (cd_t.div_const _)))

variable {s f}

lemma H_congr {f g : Rep} (h : f =ᶠ[𝓝 p] g) : LR.H f =ᶠ[𝓝 p] LR.H g := by
  filter_upwards [eventually_eventually_nhds.mpr h] with q hq
  rw [LR.H, LR.H, grad_congr hq, hq.self_of_nhds]

namespace Good
variable (h : s.Good k)
include h

lemma fade_early (ht : t p ≤ 1.05*s.a) : ∀ᶠ q in 𝓝 p, s.fade q = 1 := by
  have ha : t p < 1.1*s.a := by rlinear [ht, h.late]
  filter_upwards [ct.continuousAt.eventually (gt_mem_nhds ha)] with q hq
  exact one_of_one_le (by rlinear [(div_lt_iff₀ h.a_pos).mpr hq])

lemma fade_late (ht : 1.2*s.a < t p) : ∀ᶠ q in 𝓝 p, s.fade q = 0 := by
  filter_upwards [ct.continuousAt.eventually (lt_mem_nhds ht)] with q hq
  exact zero_of_nonpos (by rlinear [(lt_div_iff₀ h.a_pos).mpr hq])

lemma top12 : k + 12 ≤ ∞ :=
  (add_le_add_left h.top _).trans (by decide)

lemma prescription (hp : t p ∈ s.interval)
    {I : Type} {l : Filter I} {ff : I → Rep}
    (hf : s.Initial k f) (ht : TendsCOn (k + 100) l ff f s.start) :
    TendsCAt (k + 12) l (fun i => s.post (ff i)) (s.post f) p ∧
    TendsCAt (k + 12 + 1) l (fun i => s.own (ff i)) (s.own f) p ∧
    TendsCAt (k + 12) l (fun i => s.fuel (ff i)) (s.fuel f) p := by
  have hu : k + 12 + 1 + 1 ≤ k + 100 := by
    rw [add_assoc k, add_assoc k]
    exact add_le_add_right (by decide) k
  have hs := (h.seed_tends hp ht).of_le hu
  have hd := (h.seed_slice hf hp).det_ne
  have hc := h.clay_good hp
  have hh := tends_H hs hd
  have hg := tends_H (l := l) (hc.1.of_le ((le_self_add).trans hu)).tendsCAt
    (vault_sliced hc.2).det_ne
  have ha := (s.fade_cd (p := p)).of_le h.top12
  have ho := hh.neg.post target_cd.contDiffAt
  refine ⟨(hg.add (ha.tendsCAt.smul
    ((hh.of_le le_self_add).sub hg))).neg.post target_cd.contDiffAt, ho, ?_⟩
  exact ((contDiffAt_const.add (((ramp_cd
    (by rlinear [h.t_high hp])).of_le h.top12).mul
      (ha.sub contDiffAt_const))).tendsCAt).smul (tends_F _ ho hs hd)

lemma two : 2 ≤ k := (by decide : (2 : ℕ∞ω) ≤ 40).trans h.high

variable (hf : s.Initial k f)
include hf

lemma post_cd (hp : t p ∈ s.interval) : ContDiffAt ℝ (k + 12) (s.post f) p :=
  (h.prescription hp hf (initial_tends hf)).1.contDiffAt

lemma fuel_cd (hp : t p ∈ s.interval) : ContDiffAt ℝ (k + 12) (s.fuel f) p :=
  (h.prescription hp hf (initial_tends hf)).2.2.contDiffAt

lemma fuel_symm (hp : t p ∈ s.interval) : (s.fuel f p).IsSymm :=
  (FΛ_symm _ _ ((s.nhds_interval hp).mono fun _ hq =>
    (h.seed_slice hf hq).isSymm)).smul _

lemma heat_vacuum [Reduction] (hp : t p ∈ s.interval)
    (hv : Vacuum s.Λ (s.seed f) p) :
    ∀ᶠ q in 𝓝 p, s.heat f q = 0 := by
  filter_upwards [s.nhds_interval hp, hv] with q hq hric
  have hd := (h.prescription hq hf (initial_tends hf)).2.1.contDiffAt
  exact (ricci_iff s.Λ (hd.of_le le_add_self)
    ⟨(h.seed_cd hf hq).of_le (h.two.trans le_self_add),
      (s.nhds_interval hq).mono (fun _ hrs => (h.seed_slice hf hrs).isSymm),
      (h.seed_slice hf hq).det_ne⟩
    (Eventually.of_forall (s.own_zero f))).mp hric

lemma harbor_data [Reduction] (hp : t p ∈ s.interval) (hk : s.harbor p) :
    s.post f =ᶠ[𝓝 p] s.own f ∧ s.fuel f =ᶠ[𝓝 p] s.heat f := by
  rcases hk with ht|hw
  · constructor <;> filter_upwards [h.fade_early ht] with q hq
    · rw [post, hq, one_smul, add_sub_cancel]; rfl
    · rw [fuel, hq, sub_self, mul_zero, add_zero, one_smul]
  have hu := (h.marker_small hp hw).le
  have he := h.seed_outer hf hp hu
  constructor
  · filter_upwards [H_congr he] with q hq
    rw [post, own, hq, sub_self, smul_zero, add_zero]
  rcases lt_or_ge (u p) 0.5 with h0|h0
  · filter_upwards [cu.continuousAt.eventually (gt_mem_nhds h0)] with q hq
    rw [fuel, ramp_eq_zero hq.le, zero_mul, add_zero, one_smul]
  have hv := (h.exterior p hp (by rlinear [h0, hu])).transport (he.trans (clay_agrees h0))
  filter_upwards [h.heat_vacuum hf hp hv] with q hq
  rw [fuel, hq, smul_zero]

lemma harbor_C [Reduction] (hp : t p ∈ s.interval) (hk : s.harbor p) :
    C (s.post f) (s.seed f) =ᶠ[𝓝 p] 0 := by
  filter_upwards [(h.harbor_data hf hp hk).1] with q hq
  rw [C, hq, ← C, s.own_zero, Pi.zero_apply]

lemma harbor_F [Reduction] (hp : t p ∈ s.interval) (hk : s.harbor p) :
    FΛ s.Λ (s.post f) (s.seed f) =ᶠ[𝓝 p] s.fuel f := by
  obtain ⟨he, he'⟩ := h.harbor_data hf hp hk
  refine EventuallyEq.trans ?_ he'.symm
  exact (eventually_eventually_nhds.mpr he).mono fun _ hq => FΛ_congr _ hq .rfl

lemma reach_post (hp : t p ∈ s.interval) (hr : s.reach p) :
    ∀ᶠ q in 𝓝 p, s.post f q =
      target (-(LR.H s.e q + s.fade q • (LR.H f q - LR.H s.e q))) := by
  have he := H_congr (clay_agrees (s := s) (p := p) (by rlinear [hr.1]))
  rcases le_or_gt (t p) (1.2*s.a) with ht|ht
  · filter_upwards [he, H_congr (h.seed_initial hf hp hr ht)] with q hq hq'
    rw [post, hq, hq']
  · filter_upwards [he, h.fade_late ht] with q hq hq'
    rw [post, hq, hq', zero_smul, zero_smul]

lemma reach_fuel [Reduction] (hp : t p ∈ s.interval) (hr : s.reach p) :
    s.fuel f =ᶠ[𝓝 p] 0 := by
  rcases le_or_gt (t p) (1.2*s.a) with ht|ht
  · have hv := (hf.solution p (h.in_start hp hr ht)).transport (h.seed_initial hf hp hr ht)
    filter_upwards [h.heat_vacuum hf hp hv] with q hq
    rw [fuel, hq, smul_zero, Pi.zero_apply]
  · filter_upwards [ramp_one (by rlinear [hr.1] : 0.5+1/4 < u p),
      h.fade_late ht] with q hq hq'
    rw [fuel, hq, one_mul, add_sub_cancel, hq', zero_smul, Pi.zero_apply]

lemma seed_far (hp : t p ∈ s.interval) (hu : u p ≤ 0) :
    s.seed f =ᶠ[𝓝 p] fun _ => eta 4 :=
  (h.seed_outer hf hp (by rlinear [hu])).trans (clay_flat hu)

lemma post_far (hp : t p ∈ s.interval) (hu : u p ≤ 0) :
    s.post f =ᶠ[𝓝 p]
      fun _ => target (-gaugePrincipal (eta 4) 0) := by
  filter_upwards [H_congr (clay_flat (s := s) hu), H_congr (h.seed_far hf hp hu)] with q e e'
  rw [post, e, e', sub_self, smul_zero, add_zero, LR.H, grad_const]

lemma fuel_far [Reduction] (hp : t p ∈ s.interval) (hu : u p ≤ 0) :
    s.fuel f p =
      FΛ s.Λ (fun _ => target (-gaugePrincipal (eta 4) 0)) (fun _ => eta 4) 0 := by
  have hw := ((h.marker p hp).2.1 (by rlinear [hu])).le
  rw [← (h.harbor_F hf hp (.inr hw)).eq_of_nhds,
    FΛ_congr s.Λ (h.post_far hf hp hu) (h.seed_far hf hp hu)]
  exact (by simpa only [zero_add] using
    (FΛ_translate s.Λ _ _ p 0).symm)

end Good
end Track
end

/-!
## The sweep chart

A regular change of coordinates for solving the wave equation in
the leg Cauchy problem. We add a penalty to the time, growing with
the phase on the outflow collar. This confines the desired evolution:
by the time the solution has swept the target phase through top
time, points beyond the collar are still swept only to early times.
Moreover the truncations accessible to the a-priori estimates all
the way from the start work with this sweep.

We also dilate space to fit the periodic problem.

After checking properties of this chart, we analyze solutions in
the sweep via physical coordinates. We use domain-of-dependence
propagation from the prescribed initial data to show: agreement
with the seed in the harbor, vacuum solution on a truncation as
soon as it is swept, and a first-jet bound suitable for continuation.
See `Track.Voyage` below.
-/

lemma Forward.temporal {G d} (h : Forward G d) (hg : Sliced G) :
    (Cone.ofSlice G).temporal d := by
  apply (hg.good.temporal_or_neg h.1).resolve_right
  intro he
  have hk := hg.good.temporal_bil hg.temporal he
  rw [bil_neg_right] at hk
  exact h.2.not_ge (neg_nonpos.mp hk.le)

/-- Uniform speed bound for the vault. -/
def speed := (exists_uniform_speed vault_compact (fun _ => vault_sliced)).choose

lemma speed_pos : 0 < speed :=
  (exists_uniform_speed vault_compact (fun _ => vault_sliced)).choose_spec.1

lemma speed_bound {G} (h : G ∈ vault) {v} (ht : 0 < v 0) (hv : bil G v v < 0) :
    ‖v‖ ≤ speed * v 0 := by
  have hh := subset_of_mem_nhdsSet
    (exists_uniform_speed vault_compact (fun _ => vault_sliced)).choose_spec.2 h v hv.le
  rwa [abs_of_pos ht] at hh

/-- Jacobian in Jacobian-matrix convention. -/
def jacobian (Z : V 4 → V 4) (p : V 4) : Mat 4 4 :=
  .of fun i j => pd j Z p i

namespace Track
variable (s : Track)

open Real renaming smoothTransition → st
open Real.smoothTransition

def span := 100 * (s.b + speed * s.b)

def engage (t : ℝ) := s.b * st (t - s.a - 1)
def drag (c : ℝ) := st (c / s.δ)

def sweep (p : V 4) :=
  t p + s.engage (t p) * s.drag (s.φ p)

def chart (p : V 4) :=
  tx (s.sweep p) (s.span⁻¹ • sp p)

lemma chart_time (p) : t (s.chart p) = s.sweep p := rfl

lemma chart_space (p) : sp (s.chart p) = s.span⁻¹ • sp p := sp_tx ..

variable {s} {p : V 4} {k : ℕ∞ω}

lemma engage_cd : ContDiff ℝ ∞ s.engage :=
  contDiff_const.mul (cd_st.comp ((contDiff_id.sub contDiff_const).sub contDiff_const))

lemma drag_cd : ContDiff ℝ ∞ s.drag :=
  cd_st.comp (contDiff_id.div_const _)

lemma sweep_early (ht : t p ≤ s.a + 1) : s.sweep p = t p := by
  rw [sweep, engage, zero_of_nonpos (by rlinear [ht]), mul_zero, zero_mul, add_zero]

namespace Good
variable (h : s.Good k)
include h

lemma b_pos : 0 < s.b := h.a_pos.trans_le h.ab

lemma room : 100 * s.b ≤ s.span := by
  unfold span
  rlinear [mul_pos speed_pos h.b_pos]

lemma span_pos : 0 < s.span := by rlinear [h.room, h.b_pos]

lemma engage_nonneg (t) : 0 ≤ s.engage t :=
  mul_nonneg h.b_pos.le (nonneg _)

lemma engage_mono : Monotone s.engage :=
  fun _ _ ht => mul_le_mul_of_nonneg_left
    (Real.smoothTransition.monotone (by rlinear [ht])) h.b_pos.le

lemma drag_mono : Monotone s.drag :=
  fun _ _ hc => Real.smoothTransition.monotone (div_le_div_of_nonneg_right hc h.margin.1.le)

lemma drag_low {c} (hc : c ≤ 0) : s.drag c = 0 :=
  zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg hc h.margin.1.le)

lemma drag_high {c} (hc : s.δ ≤ c) : s.drag c = 1 :=
  one_of_one_le ((one_le_div h.margin.1).mpr hc)

lemma sweep_low (hp : s.φ p ≤ 0) : s.sweep p = t p := by
  rw [sweep, h.drag_low hp, mul_zero, add_zero]

lemma le_sweep : t p ≤ s.sweep p :=
  le_add_of_nonneg_right (mul_nonneg (h.engage_nonneg _) (nonneg _))

lemma sweep_mono {q} (ht : t q ≤ t p) (hc : s.φ q ≤ max 0 (s.φ p)) :
    s.sweep q ≤ s.sweep p := by
  rcases le_max_iff.mp hc with hc|hc
  · rw [h.sweep_low hc]
    exact ht.trans h.le_sweep
  · exact add_le_add ht (mul_le_mul (h.engage_mono ht)
      (h.drag_mono hc) (nonneg _) (h.engage_nonneg _))

lemma harbor_or_reach (hp : t p ∈ s.interval) (ht : s.sweep p ≤ s.b) :
    s.harbor p ∨ s.reach p := by
  rcases le_or_gt (u p) 1 with hu|hu
  · exact .inl (.inr ((h.marker p hp).2.1 (by rlinear [hu])).le)
  rcases le_or_gt (s.φ p) s.δ with hc|hc
  · exact .inr ⟨hu.le, hc⟩
  refine .inl (.inl ?_)
  by_contra! he
  rw [sweep, h.drag_high hc.le, mul_one, engage,
    one_of_one_le (by rlinear [h.late, he]), mul_one] at ht
  rlinear [ht, h.t_high hp]

lemma sweep_cd (hp : t p ∈ s.interval) : ContDiffAt ℝ ∞ s.sweep p :=
  cd_t.add ((engage_cd.contDiffAt.comp p cd_t).mul
    (drag_cd.contDiffAt.comp p (h.phase p hp).1))

lemma chart_cd (hp : t p ∈ s.interval) : ContDiffAt ℝ ∞ s.chart p :=
  (h.sweep_cd hp).tx (contDiffAt_const.fun_smul cd_sp)

lemma drag_active {c} (hc : deriv s.drag c ≠ 0) : c ∈ Icc 0 s.δ := by
  constructor
  · by_contra! he
    have h0 : s.drag =ᶠ[𝓝 c] fun _ => 0 :=
      (eventually_lt_nhds he).mono fun _ hh => h.drag_low hh.le
    exact hc (h0.deriv_eq.trans (deriv_const ..))
  · by_contra! he
    have h1 : s.drag =ᶠ[𝓝 c] fun _ => 1 :=
      (eventually_gt_nhds he).mono fun _ hh => h.drag_high hh.le
    exact hc (h1.deriv_eq.trans (deriv_const ..))

lemma sweep_grad (hp : t p ∈ s.interval) :
    ∃ a b : ℝ, 0 < a ∧ 0 ≤ b ∧
      (b ≠ 0 → s.φ p ∈ Icc 0 s.δ) ∧
      grad s.sweep p = a • (Pi.single 0 1 : V 4) + b • grad s.φ p := by
  refine ⟨1 + s.drag (s.φ p) * deriv s.engage (t p),
    s.engage (t p) * deriv s.drag (s.φ p),
    add_pos_of_pos_of_nonneg one_pos (mul_nonneg (nonneg _) h.engage_mono.deriv_nonneg),
    mul_nonneg (h.engage_nonneg _) h.drag_mono.deriv_nonneg,
    fun hb => h.drag_active (right_ne_zero_of_mul hb), ?_⟩
  have ht : DifferentiableAt ℝ t p := (cd_t (k := ∞)).differentiableAt (by decide)
  have hg := (h.phase p hp).1.differentiableAt (by decide)
  have h1 := engage_cd (s := s) |>.differentiable (by decide) (t p)
  have h2 := drag_cd (s := s) |>.differentiable (by decide) (s.φ p)
  have he : grad t p = Pi.single 0 1 := by
    funext i
    change pd i (fun q => q 0) p = _
    simp only [pd_proj, Pi.single_apply, eq_comm]
  change grad (fun q => t q + s.engage (t q) • s.drag (s.φ q)) p = _
  have hu : DifferentiableAt ℝ (fun q => s.engage (t q)) p := h1.comp p ht
  have hv : DifferentiableAt ℝ (fun q => s.drag (s.φ q)) p := h2.comp p hg
  have hd : DifferentiableAt ℝ (fun q => s.engage (t q) • s.drag (s.φ q)) p := hu.smul hv
  rw [grad_add ht hd, grad_smul hu hv,
    grad_comp_deriv h1 ht, grad_comp_deriv h2 hg, he]
  funext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

lemma sweep_temporal (hp : t p ∈ s.interval)
    {G} (hg : Sliced G) (he : s.safeEdge p G) :
    (Cone.ofSlice G).temporal (grad s.sweep p) := by
  obtain ⟨a, b, ha, hb, hb', eq⟩ := h.sweep_grad hp
  rw [eq]
  rcases hb.eq_or_lt with h0|hb0
  · rw [← h0, zero_smul, add_zero]
    exact hg.temporal.smul ha
  · exact (hg.temporal.smul ha).add
      (((he (by rlinear [hb' hb0.ne'])).temporal hg).smul hb0)

lemma sweep_pd (hp : t p ∈ s.interval) : 0 < pd 0 s.sweep p := by
  obtain ⟨a, b, ha, hb, hb', eq⟩ := h.sweep_grad hp
  change 0 < grad s.sweep p 0
  rw [eq, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
  refine add_pos_of_pos_of_nonneg ha ?_
  rcases hb.eq_or_lt with h0|hb0
  · rw [← h0, zero_smul]; exact le_rfl
  · exact mul_nonneg hb ((h.phase p hp).2.1 (hb' hb0.ne'))

lemma sweep_deriv (x : V 3) {t} (ht : t ∈ s.interval) :
    HasDerivAt (fun u => s.sweep (tx u x)) (pd 0 s.sweep (tx t x)) t :=
  hasDerivAt_tx_left ((h.sweep_cd (p := tx t x) ht).differentiableAt (by decide))

lemma sweep_strict (x : V 3) : StrictMonoOn (fun t => s.sweep (tx t x)) s.interval :=
  strictMonoOn_of_deriv_pos (convex_Ioo ..)
    (fun _ ht => (h.sweep_deriv x ht).continuousAt.continuousWithinAt)
    (fun _ ht => (h.sweep_deriv x (interior_subset ht)).deriv.symm ▸
      h.sweep_pd (interior_subset ht))

lemma chart_inj : InjOn s.chart {p | t p ∈ s.interval} := by
  intro p hp q hq e
  have ex := congrArg sp e
  rw [chart_space, chart_space] at ex
  have es := smul_right_injective _ (inv_ne_zero h.span_pos.ne') ex
  have et : p 0 = q 0 := by
    refine (h.sweep_strict (sp p)).injOn hp hq ?_
    unfold LR.t
    rw [tx_sp, es, tx_sp]
    exact congrArg t e
  rw [← tx_sp p, et, es, tx_sp]

lemma sweep_surj (x : V 3) {u} (hu : u ∈ s.interval) :
    ∃ t ∈ s.interval, s.sweep (tx t x) = u := by
  rcases le_or_gt u s.a with ha|ha
  · exact ⟨u, hu, sweep_early (by change u ≤ _; rlinear [ha])⟩
  have hs : Icc s.a u ⊆ s.interval := by
    intro _
    rlinear (expand := [interval]) [h.a_pos, hu.2]
  have h0 : s.sweep (tx s.a x) = s.a := sweep_early (by change s.a ≤ _; rlinear)
  have hm : u ∈ Icc (s.sweep (tx s.a x)) (s.sweep (tx u x)) :=
    ⟨h0.trans_le ha.le, h.le_sweep (p := tx u x)⟩
  obtain ⟨t, ht, he⟩ := intermediate_value_Icc ha.le
    (fun _ ht => (h.sweep_deriv x (hs ht)).continuousAt.continuousWithinAt) hm
  exact ⟨t, hs ht, he⟩

lemma chart_surj (z : V 4) (hz : t z ∈ s.interval) :
    ∃ p, t p ∈ s.interval ∧ s.chart p = z := by
  obtain ⟨u, hu, he⟩ := h.sweep_surj (s.span • sp z) hz
  refine ⟨tx u (s.span • sp z), hu, ?_⟩
  rw [chart, he, sp_tx, inv_smul_smul₀ h.span_pos.ne']
  exact tx_sp z

end Good

def pull (s : Track) : V 4 → V 4 :=
  Function.invFunOn s.chart {p | t p ∈ s.interval}

namespace Good
variable (h : s.Good k)
include h

lemma pull_chart (hp : t p ∈ s.interval) :
    s.pull (s.chart p) = p :=
  h.chart_inj.leftInvOn_invFunOn hp

lemma pull_spec {z} (hz : t z ∈ s.interval) :
    t (s.pull z) ∈ s.interval ∧ s.chart (s.pull z) = z := by
  obtain ⟨p, hp, rfl⟩ := h.chart_surj z hz
  rw [h.pull_chart hp]; exact ⟨hp, rfl⟩

lemma jacobian_time (hp : t p ∈ s.interval) :
    jacobian s.chart p 0 = grad s.sweep p :=
  funext fun _ => (pd_apply ((h.chart_cd hp).differentiableAt (by decide)) 0).symm

lemma jacobian_space (hp : t p ∈ s.interval) (i : Fin 3) (j : Fin 4) :
    jacobian s.chart p i.succ j = if i.succ = j then s.span⁻¹ else 0 := by
  rw [jacobian, Matrix.of_apply, ← pd_apply ((h.chart_cd hp).differentiableAt (by decide))]
  change pd j (fun q => s.span⁻¹ • q i.succ) p = _
  rw [pd_fun_const_smul, pd_proj]
  split
  · exact mul_one _
  · exact mul_zero _

lemma chart_det (hp : t p ∈ s.interval) : (jacobian s.chart p).det ≠ 0 := by
  have ht : (jacobian s.chart p).BlockTriangular id := by
    intro i j e
    change j < i at e
    cases i using Fin.cases
    · exact (e.not_ge (Fin.zero_le _)).elim
    · rw [h.jacobian_space hp, ite_eq_right e.ne']
  rw [Matrix.det_of_isUpperTriangular ht]
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  cases i using Fin.cases with
  | zero => rw [h.jacobian_time hp]; exact (h.sweep_pd hp).ne'
  | succ i => rw [h.jacobian_space hp, ite_eq_left rfl]; exact inv_ne_zero h.span_pos.ne'

lemma pull_cd_chart (hp : t p ∈ s.interval) :
    ContDiffAt ℝ ∞ s.pull (s.chart p) := by
  have hd : (fderiv ℝ s.chart p).det ≠ 0 :=
    (LinearMap.det_toMatrix' (fderiv ℝ s.chart p).toLinearMap).symm.trans_ne (h.chart_det hp)
  let e := (fderiv ℝ s.chart p).toContinuousLinearEquivOfDetNeZero hd
  have hc := h.chart_cd hp
  have hn : (∞ : ℕ∞ω) ≠ 0 := by decide
  have he : HasFDerivAt s.chart (e : _ →L[ℝ] _) p :=
    (hc.differentiableAt hn).hasFDerivAt
  have hs := hc.hasStrictFDerivAt' he hn
  refine (hc.to_localInverse he hn).congr_of_eventuallyEq ?_
  rw [← hs.map_nhds_eq_of_equiv]
  apply eventually_map.mpr
  filter_upwards [s.nhds_interval hp, hs.eventually_left_inverse] with q hq hi
  exact (h.pull_chart hq).trans hi.symm

lemma pull_cd {z} (hz : t z ∈ s.interval) :
    ContDiffAt ℝ ∞ s.pull z :=
  (h.pull_spec hz).2 ▸ h.pull_cd_chart (h.pull_spec hz).1

lemma chart_distance :
    ‖sp (s.chart p)‖ = ‖sp p‖ / s.span := by
  rw [chart_space, norm_smul, norm_inv, Real.norm_of_nonneg h.span_pos.le,
    inv_mul_eq_div]

end Good
end Track

/-! ## Sweep continuation setup

Now we prove the geometric/propagation part of the existence
argument: what we know as the sweep advances, given local
evolution with the provisional metric-domain conditions.
-/

namespace Track
variable (s : Track)

/-- Current arena, given the interval of sweep times J. -/
def zone (J : Set ℝ) : Set (V 4) :=
  {p | t p ∈ s.interval ∧ s.sweep p ∈ J ∧ ‖sp p‖ < 0.8*s.span}

/-- Sweep solution with reduced forcing. -/
structure Voyage (k : ℕ∞ω) (f : Rep) (J : Set ℝ) (g : Rep) : Prop where
  good : s.Good k
  initial : s.Initial k f
  openJ : IsOpen J
  sub : J ⊆ s.interval
  connected : J.OrdConnected
  start : s.a ∈ J
  regular : ∀ p ∈ s.zone J, ContDiffAt ℝ k g p
  sliced : ∀ p ∈ s.zone J, Sliced (g p)
  edge : ∀ p ∈ s.zone J, s.safeEdge p (g p)
  residual : ∀ p ∈ s.zone J, FΛ s.Λ (s.post f) g p = s.fuel f p
  data : ∀ p ∈ s.zone J, t p = s.a →
    g p = s.seed f p ∧ pd 0 g p = pd 0 (s.seed f) p

/-- Sweep truncation for the harbor comparison. -/
def bank (T : ℝ) : Set (V 4) :=
  {p | t p ∈ Icc s.a T ∧
    ‖sp p‖ + speed * t p ≤ 0.7*s.span ∧
    s.sweep p ≤ T ∧ s.harbor p}

variable {s} {p : V 4} {k : ℕ∞ω} {T : ℝ}

/-! ## Compactness and causal steps -/

lemma back_tends (p v : V 4) :
    Tendsto (fun r : ℝ => p - r • v) (𝓝[>] 0) (𝓝 p) := by
  have h : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  simpa only [zero_smul, sub_zero] using
    (tendsto_const_nhds (x := p)).sub (h.smul (tendsto_const_nhds (x := v)))

lemma back_time {a} {v : V 4} (ht : 0 < v 0)
    (ha : a < t p) (hp : t p ≤ T) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, t (p-r • v) ∈ Icc a T := by
  filter_upwards [self_mem_nhdsWithin,
    (back_tends p v).eventually (ct.continuousAt.eventually (lt_mem_nhds ha))]
    with r hr hh
  exact ⟨hh.le, (sub_le_self _ (mul_pos hr ht).le).trans hp⟩

lemma back_temporal {F : V 4 → ℝ} {G}
    (hd : DifferentiableAt ℝ F p)
    (ht : (Cone.ofSlice G).temporal (grad F p)) (hg : Sliced G)
    {v : V 4} (hv : (Cone.ofSlice G).time v) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, F (p-r • v) < F p := by
  have he := hg.good.temporal_dot_pos ht hv
  rw [grad_dot] at he
  have hl : HasDerivAt (fun r : ℝ => p-r • v) (-v) 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_sub p
  have hs := (hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 hl
    (by rw [zero_smul, sub_zero])).tendsto_slope_zero_right
  rw [map_neg] at hs
  filter_upwards [hs.eventually (gt_mem_nhds (neg_lt_zero.mpr he)), self_mem_nhdsWithin]
    with r hr hr'
  simp only [Function.comp_apply, zero_add, zero_smul, sub_zero, smul_eq_mul] at hr
  exact sub_neg.mp (neg_of_mul_neg_right hr (inv_pos.mpr hr').le)

lemma compact_region {K : Set (V 4)} (B : ℝ)
    (h : IsClosed K)
    (hb : ∀ p ∈ K, |t p| ≤ B ∧ ‖sp p‖ ≤ B) :
    IsCompact K := by
  refine (isCompact_closedBall (0 : V 4) B).of_isClosed_subset h (fun p hp => ?_)
  rw [Metric.mem_closedBall, dist_zero_right, ← tx_sp p, norm_tx]
  exact max_le (hb p hp).1 (hb p hp).2

namespace Good
variable (h : s.Good k)
include h

lemma span_bounds (hp : t p ∈ s.interval) :
    |t p| ≤ s.span ∧ 0 < speed * t p ∧ speed * t p < 0.1*s.span := by
  have hb := mul_lt_mul_of_pos_left hp.2 speed_pos
  rw [← mul_div_assoc, mul_left_comm] at hb
  refine ⟨by rlinear [hp.1, hp.2, h.late, h.room],
    mul_pos speed_pos (by rlinear [h.t_high hp]), ?_⟩
  unfold span
  rlinear [hb, h.b_pos, mul_pos speed_pos h.b_pos]

lemma harbor_limit (hp : t p ∈ s.interval)
    (he : ∃ᶠ q in 𝓝 p, s.harbor q) :
    s.harbor p := by
  rcases frequently_or_distrib.mp he with he|he
  · exact .inl (le_of_tendsto_of_tendsto_of_frequently
      (ct.tendsto p) tendsto_const_nhds he)
  · exact .inr (le_of_tendsto_of_tendsto_of_frequently
      (h.marker p hp).1 tendsto_const_nhds he)

lemma sub_interval' (ht : T ∈ s.interval) : Icc s.a T ⊆ s.interval :=
  fun _ hp => ⟨(by rlinear [hp.1, h.late]), hp.2.trans_lt ht.2⟩

lemma bank_compact (ht : T ∈ s.interval) : IsCompact (s.bank T) := by
  refine compact_region s.span (isClosed_iff_frequently.mpr ?_) ?_
  · intro p he
    have hp := isClosed_Icc.mem_of_frequently_of_tendsto (he.mono fun _ hh => hh.1)
      (ct.tendsto p)
    have hi := h.sub_interval' ht hp
    refine ⟨hp, le_of_tendsto_of_tendsto_of_frequently
      ((cs.tendsto p).norm.add (tendsto_const_nhds.mul (ct.tendsto p)))
      tendsto_const_nhds (he.mono fun _ hh => hh.2.1),
      le_of_tendsto_of_tendsto_of_frequently (h.sweep_cd hi).continuousAt
        tendsto_const_nhds (he.mono fun _ hh => hh.2.2.1),
      h.harbor_limit hi (he.mono fun _ hh => hh.2.2.2)⟩
  · intro p hp
    obtain ⟨hb, hb', -⟩ := h.span_bounds (h.sub_interval' ht hp.1)
    exact ⟨hb, by rlinear [hp.2.1, hb', h.span_pos]⟩

lemma bank_depends (ht : T ∈ s.interval) {f} (hf : s.Initial k f) :
    Depends (s.seed f) (s.bank T) {p | t p = s.a} := by
  apply Depends.forward (h.bank_compact ht)
  rintro p ⟨hp, hb, hs, hk⟩
  rcases hp.1.eq_or_lt with he|ha
  · exact .inr he.symm
  left
  intro v hv0 hv
  have hi := h.sub_interval' ht hp
  have hg := h.seed_slice hf hi
  have hsw := h.sweep_temporal hi hg (h.seed_safe hf hi hk)
  have hvt : (Cone.ofSlice (s.seed f p)).time v := ⟨hv, hv0⟩
  have hk' : ∀ᶠ r : ℝ in 𝓝[>] 0, s.harbor (p-r • v) := by
    rcases hk with h0|hw
    · exact (back_time hv0 ha h0).mono fun _ hh => .inl hh.2
    rcases hw.eq_or_lt with he|he
    · have ⟨hd, hf'⟩ := h.seed_marker hf hi he
      exact (back_temporal hd (hf'.temporal hg) hg hvt).mono
        fun _ hh => .inr (hh.le.trans hw)
    · exact ((back_tends p v).eventually
        ((h.marker p hi).1.eventually (gt_mem_nhds he))).mono fun _ hh => .inr hh.le
  filter_upwards [hk', back_time hv0 ha hp.2,
    back_temporal ((h.sweep_cd hi).differentiableAt (by decide)) hsw hg hvt,
    self_mem_nhdsWithin] with r hk' hp' hs' hr
  refine ⟨hp', ?_, hs'.le.trans hs, hk'⟩
  have hr0 : 0 < r := hr
  rw [sp_sub, sp_smul, show t (p-r • v) = t p - r*(v 0) from rfl,
    mul_sub, mul_left_comm speed r]
  have hsp := (norm_sp_le v).trans (speed_bound (h.seed_vault hi hf) hv0 hv)
  have hv' := norm_sub_le (sp p) (r • sp v)
  rw [norm_smul, Real.norm_of_nonneg hr0.le] at hv'
  rlinear [hv', hb, mul_le_mul_of_nonneg_left hsp hr0.le]

end Good

/-! ## Propagation in harbor -/

def inner (s : Track) (J : Set ℝ) (p : V 4) : Prop :=
  t p ∈ s.interval ∧ s.sweep p ∈ J ∧ ‖sp p‖ < 0.6*s.span

variable {f g : Rep} {J : Set ℝ}

namespace Voyage
variable (v : s.Voyage k f J g)
include v

lemma zone_inner (hp : s.inner J p) : p ∈ s.zone J :=
  ⟨hp.1, hp.2.1, by rlinear [hp.2.2, v.good.span_pos]⟩

lemma inner_nhds (hp : s.inner J p) : ∀ᶠ q in 𝓝 p, s.inner J q :=
  (s.nhds_interval hp.1).and
    (((v.good.sweep_cd hp.1).continuousAt.eventually (v.openJ.mem_nhds hp.2.1)).and
      ((cs.tendsto p).norm.eventually (gt_mem_nhds hp.2.2)))

lemma zone_nhds (hp : p ∈ s.zone J) : ∀ᶠ q in 𝓝 p, q ∈ s.zone J :=
  (s.nhds_interval hp.1).and
    (((v.good.sweep_cd hp.1).continuousAt.eventually (v.openJ.mem_nhds hp.2.1)).and
      ((cs.tendsto p).norm.eventually (gt_mem_nhds hp.2.2)))

lemma zone_bank (ht : T ∈ J) : s.bank T ⊆ s.zone J := by
  intro p hp
  have hi := v.good.sub_interval' (v.sub ht) hp.1
  exact ⟨hi, v.connected.out v.start ht ⟨hp.1.1.trans v.good.le_sweep, hp.2.2.1⟩,
    by rlinear [hp.2.1, (v.good.span_bounds hi).2.1, v.good.span_pos]⟩

lemma seed_cd (hp : p ∈ s.zone J) : ContDiffAt ℝ 2 (s.seed f) p :=
  (v.good.seed_cd v.initial hp.1).of_le (v.good.two.trans le_self_add)

lemma post_cd (hp : p ∈ s.zone J) : ContDiffAt ℝ 2 (s.post f) p :=
  (v.good.post_cd v.initial hp.1).of_le (v.good.two.trans le_self_add)

lemma resid_germ (hp : p ∈ s.zone J) :
    FΛ s.Λ (s.post f) g =ᶠ[𝓝 p] s.fuel f :=
  (v.zone_nhds hp).mono v.residual

variable [Reduction] [Evolution]

lemma bottom (hp : p ∈ s.zone J) (he : t p = s.a) :
    g =ᶠ[𝓝 p] s.seed f := by
  suffices aux : ∀ x, tx s.a x ∈ s.zone J → g =ᶠ[𝓝 (tx s.a x)] s.seed f by
    have eq : tx s.a (sp p) = p := by rw [← he]; exact tx_sp p
    exact eq ▸ aux _ (eq.symm ▸ hp)
  intro x hx
  have hk : s.harbor (tx s.a x) := .inl (by change s.a ≤ _; rlinear [v.good.late])
  have hd := ((continuous_const.tx continuous_id').tendsto x).eventually
    (v.zone_nhds hx)
  exact Evolution.unique_germ s.Λ (v.post_cd hx)
    ((v.regular _ hx).of_le v.good.two) (v.seed_cd hx)
    ((v.zone_nhds hx).mono v.sliced)
    ((v.zone_nhds hx).mono fun _ hq => v.good.seed_slice v.initial hq.1)
    ((v.resid_germ hx).trans (v.good.harbor_F v.initial hx.1 hk).symm)
    (hd.mono fun _ hq => (v.data _ hq rfl).1)
    (hd.mono fun _ hq => (v.data _ hq rfl).2)

lemma harbor_jet (hp : s.inner J p) (ha : s.a ≤ t p) (hk : s.harbor p) :
    s.seed f p = g p ∧ grad (s.seed f) p = grad g p := by
  have hb : p ∈ s.bank (s.sweep p) :=
    ⟨⟨ha, v.good.le_sweep⟩, by rlinear [hp.2.2, (v.good.span_bounds hp.1).2.2],
      le_rfl, hk⟩
  have z := v.zone_bank hp.2.1
  exact Evolution.unique s.Λ
    (fun _ hq => v.post_cd (z hq))
    (fun _ hq => v.seed_cd (z hq))
    (fun _ hq => (v.regular _ (z hq)).of_le v.good.two)
    (fun _ hq => v.good.seed_slice v.initial (z hq).1)
    (fun _ hq => v.sliced _ (z hq))
    (fun _ hq =>
      ((v.good.harbor_F v.initial (z hq).1 hq.2.2.2).eq_of_nhds.trans
        (v.residual _ (z hq)).symm))
    (v.good.bank_depends (v.sub hp.2.1) v.initial)
    (fun _ hq =>
      have e := (v.bottom (z hq.1) hq.2).symm
      ⟨e.eq_of_nhds, grad_congr e⟩) p hb

lemma collar (hp : s.inner J p) (ha : s.a ≤ t p) (hu : u p ≤ 2) :
    g =ᶠ[𝓝 p] s.seed f := by
  rcases ha.eq_or_lt with he|he
  · exact v.bottom (v.zone_inner hp) he.symm
  · obtain ⟨hc, hm, -⟩ := v.good.marker p hp.1
    filter_upwards [v.inner_nhds hp,
      ct.continuousAt.eventually (lt_mem_nhds he),
      hc.eventually (gt_mem_nhds (hm hu))] with q hq ht hw
    exact (v.harbor_jet hq ht.le (.inr hw.le)).1.symm

end Voyage

/-! ## The truncated problems -/

lemma past_iff {c} :
    p ∈ s.past T c ↔ t p ∈ Icc s.a T ∧ 1 ≤ u p ∧ s.φ p ≤ c := by
  rlinear (expand := [past, LR.region, u])

lemma past_reach {c} (hp : p ∈ s.past T c) (hc : c ≤ s.δ) : s.reach p :=
  ⟨(past_iff.mp hp).2.1, hp.2.trans hc⟩

lemma Good.past_compact (h : s.Good k) (ht : T ∈ s.interval) (c : ℝ) :
    IsCompact (s.past T c) := by
  refine compact_region s.span (isClosed_iff_frequently.mpr ?_) ?_
  · intro p he
    simp only [past_iff] at he ⊢
    have hp := isClosed_Icc.mem_of_frequently_of_tendsto (he.mono fun _ hh => hh.1)
      (ct.tendsto p)
    have hi := h.sub_interval' ht hp
    exact ⟨hp, le_of_tendsto_of_tendsto_of_frequently tendsto_const_nhds
      (cu.tendsto p) (he.mono fun _ hh => hh.2.1),
      le_of_tendsto_of_tendsto_of_frequently (h.phase p hi).1.continuousAt
        tendsto_const_nhds (he.mono fun _ hh => hh.2.2)⟩
  · intro p hp
    have hb := (h.span_bounds (h.sub_interval' ht hp.1.1)).1
    rlinear [hp.1.2, norm_le_rad (sp p), hb]

namespace Voyage
variable [Reduction] [Evolution]

lemma solves (v : s.Voyage k f J g) (ht : T ∈ s.interval) {c} (hc : c ∈ Icc 0 s.δ)
    (hs : MapsTo s.sweep (s.past T c) J) :
    s.Solves k f g T c := by
  have h := v.good
  have i {p} (hp : p ∈ s.past T c) := h.sub_interval' ht hp.1.1
  have hi {p} (hp : p ∈ s.past T c) : s.inner J p :=
    ⟨i hp, hs hp, by rlinear [hp.1.2, norm_le_rad (sp p), (i hp).2, h.room, h.b_pos]⟩
  have z {p} (hp : p ∈ s.past T c) := v.zone_inner (hi hp)
  have hr {p} (hp : p ∈ s.past T c) := past_reach hp hc.2
  let B := {q | t q ≤ s.a} ∪ {q | u q ≤ 1}
  have hB : IsClosed B :=
    (isClosed_le ct continuous_const).union (isClosed_le cu continuous_const)
  have step : ∀ p ∈ s.past T c, p ∉ B → PastStep g (s.past T c) p := by
    intro p hp hb w hw0 hw
    have ha : s.a < t p := lt_of_not_ge (fun hh => hb (.inl hh))
    have hu : 1 < u p := lt_of_not_ge (fun hh => hb (.inr hh))
    have hd := (h.phase p (i hp)).1
    have hs : ∀ᶠ r : ℝ in 𝓝[>] 0, s.φ (p-r • w) ≤ c := by
      rcases hp.2.eq_or_lt with he|he
      · have hg := v.sliced _ (z hp)
        have hf := v.edge _ (z hp) (by rlinear [he, hc])
        exact (back_temporal (hd.differentiableAt (by decide)) (hf.temporal hg)
          hg (v := w) ⟨hw, hw0⟩).mono fun _ hh => hh.le.trans he.le
      · exact ((back_tends p w).eventually
          (hd.continuousAt.eventually (gt_mem_nhds he))).mono fun _ hh => hh.le
    filter_upwards [hs, back_time hw0 ha hp.1.1.2,
      (back_tends p w).eventually (cu.continuousAt.eventually (lt_mem_nhds hu))]
      with r hq ht hu
    exact past_iff.mpr ⟨ht, hu.le, hq⟩
  have bc : ∀ p ∈ s.past T c ∩ B, C (s.post f) g =ᶠ[𝓝 p] 0 := by
    rintro p ⟨hp, hb⟩
    have he : s.harbor p ∧ g =ᶠ[𝓝 p] s.seed f := by
      rcases hb with ha|hu
      · change t p ≤ _ at ha
        exact ⟨.inl (by rlinear [ha, h.late]), v.bottom (z hp) (ha.antisymm hp.1.1.1)⟩
      · have hu2 : u p ≤ 2 := hu.trans (by norm_num)
        exact ⟨.inr ((h.marker p (i hp)).2.1 hu2).le, v.collar (hi hp) hp.1.1.1 hu2⟩
    refine EventuallyEq.trans ?_ (h.harbor_C v.initial (i hp) he.1)
    exact (eventually_eventually_nhds.mpr he.2).mono fun _ hq => C_congr .rfl hq
  have hn := Evolution.vanish_nhds s.Λ (h.past_compact ht c) hB
    (fun _ hp => v.post_cd (z hp))
    (fun _ hp => (v.regular _ (z hp)).of_le ((by decide : (3 : ℕ∞ω) ≤ 40).trans h.high))
    (fun _ hp => (v.zone_nhds (z hp)).mono v.sliced)
    (fun _ hp => (v.resid_germ (z hp)).trans (h.reach_fuel v.initial (i hp) (hr hp)))
    step bc
  constructor
  · exact fun _ hp => (v.zone_nhds (z hp)).mono fun _ hq => ⟨v.regular _ hq, v.sliced _ hq⟩
  · exact fun _ hp => (hn _ hp).mono fun _ hh => hh.2
  · intro p hp
    filter_upwards [hn p hp, h.reach_post v.initial (i hp) (hr hp)] with q hq he
    have hh := hq.1
    rw [C, he, gauge_target, ← sub_eq_add_neg, sub_eq_zero] at hh
    exact sub_eq_iff_eq_add'.mpr hh
  · intro p hp hu
    exact ((v.collar (hi hp) hp.1.1.1 hu).trans
      (h.seed_outer v.initial (i hp) (by rlinear [hu]))).trans
      (clay_agrees (by rlinear [(hr hp).1]))
  · intro p hp he
    exact (v.bottom (z hp) he).trans (h.seed_initial v.initial (i hp) (hr hp)
      (by rlinear [he, h.late]))
  · exact fun _ hp hl => v.edge _ (z hp) ⟨hl, (hr hp).2⟩

lemma solves_top (v : s.Voyage k f J g) (ht : s.b ∈ J) :
    s.Solves k f g s.b 0 :=
  v.solves (v.sub ht) ⟨le_rfl, v.good.margin.1.le⟩ fun _ hp => by
    rw [v.good.sweep_low hp.2]
    exact v.connected.out v.start ht hp.1.1

end Voyage

/-! ## Compactness for continuation -/

abbrev Test := V 4 × Mat 4 4 × (Fin 4 → Mat 4 4)

def test (g : Rep) (p : V 4) : Test := (p, g p, grad g p)

def limitSet (s : Track) (ε : ℝ) : Set Test :=
  ((s.past s.b s.δ) ×ˢ vault ×ˢ Metric.closedBall 0 1) ∩
    {r | -2 < s.φ r.1 →
      bil r.2.1⁻¹ (grad s.φ r.1) (grad s.φ r.1) ≤ -ε ∧
      bil r.2.1⁻¹ (Pi.single 0 1) (grad s.φ r.1) ≤ -ε}

lemma Good.b_end (h : s.Good k) : s.b ∈ s.interval :=
  h.sub_interval ⟨h.ab, le_rfl⟩

lemma Good.limitSet_compact (h : s.Good k) (ε : ℝ) :
    IsCompact (s.limitSet ε) := by
  have hK := (h.past_compact h.b_end s.δ).prod (vault_compact.prod
    (isCompact_closedBall (0 : Fin 4 → Mat 4 4) 1))
  refine hK.of_isClosed_subset (isClosed_iff_frequently.mpr ?_) inter_subset_left
  intro r he
  have hr := hK.isClosed.mem_of_frequently_of_tendsto (he.mono fun _ hh => hh.1)
    tendsto_id
  refine ⟨hr, fun hx => ?_⟩
  have hd := (vault_sliced hr.2.1).det_ne
  have hi := (contDiffAt_matrix_inv (k := 0) hd).continuousAt.tendsto.comp
    (continuous_snd.fst.tendsto r)
  have hφ := (h.phase r.1 (h.sub_interval hr.1.1.1)).1
  have hg := (hφ.grad (k := ∞) (by decide)).continuousAt.tendsto.comp
    (continuous_fst.tendsto r)
  have hf := he.and_eventually ((continuous_fst.tendsto r).eventually
    (hφ.continuousAt.eventually (lt_mem_nhds hx)))
  exact ⟨le_of_tendsto_of_tendsto_of_frequently (hi.bil hg hg)
      tendsto_const_nhds (hf.mono fun _ hh => (hh.1.2 hh.2).1),
    le_of_tendsto_of_tendsto_of_frequently (hi.bil tendsto_const_nhds hg)
      tendsto_const_nhds (hf.mono fun _ hh => (hh.1.2 hh.2).2)⟩

/-- First jets stay controlled in the right open domain through
all attained sweep times of interest. The proof uses sector
control on a truncation ending at the test point's time; it is
crucial that the whole truncation has already been swept. -/
lemma Voyage.bounds [Reduction] [Evolution]
    (v : s.Voyage k f J g) (hc : s.Control k f) :
    ∃ K : Set Test, IsCompact K ∧
      (∀ r ∈ K, t r.1 ∈ s.interval ∧ Sliced r.2.1 ∧ s.safeEdge r.1 r.2.1) ∧
      ∀ p, s.inner J p → s.sweep p ∈ Icc s.a s.b → test g p ∈ K := by
  have h := v.good
  obtain ⟨ε, he, hv⟩ := hc
  refine ⟨test (s.seed f) '' s.bank s.b ∪ s.limitSet ε,
    ((h.bank_compact h.b_end).image_of_continuousOn ?_).union
      (h.limitSet_compact _), ?_, ?_⟩
  · intro p hp
    have hcd : ContDiffAt ℝ 2 (s.seed f) p :=
      (h.seed_cd v.initial (h.sub_interval hp.1)).of_le (h.two.trans le_self_add)
    exact (continuousAt_id.prodMk (hcd.continuousAt.prodMk
      (hcd.grad (k := 1) le_rfl).continuousAt)).continuousWithinAt
  · rintro r (⟨p,hp,rfl⟩|hr)
    · have hi := h.sub_interval hp.1
      exact ⟨hi, h.seed_slice v.initial hi, h.seed_safe v.initial hi hp.2.2.2⟩
    refine ⟨h.sub_interval hr.1.1.1.1, vault_sliced hr.1.2.1, fun hh => ?_⟩
    obtain ⟨h1, h2⟩ := hr.2 (by rlinear [hh])
    exact ⟨h1.trans_lt (neg_neg_of_pos he), h2.trans_lt (neg_neg_of_pos he)⟩
  intro p hp ht
  have ha : s.a ≤ t p := by
    by_contra! hx
    exact hx.not_ge (ht.1.trans_eq (sweep_early (by rlinear [hx])))
  have hb : t p ∈ Icc s.a s.b := ⟨ha, h.le_sweep.trans ht.2⟩
  rcases h.harbor_or_reach hp.1 ht.2 with hk|hr
  · refine .inl ⟨p, ⟨hb, by rlinear [hp.2.2, (h.span_bounds hp.1).2.2], ht.2, hk⟩, ?_⟩
    obtain ⟨h1,h2⟩ := v.harbor_jet hp ha hk
    rw [test, test, h1, h2]
  right
  let c := max 0 (s.φ p)
  have hc : c ∈ Icc 0 s.δ := ⟨le_max_left .., max_le h.margin.1.le hr.2⟩
  have hs : s.Solves k f g (t p) c := v.solves hp.1 hc fun q hq =>
    v.connected.out v.start hp.2.1 ⟨hq.1.1.1.trans h.le_sweep,
      h.sweep_mono hq.1.1.2 hq.2⟩
  obtain ⟨h1,h2,h3⟩ := hv _ hb _ hc _ hs p
    (past_iff.mpr ⟨⟨ha, le_rfl⟩, hr.1, le_max_right ..⟩)
  exact ⟨⟨past_iff.mpr ⟨hb, hr⟩,
      ⟨(v.sliced p (v.zone_inner hp)).isSymm, h1⟩,
      Metric.mem_closedBall.mpr ((dist_zero_right _).trans_le h2)⟩,
    fun hh => h3 hh.le⟩

end Track

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Trek.WP
