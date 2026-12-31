module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit.Bend.APIBend
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Box.WallExitNews
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Align.Warp
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Quiet.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricChart
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# AF bend and sleeve maps

For each AF box construct the outer bend (ADd). At this stage use
just its radius convention. Its static spacetime bend gives not just
the exterior seam (we prove it's an exterior-time graph, with increasing
radius relation), but also the overlap at scri. For static-aligned
boxes, we get both the metric identification near the seam, and a
sleeve in the required gauge.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit.AF

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped VacuumCollapse.Extensions.Matrix

open Set Filter
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

open SmoothBranching.Extensions

open Static Align

variable (b : Box)

/-! ## The maps and domain -/

def WarpZone (p : V 4) : Prop := Zone 1 (bend 1 b.R p)

def Before (p : V 4) : Prop := WarpZone b p ∧ 0 < bend 1 b.R p 0

def toEnd : V 4 → V 4 := warpEnd ∘ bend 1 b.R

def toExt : V 4 → V 4 := warpMap ∘ bend 1 b.R

def weight (p : V 4) : ℝ :=
  let q := bend 1 b.R p
  Quiet.edgeWeight b.R (Far.y q) * L 1 q

def sleeve : Sleeve :=
  let pull := Function.invFunOn (toEnd b) {p | WarpZone b p}
  ⟨b.early, pull, fun q => (weight b (pull q))⁻¹⟩

variable {b} {p : V 4} {x : V 3}

lemma WarpZone.outer (h : WarpZone b p) : Outer 1 (sp p) := by
  simpa only [sp_bend] using (Zone.outer h)

lemma WarpZone.inj [WarpAPI] (b : Box) :
    InjOn (toEnd b) {p | WarpZone b p} := by
  intro p hp q hq e
  have i := WarpAPI.end_injective hp hq e
  simpa only [bend_bend] using congrArg (bend 1 b.R) i

lemma WarpZone.left [WarpAPI] (h : WarpZone b p) :
    (sleeve b).map (toEnd b p) = p :=
  (WarpZone.inj b).leftInvOn_invFunOn h

/-! For local inversion in the warp zone. -/

lemma high : (∞ : ℕ∞ω) ≠ 0 := WithTop.coe_ne_zero.mpr ENat.top_ne_zero

lemma strict {f : V 4 → V 4} (hc : ContDiffAt ℝ ∞ f p)
    (hd : (jacmat f p).det ≠ 0) :
    ∃ e : V 4 ≃L[ℝ] V 4, HasStrictFDerivAt f (e : V 4 →L[ℝ] V 4) p := by
  have hd' : (fderiv ℝ f p).det ≠ 0 := by
    have h : ((matCL 4 4).symm (fderiv ℝ f p)).det ≠ 0 := by
      rw [← matCL_jacmat, ContinuousLinearEquiv.symm_apply_apply]
      exact hd
    exact fun e => h ((LinearMap.det_toMatrix' (fderiv ℝ f p).toLinearMap).trans e)
  exact ⟨(fderiv ℝ f p).toContinuousLinearEquivOfDetNeZero hd', hc.hasStrictFDerivAt high⟩

section
variable [Static.API]

lemma WarpZone.bg (h : WarpZone b p) :
    ContDiffAt ℝ ∞ (bend 1 b.R) p := Static.API.bend_cd _ h.outer

lemma WarpZone.open (h : WarpZone b p) :
    ∀ᶠ p in 𝓝 p, WarpZone b p :=
  h.bg.continuousAt.eventually (Zone.eventually h)

lemma Before.open (h : Before b p) : ∀ᶠ p in 𝓝 p, Before b p :=
  h.1.open.and (h.1.bg.continuousAt.eventually
    ((continuous_apply 0).continuousAt.eventually (lt_mem_nhds h.2)))

lemma WarpZone.L_pos (h : WarpZone b p) : 0 < L 1 (bend 1 b.R p) :=
  lt_trans (by norm_num) (Zone.zoneFacts h).L_lower

lemma WarpZone.w_pos [Quiet.EdgeAPI] (h : WarpZone b p) (hR : 0 < b.R) :
    0 < weight b p :=
  mul_pos (Quiet.EdgeAPI.edgeWeight_pos hR _) h.L_pos

lemma WarpZone.w_cd [Quiet.EdgeAPI] (h : WarpZone b p) :
    ContDiffAt ℝ ∞ (weight b) p :=
  (((Quiet.EdgeAPI.contDiff_edgeWeight _).contDiffAt.comp _
    (Far.contDiffAt_y (Zone.sp_ne h))).mul (Zone.zoneFacts h).L_smooth.cd).comp _ h.bg

section maps
variable [WarpAPI]

namespace WarpZone
variable (h : WarpZone b p)
include h

lemma cd : ContDiffAt ℝ ∞ (toEnd b) p :=
  (WarpAPI.end_facts h).smooth.comp _ h.bg

lemma det : (jacmat (toEnd b) p).det ≠ 0 := by
  rw [toEnd, jacmat_comp ((WarpAPI.end_facts h).smooth.differentiableAt high)
    (h.bg.differentiableAt high), Matrix.det_mul]
  exact mul_ne_zero (WarpAPI.end_facts h).det (Static.API.bend_det _ h.outer)

lemma nhds : (𝓝 p).map (toEnd b) = 𝓝 (toEnd b p) :=
  let ⟨_, he⟩ := strict h.cd h.det
  he.map_nhds_eq_of_equiv

lemma right : toEnd b ∘ (sleeve b).map =ᶠ[𝓝 (toEnd b p)] id := by
  rw [← h.nhds]
  exact eventually_map.mpr (h.open.mono fun _ h' => congrArg (toEnd b) h'.left)

lemma cd_map : ContDiffAt ℝ ∞ (sleeve b).map (toEnd b p) := by
  obtain ⟨_, he⟩ := strict h.cd h.det
  exact (h.cd.to_localInverse he.hasFDerivAt high).congr_of_eventuallyEq
    (he.localInverse_unique (h.open.mono (fun _ h' => h'.left)))

omit [Static.API] in
lemma factor : (sleeve b).factor (toEnd b p) = (weight b p)⁻¹ := by
  change (weight b ((sleeve b).map (toEnd b p)))⁻¹ = _
  rw [h.left]

lemma regular [Quiet.EdgeAPI] (hR : 0 < b.R) :
    (sleeve b).Regular ∞ (toEnd b p) := by
  refine ⟨h.cd_map, ?_, h.factor.symm ▸ inv_pos.mpr (h.w_pos hR)⟩
  have gz : WarpZone b ((sleeve b).map (toEnd b p)) := by rw [h.left]; exact h
  exact (gz.w_cd.comp _ h.cd_map).inv (gz.w_pos hR).ne'

omit [Static.API] in
lemma end_zed : zed (toEnd b p) = Far.y (bend 1 b.R p) / L 1 (bend 1 b.R p) :=
  (WarpAPI.end_facts h).defining

lemma edge_Ω :
    (Quiet.edge 1 b.R).Ω p = weight b p * zed (toEnd b p) := by
  rw [h.end_zed, weight]
  dsimp only [Quiet.edge, Quiet.edgeΩ]
  rw [mul_assoc, mul_div_cancel₀ _ h.L_pos.ne']

lemma edge_g :
    (Quiet.edge 1 b.R).g p = weight b p ^ 2 • Coord.pullback (toEnd b) schwEnd p := by
  have e := WarpAPI.end_facts h
  dsimp only [Quiet.edge, Quiet.edgeMetric, weight]
  rw [toEnd, Coord.pullback_comp (e.smooth.differentiableAt high)
    (h.bg.differentiableAt high), mul_pow, mul_smul, Coord.pullback, e.metric, smul_pull]
  rfl

lemma normalized [Quiet.EdgeAPI] (hR : 0 < b.R)
    (hg : b.c.g p = (Quiet.edge 1 b.R).g p)
    (ho : b.c.Ω p = (Quiet.edge 1 b.R).Ω p) :
    let q := toEnd b p
    (sleeve b).factor q * b.c.Ω ((sleeve b).map q) = zed q ∧
    (sleeve b).factor q ^ 2 • Coord.pullback (sleeve b).map b.c.g q = schwEnd q := by
  dsimp only
  rw [h.left, h.factor, ho, h.edge_Ω, inv_mul_cancel_left₀ (h.w_pos hR).ne']
  have h' : WarpZone b ((sleeve b).map (toEnd b p)) := by rw [h.left]; exact h
  have t := (Coord.pullback_congr h.right schwEnd).self_of_nhds
  rw [Coord.pullback_id, Coord.pullback_comp (h'.cd.differentiableAt high)
    (h.cd_map.differentiableAt high), Coord.pullback, h.left] at t
  refine ⟨rfl, ?_⟩
  rw [Coord.pullback, h.left, hg, h.edge_g, smul_pull, t, inv_pow,
    inv_smul_smul₀ (pow_ne_zero _ (h.w_pos hR).ne')]

end WarpZone

namespace Before

variable (h : Before b p)
include h

omit [Static.API] in
lemma facts : WarpMapFacts (bend 1 b.R p) := WarpAPI.map_facts h.1 h.2

lemma cd : ContDiffAt ℝ ∞ (toExt b) p := h.facts.smooth.comp _ h.1.bg

lemma det : (jacmat (toExt b) p).det ≠ 0 := by
  rw [toExt, jacmat_comp (h.facts.smooth.differentiableAt high)
    (h.1.bg.differentiableAt high), Matrix.det_mul]
  exact mul_ne_zero h.facts.det (Static.API.bend_det _ h.1.outer)

omit [Static.API] in
lemma large : 12000 < rad (sp (toExt b p)) :=
  (show (12000 : ℝ) < 15000 by norm_num).trans h.facts.large

lemma metric [Quiet.EdgeAPI] (hR : 0 < b.R) :
    Coord.pullback (toExt b) seedStatic p = (Quiet.edge 1 b.R).physical p := by
  rw [Quiet.EdgeAPI.physical _ hR, toExt, Coord.pullback_comp
    (h.facts.smooth.differentiableAt high) (h.1.bg.differentiableAt high),
    Coord.pullback, h.facts.metric]
  rfl

lemma sign : 0 < pd 0 (toExt b) p 0 := by
  have ht : DifferentiableAt ℝ (fun p : V 4 => p 0) p := differentiableAt_apply ..
  have hs := differentiable_sp p
  have hb := (h.1.outer.outerFacts.B_cd b.R).differentiableAt high
  have e : pd 0 (bend 1 b.R) p = -Pi.single 0 1 := by
    calc
      _ = _ := pd_tx ((hb.comp p hs).sub ht) hs
      _ = _ := by
        rw [pd_sub (hb.comp p hs) ht, pd_comp hb hs, pd_proj, ite_eq_left rfl,
          pd_sp, ← tx_single_zero, sp_tx, map_zero, zero_sub, ← tx_neg, neg_zero]
  rw [toExt, pd_comp (h.facts.smooth.differentiableAt high)
    (h.1.bg.differentiableAt high), e, map_neg, Pi.neg_apply]
  exact neg_pos.mpr h.facts.derivative_neg

end Before
end maps

end

/-! ## Bottom -/

def Large (b : Box) := (20000 : ℝ) * 1 < b.R

def edge (b : Box) (x : V 3) : V 3 := (10 * b.R) • dir x

namespace Large

variable (h : Large b)
include h

lemma pos : 0 < b.R := lt_trans (by norm_num) h

lemma outer (hx : b.R ≤ rad x) : Outer 1 x := ⟨zero_le_one, lt_of_lt_of_le h hx⟩

lemma ten : b.R < 10 * b.R := by linarith only [h.pos]

lemma rad_edge (hx : x ≠ 0) : rad (edge b x) = 10 * b.R := by
  rw [edge, rad_smul, abs_of_pos (h.pos.trans h.ten), rad_dir hx, mul_one]

lemma outer_edge (hx : x ≠ 0) : b.R ≤ rad (edge b x) := by rw [h.rad_edge hx]; exact h.ten.le

variable [Static.API]

lemma zone (hx : b.R ≤ rad x) : WarpZone b (tx 0 x) :=
  (h.outer hx).outerFacts.bend_zone h.pos.le

lemma before (hx : b.R ≤ rad x) (ht : rad x < 10 * b.R) : Before b (tx 0 x) := by
  refine ⟨h.zone hx, ?_⟩
  rw [bend_zero, sp_tx, tx_zero, sub_zero]
  exact ((h.outer hx).outerFacts.B_pos _).mpr ht

lemma rim_zone (hx : x ≠ 0) : WarpZone b (tx 0 (edge b x)) := h.zone (h.outer_edge hx)

lemma rim_time (hx : x ≠ 0) : bend 1 b.R (tx 0 (edge b x)) 0 = 0 := by
  rw [bend_zero, sp_tx, tx_zero, sub_zero]
  have f := (h.outer (h.outer_edge hx)).outerFacts
  refine le_antisymm (not_lt.mp ?_) ((f.B_nonneg _).mpr (h.rad_edge hx).le)
  rw [f.B_pos, h.rad_edge hx]
  exact lt_irrefl _

lemma rim_y (hx : x ≠ 0) : Far.y (bend 1 b.R (tx 0 (edge b x))) = 0 := by
  rw [Far.y, h.rim_time hx, mul_zero]

lemma rim (hx : x ≠ 0) :
    toEnd b (tx 0 (edge b x)) = (sleeve b).rim x := by
  have e : dir (edge b x) = dir x := by
    rw [edge, dir_smul (h.pos.trans h.ten), dir_dir]
  unfold toEnd
  rw [Function.comp_apply, warpEnd, sp_bend, sp_tx, h.rim_y hx, zero_div, e,
    Static.ret, h.rad_edge hx]
  rfl

variable [WarpAPI]

lemma rim_map (hx : x ≠ 0) :
    (sleeve b).map ((sleeve b).rim x) = tx 0 (edge b x) := by
  rw [← h.rim hx]
  exact (h.rim_zone hx).left

lemma rim_factor (hx : x ≠ 0) :
    (sleeve b).factor ((sleeve b).rim x) = b.R⁻¹ := by
  have z := h.rim_zone hx
  rw [← h.rim hx, z.factor]
  dsimp only [weight]
  rw [h.rim_y hx, (Zone.zoneFacts z).L_scri (h.rim_time hx), mul_one]
  simp only [Quiet.edgeWeight, mul_zero, zero_sub,
    Real.smoothTransition.zero_of_nonpos (neg_nonpos.mpr zero_le_one),
    zero_mul, add_zero, div_one]

lemma rim_play [Quiet.EdgeAPI] (ha : Quiet.Aligned 1 b.R b.c) (hx : x ≠ 0) :
    (∀ᶠ q in 𝓝 ((sleeve b).rim x),
      (sleeve b).Regular ∞ q ∧
      toEnd b ((sleeve b).map q) = q ∧
      (sleeve b).factor q * b.c.Ω ((sleeve b).map q) = zed q ∧
      (sleeve b).factor q ^ 2 • Coord.pullback (sleeve b).map b.c.g q = schwEnd q) ∧
    (∀ᶠ p in 𝓝 ((sleeve b).map ((sleeve b).rim x)),
      ContDiffAt ℝ ∞ (toEnd b) p ∧ (sleeve b).map (toEnd b p) = p) := by
  have z := h.rim_zone hx
  rw [h.rim_map hx, ← h.rim hx, ← z.nhds]
  refine ⟨eventually_map.mpr ?_, z.open.mono fun p hz => ⟨hz.cd, hz.left⟩⟩
  filter_upwards [z.open, ha (h.outer_edge hx) (h.rad_edge hx).le] with p hz ha'
  exact ⟨hz.regular h.pos, congrArg (toEnd b) hz.left, hz.normalized h.pos ha'.1 ha'.2⟩

lemma rim_ext (hx : x ≠ 0) :
    ∀ᶠ q in 𝓝 ((sleeve b).rim x), 0 < zed q →
      toExt b ((sleeve b).map q) = ef q ∧
      DifferentiableAt ℝ (toExt b) ((sleeve b).map q) := by
  have z := h.rim_zone hx
  rw [← h.rim hx, ← z.nhds, eventually_map]
  have f : bend 1 b.R (tx 0 (edge b x)) 0 < 1 / 10 := by rw [h.rim_time hx]; norm_num
  filter_upwards [z.open, z.bg.continuousAt.eventually
    ((continuous_apply _).continuousAt.eventually (gt_mem_nhds f))] with p hz hf
  intro hp
  rw [hz.left]
  have g : Before b p := ⟨hz, (WarpAPI.end_facts hz).sign.mp hp⟩
  exact ⟨g.facts.cone (le_of_lt hf), g.cd.differentiableAt high⟩

lemma outer_metric [Quiet.EdgeAPI] (ha : Quiet.Aligned 1 b.R b.c)
    (hx : b.R ≤ rad x) (ht : rad x < 10 * b.R) :
    ∀ᶠ p in 𝓝 (tx 0 x),
      ContDiffAt ℝ ∞ (toExt b) p ∧ (jacmat (toExt b) p).det ≠ 0 ∧
      12000 < rad (sp (toExt b p)) ∧
      b.c.physical p = Coord.pullback (toExt b) seedStatic p := by
  filter_upwards [(h.before hx ht).open, ha hx ht.le] with p g e
  refine ⟨g.cd, g.det, g.large, ?_⟩
  rw [g.metric h.pos, Cartan.Cap.physical, Cartan.Cap.physical, e.1, e.2]

omit [Static.API] in
lemma flat (hx : b.R ≤ rad x) (hu : rad x ≤ 2 * b.R) :
    toExt b (tx 0 x) = tx 0 x := by
  rw [toExt, Function.comp_apply, bend, sp_tx, tx_zero, sub_zero,
    B_eq_F (h.outer hx).rad_pos hu]
  exact WarpAPI.map_bottom (h.outer hx)

lemma horizontal (hx : rad x ∈ Icc (1.34 * b.R) (1.46 * b.R)) :
    (∀ᶠ y in 𝓝 x, toExt b (tx 0 y) = tx 0 y) ∧ 0 < pd 0 (toExt b) (tx 0 x) 0 := by
  have lo : b.R < rad x := by linarith only [h.pos, hx.1]
  have hi : rad x < 2 * b.R := by linarith only [h.pos, hx.2]
  refine ⟨?_, (h.before lo.le (by linarith only [hi, h.pos])).sign⟩
  filter_upwards [continuous_rad.continuousAt (Icc_mem_nhds lo hi)] with y hy
  exact h.flat hy.1 hy.2

end Large

/-! ## Radius relation

`reach` is the exterior radius corresponding to the compact-bottom
radius `s`. We prove strict monotonicity from spacelikeness: a nonzero
radial tangent on the bottom can't push forward to a time vector.
-/

def pole : V 3 := Pi.single 0 1
def ray (s : ℝ) : V 4 := tx 0 (s • pole)

lemma rad_pole : rad pole = 1 := by
  rw [rad, pole, dotProduct_single, Pi.single_eq_same, mul_one, Real.sqrt_one]

lemma dir_pole : dir pole = pole := by rw [dir, rad_pole, inv_one, one_smul]

lemma ray_cd : ContDiff ℝ ∞ ray :=
  contDiff_const.tx (contDiff_id.smul contDiff_const)

lemma d_ray (s : ℝ) : HasDerivAt ray (tx 0 pole) s := by
  simpa only [one_smul] using! (hasDerivAt_const s (0 : ℝ)).tx
    ((hasDerivAt_id' s).smul_const pole)

def reach (b : Box) (s : ℝ) : ℝ :=
  if b.R ≤ s then rad (sp (toExt b (ray s))) else s

def delay (b : Box) (s : ℝ) : ℝ := toExt b (ray s) 0

variable {s r : ℝ}

lemma continuous_deriv {f : ℝ → ℝ} (hf : ContDiffAt ℝ ∞ f s) :
    ContinuousAt (deriv f) s :=
  (hf.continuousAt_fderiv high).clm_apply (continuousAt_const (y := 1))

lemma reach_of (hs : b.R ≤ s) :
    reach b s = rad (sp (toExt b (ray s))) := ite_eq_left hs

namespace Large
variable (h : Large b)
include h

lemma rad_ray (hs : b.R ≤ s) : rad (s • pole) = s := by
  rw [rad_smul, abs_of_pos (h.pos.trans_le hs), rad_pole, mul_one]

variable [WarpAPI]

lemma ray_flat (hs : b.R ≤ s) (ht : s ≤ 2 * b.R) :
    toExt b (ray s) = ray s :=
  h.flat (by rwa [h.rad_ray hs]) (by rwa [h.rad_ray hs])

lemma reach_flat (ht : s ≤ 2 * b.R) : reach b s = s := by
  by_cases hs : b.R ≤ s
  · rw [reach_of hs, h.ray_flat hs ht, ray, sp_tx, h.rad_ray hs]
  · exact ite_eq_right hs

lemma reach_germ (ht : s < 2 * b.R) : reach b =ᶠ[𝓝 s] id :=
  (eventually_le_nhds ht).mono fun _ hy => h.reach_flat hy

variable [Static.API]

omit [WarpAPI] in
lemma ray_before (hs : b.R ≤ s) (ht : s < 10 * b.R) : Before b (ray s) :=
  h.before (by rwa [h.rad_ray hs]) (by rwa [h.rad_ray hs])

lemma reach_cd (ht : s < 10 * b.R) : ContDiffAt ℝ ∞ (reach b) s := by
  rcases le_or_gt s b.R with hs | hs
  · exact contDiffAt_id.congr_of_eventuallyEq (h.reach_germ (by linarith only [hs, h.pos]))
  · have g := h.ray_before hs.le ht
    have hn := rad_pos_iff.mp (lt_trans (by norm_num) g.large)
    exact ((((contDiffAt_rad hn).comp _ contDiff_sp.contDiffAt).comp _ g.cd).comp s
      ray_cd.contDiffAt).congr_of_eventuallyEq
      ((eventually_ge_nhds hs).mono fun _ hy => reach_of hy)

lemma delay_cd (hs : b.R ≤ s) (ht : s < 10 * b.R) : ContDiffAt ℝ ∞ (delay b) s :=
  (contDiffAt_apply ℝ ℝ 0 _).comp s ((h.ray_before hs ht).cd.comp _ ray_cd.contDiffAt)

lemma bound (hs : b.R ≤ s) (ht : s < 10 * b.R) :
    delay b s ∈ Icc 0 (10 * reach b s) := by
  have g := h.ray_before hs ht
  rw [reach_of hs]
  refine ⟨(g.facts.ahead ?_).1, (le_abs_self _).trans g.facts.time_bound⟩
  rw [bend_zero, sp_bend, show ray s 0 = 0 from rfl, sub_zero]
  exact g.1.outer.outerFacts.B_le_F _

lemma seam (hx : b.R ≤ rad x) (ht : rad x < 10 * b.R) :
    toExt b (tx 0 x) = tx (delay b (rad x)) (reach b (rad x) • dir x) := by
  have g := h.before hx ht
  have es : rad (sp (tx 0 x)) = rad (sp (ray (rad x))) := by
    rw [ray, sp_tx, sp_tx, h.rad_ray hx]
  have e : bend 1 b.R (tx 0 x) 0 = bend 1 b.R (ray (rad x)) 0 := by
    rw [bend_zero, bend_zero, B_eq es]
    rfl
  have eqs := WarpAPI.map_radial g.1 g.2 e (by rw [sp_bend, sp_bend]; exact es)
  have ed := g.facts.direction
  rw [sp_bend, sp_tx] at ed
  rw [reach_of hx, ← ed, delay, toExt, Function.comp_apply, Function.comp_apply,
    ← eqs.1, ← eqs.2, rad_smul_dir, tx_sp]

lemma ray_seam (hs : b.R ≤ s) (ht : s < 10 * b.R) :
    toExt b (ray s) = tx (delay b s) (reach b s • pole) := by
  have e := h.rad_ray hs
  rw [ray, h.seam (hs.trans e.ge) (e.trans_lt ht), e, dir_smul (h.pos.trans_le hs), dir_pole]

lemma ray_deriv (hs : b.R < s) (ht : s < 10 * b.R) :
    fderiv ℝ (toExt b) (ray s) (tx 0 pole) =
      tx (deriv (delay b) s) (deriv (reach b) s • pole) := by
  have hf := (h.ray_before hs.le ht).cd.differentiableAt high
  have hr := (h.reach_cd ht).differentiableAt high
  have hd := (h.delay_cd hs.le ht).differentiableAt high
  refine (hf.hasFDerivAt.comp_hasDerivAt s (d_ray s)).unique ?_
  refine (hd.hasDerivAt.tx (hr.hasDerivAt.smul_const pole)).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hs ht] with _ ht' using h.ray_seam ht'.1.le ht'.2

lemma ray_sliced [Quiet.EdgeAPI] (hs : b.R ≤ s) (ht : s < 10 * b.R) :
    Sliced (Coord.pullback (toExt b) seedStatic (ray s)) := by
  have e := h.rad_ray hs
  have g := h.ray_before hs ht
  have v := Quiet.EdgeAPI.vacuum_bottom h (h.outer (hs.trans e.ge)) (e.le.trans ht.le)
  have gs : Sliced ((Quiet.edge 1 b.R).g (ray s)) :=
    v.self_of_nhds.sliced.self_of_nhds
  rw [g.metric h.pos, Cartan.Cap.physical]
  exact gs.smul (pow_pos (inv_pos.mpr ((Quiet.EdgeAPI.Ω_pos_iff _ h.pos _).mpr g.2)) _)

variable [Quiet.EdgeAPI] [BlendAPI]

lemma reach_deriv_ne (hs : b.R < s) (ht : s < 10 * b.R) :
    deriv (reach b) s ≠ 0 := by
  have hv : tx 0 pole ≠ 0 := by
    intro e
    have := congrArg (fun p => rad (sp p)) e
    simp only [sp_tx, rad_pole, sp_zero, rad_zero, one_ne_zero] at this
  have hl := (h.ray_before hs.le ht).large
  have hn := BlendAPI.seedStatic_neg (lt_trans (by norm_num) hl)
  intro e
  have ep (r : ℝ) : tx r (0 : V 3) = r • tx 1 0 := by
    rw [← tx_smul, mul_one, smul_zero]
  have hp := (h.ray_sliced hs.le ht).bil_pos rfl hv
  rw [Coord.bil_pullback, jacmat_mulVec, h.ray_deriv hs ht, e, zero_smul,
    ep, bil_smul_smul, tx_single_zero, bil_single] at hp
  exact hp.not_ge (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hn.le)

lemma reach_deriv_pos (ht : s < 10 * b.R) : 0 < deriv (reach b) s := by
  have hl {t} (ht : t ≤ b.R) : 0 < deriv (reach b) t := by
    have ht' : t < 2 * b.R := by linarith only [ht, h.pos]
    rw [(h.reach_germ ht').deriv_eq, deriv_id]
    exact zero_lt_one
  rcases le_or_gt s b.R with hs | hs
  · exact hl hs
  have hc : ContinuousOn (deriv (reach b)) (Icc b.R s) := fun _ hr =>
    (continuous_deriv (h.reach_cd (hr.2.trans_lt ht))).continuousWithinAt
  rcases (h.reach_deriv_ne hs ht).symm.lt_or_gt with hp | hn
  · exact hp
  obtain ⟨r, hr, e⟩ := intermediate_value_Ioo' hs.le hc ⟨hn, hl le_rfl⟩
  exact (h.reach_deriv_ne hr.1 (hr.2.trans ht) e).elim

lemma reach_mono : StrictMonoOn (reach b) (Iio (10 * b.R)) :=
  strictMonoOn_of_deriv_pos (convex_Iio _)
    (fun _ ht => (h.reach_cd ht).continuousAt.continuousWithinAt)
    (fun _ ht => h.reach_deriv_pos (show _ ∈ Iio (10 * b.R) from interior_subset ht))

end Large

/-! ## At the outer end

In the EF region, both `reach` and `delay` are smooth functions
divided by the distance to the rim, with the same positive leading
coefficient.
-/

def distR (b : Box) (s : ℝ) := 10 * b.R - s

def retR (b : Box) (s : ℝ) := toEnd b (ray s) 0

def lead (b : Box) (s : ℝ) :=
  let p := bend 1 b.R (ray s)
  10 * s * L 1 p / Real.exp (Far.t p)

namespace Large
variable (h : Large b)
include h

lemma six : b.R < 6 * b.R := by linarith only [h.pos]

lemma six' : 6 * b.R < 10 * b.R := by linarith only [h.pos]

lemma time (hx : 6 * b.R ≤ rad x) :
    bend 1 b.R (tx 0 x) 0 = b.R / rad x - 1 / 10 := by
  rw [bend_zero, sp_tx, tx_zero, sub_zero]
  exact B_tail (by linarith only [hx, h.pos]) (by linarith only [hx, h.pos])

variable [Static.API]

lemma ray_zone (hs : b.R ≤ s) : WarpZone b (ray s) :=
  h.zone (by rwa [h.rad_ray hs])

lemma lead_pos (hs : b.R ≤ s) : 0 < lead b s :=
  div_pos (mul_pos (mul_pos (by norm_num) (h.pos.trans_le hs))
    (h.ray_zone hs).L_pos) (Real.exp_pos _)

lemma lead_cd (hs : b.R ≤ s) : ContDiffAt ℝ ∞ (lead b) s := by
  have z := h.ray_zone hs
  have hl := ((Zone.zoneFacts z).L_smooth.cd.comp _ z.bg).comp _ ray_cd.contDiffAt
  have ht : ContDiffAt ℝ ∞ ((Far.t ∘ bend 1 b.R) ∘ ray) s :=
    ((Far.contDiffAt_t (Zone.sp_ne z)).comp _ z.bg).comp _ ray_cd.contDiffAt
  exact ((contDiffAt_const.mul contDiffAt_id).mul hl).div ht.exp (Real.exp_ne_zero _)

variable [WarpAPI]

lemma ret_cd (hs : b.R ≤ s) : ContDiffAt ℝ ∞ (retR b) s :=
  (contDiffAt_apply ℝ ℝ 0 _).comp s ((h.ray_zone hs).cd.comp _ ray_cd.contDiffAt)

omit [WarpAPI] in
lemma ret_rim : retR b (10 * b.R) = b.early := by
  have e := h.rim (x := pole) (rad_pos_iff.mp (rad_pole.symm ▸ zero_lt_one))
  rw [edge, dir_pole] at e
  exact congrArg (fun p => p 0) e

lemma cone (hx : 6 * b.R ≤ rad x) (ht : rad x < 10 * b.R) :
    let p := tx 0 x
    toExt b p = ef (toEnd b p) ∧ 0 < v (toEnd b p) := by
  have g := h.before (h.six.le.trans hx) ht
  refine ⟨g.facts.cone ?_, (WarpAPI.end_facts g.1).sign.mpr g.2⟩
  rw [h.time hx, sub_le_iff_le_add, div_le_iff₀ (by linarith only [hx, h.pos])]
  linarith only [hx, h.pos]

lemma cone_formula (hs : 6 * b.R ≤ s) (ht : s < 10 * b.R) :
    reach b s = lead b s / distR b s ∧
    delay b s - reach b s = retR b s := by
  have hl := h.six.le.trans hs
  have e := h.rad_ray hl
  have hx := hs.trans e.ge
  obtain ⟨hc, hv⟩ : toExt b (ray s) = ef (toEnd b (ray s)) ∧ 0 < v (toEnd b (ray s)) :=
    h.cone hx (e.trans_lt ht)
  rw [reach_of hl, delay, hc]
  refine ⟨?_, ef_retarded hv⟩
  have t : bend 1 b.R (ray s) 0 = distR b s / (10 * s) := by
    rw [ray, h.time hx, e, distR]
    have h0 := h.pos.trans_le hl
    field_simp
  rw [ef_radius hv]
  change (zed _)⁻¹ = _
  rw [(h.ray_zone hl).end_zed, Far.y, t]
  dsimp only [lead]
  rw [inv_div, mul_div_assoc', div_div_eq_mul_div, div_div,
    mul_comm (L _ _)]

lemma reach_lim : Tendsto (reach b) (𝓝[<] (10 * b.R)) atTop := by
  refine tendsto_atTop.2 (fun a => ?_)
  have hl := (h.lead_cd h.ten.le).continuousAt
  have hd : ContinuousAt (fun s => a * distR b s) (10 * b.R) :=
    continuousAt_const.mul (continuousAt_const.sub continuousAt_id)
  have e : a * distR b (10 * b.R) < lead b (10 * b.R) := by
    rw [distR, sub_self, mul_zero]
    exact h.lead_pos h.ten.le
  filter_upwards [(hd.eventually_lt hl e).filter_mono nhdsWithin_le_nhds,
    Ioo_mem_nhdsLT h.six'] with s hs ht
  rw [(h.cone_formula ht.1.le ht.2).1]
  exact (le_div_iff₀ (sub_pos.mpr ht.2)).mpr hs.le

lemma ret_lim :
    Tendsto (fun s => delay b s - reach b s) (𝓝[<] (10 * b.R)) (𝓝 b.early) := by
  rw [← h.ret_rim]
  refine (h.ret_cd h.ten.le).continuousAt.continuousWithinAt.tendsto.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT h.six'] with s hs
  exact (h.cone_formula hs.1.le hs.2).2.symm

lemma delay_deriv : ∀ᶠ s in 𝓝[<] (10 * b.R), 0 < deriv (delay b) s := by
  let N s := lead b s + retR b s * distR b s
  have hd : ContDiff ℝ ∞ (distR b) := contDiff_const.sub contDiff_id
  have hn {s} (hs : b.R ≤ s) : ContDiffAt ℝ ∞ N s :=
    (h.lead_cd hs).add ((h.ret_cd hs).mul hd.contDiffAt)
  have hr := hn h.ten.le
  have hp : ∀ᶠ s in 𝓝 (10 * b.R), 0 < deriv N s * distR b s - N s * -1 := by
    refine (((continuous_deriv hr).mul hd.continuous.continuousAt).sub
      (hr.continuousAt.mul continuousAt_const)).eventually (lt_mem_nhds ?_)
    dsimp only [Pi.mul_apply, Pi.sub_apply]
    simpa only [N, distR, sub_self, mul_zero, add_zero, mul_neg_one, zero_sub, neg_neg] using
      h.lead_pos h.ten.le
  filter_upwards [hp.filter_mono nhdsWithin_le_nhds, Ioo_mem_nhdsLT h.six'] with s hp hs
  have dp : HasDerivAt (distR b) (-1) s := (hasDerivAt_id s).const_sub _
  have pos : 0 < distR b s := sub_pos.mpr hs.2
  have eq : delay b =ᶠ[𝓝 s] N / distR b := by
    filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht
    have ⟨he, hr⟩ := h.cone_formula ht.1.le ht.2
    dsimp only [Pi.div_apply, N]
    have nz : distR b t ≠ 0 := (sub_pos.mpr ht.2).ne'
    rw [add_div, mul_div_cancel_right₀ _ nz, ← he, ← hr, add_sub_cancel]
  have dg := (hn (h.six.trans hs.1).le).differentiableAt high
  rw [eq.deriv_eq, (dg.hasDerivAt.div dp pos.ne').deriv]
  exact div_pos hp (pow_pos pos _)

lemma delay_mono : ∃ c < 10 * b.R, StrictMonoOn (delay b) (Ioo c (10 * b.R)) := by
  obtain ⟨c, hc, hd⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp
    (h.delay_deriv.and (show ∀ᶠ s in 𝓝[<] (10 * b.R), s ∈ Ioo b.R (10 * b.R)
      from Ioo_mem_nhdsLT h.ten))
  refine ⟨c, hc, strictMonoOn_of_deriv_pos (convex_Ioo _ _) ?_ ?_⟩
  · intro s hs
    exact (h.delay_cd (hd hs).2.1.le hs.2).continuousAt.continuousWithinAt
  · exact fun s hs => (hd (interior_subset hs)).1

end Large

/-! ## The bend -/

def index (b : Box) (r : ℝ) : ℝ :=
  Classical.epsilon fun s => s < 10 * b.R ∧ reach b s = r

def beta (b : Box) := delay b ∘ index b

def seamBend (b : Box) : Bend :=
  ⟨0, 1.425 * b.R, index b, beta b, toExt b⟩

namespace Large

variable (h : Large b)
include h

lemma lt_anchor : b.R < (seamBend b).anchor := by
  change b.R < 1.425 * b.R
  linarith only [h.pos]

lemma anchor_lt : (seamBend b).anchor < 2 * b.R := by
  change 1.425 * b.R < _
  linarith only [h.pos]

variable [Static.API] [WarpAPI]

lemma index_spec (r : ℝ) : index b r < 10 * b.R ∧ reach b (index b r) = r := by
  obtain ⟨t, ht, hr⟩ := ((show ∀ᶠ t in 𝓝[<] (10 * b.R), t ∈ Ioo b.R (10 * b.R)
      from Ioo_mem_nhdsLT h.ten).and
      (h.reach_lim.eventually (eventually_ge_atTop r))).exists
  let u := min r b.R
  have hc : ContinuousOn (reach b) (Icc u t) := fun _ hu =>
    (h.reach_cd (hu.2.trans_lt ht.2)).continuousAt.continuousWithinAt
  have hl : u ≤ b.R := min_le_right ..
  have he : reach b u ≤ r := by
    rw [h.reach_flat (hl.trans (by linarith only [h.pos]))]
    exact min_le_left ..
  obtain ⟨s, hs, e⟩ := intermediate_value_Icc (hl.trans ht.1.le) hc ⟨he, hr⟩
  exact Classical.epsilon_spec (p := fun s => s < 10 * b.R ∧ reach b s = r)
    ⟨s, hs.2.trans_lt ht.2, e⟩

lemma index_lt (r : ℝ) : index b r ∈ Iio (10 * b.R) := (h.index_spec r).1
lemma reach_index (r : ℝ) : reach b (index b r) = r := (h.index_spec r).2

variable [Quiet.EdgeAPI] [BlendAPI]

lemma index_reach (hs : s < 10 * b.R) : index b (reach b s) = s :=
  h.reach_mono.injOn (h.index_lt _) hs (h.reach_index _)

lemma index_mono : StrictMono (index b) := fun r r' hr =>
  (h.reach_mono.lt_iff_lt (h.index_lt r) (h.index_lt r')).mp (by
    rw [h.reach_index, h.reach_index]; exact hr)

lemma index_cd (r : ℝ) : ContDiffAt ℝ ∞ (index b) r := by
  set s := index b r
  have hs : s < 10 * b.R := h.index_lt _
  have hc := h.reach_cd hs
  have hd := (hc.hasStrictDerivAt high).hasStrictFDerivAt_equiv
    (h.reach_deriv_pos hs).ne'
  rw [← h.reach_index r]
  exact (hc.to_localInverse hd.hasFDerivAt high).congr_of_eventuallyEq
    (hd.localInverse_unique ((eventually_lt_nhds hs).mono fun _ ht => h.index_reach ht))

lemma index_lim : Tendsto (index b) atTop (𝓝[<] (10 * b.R)) := by
  intro u hu
  obtain ⟨s, hs, hsu⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hu
  rw [mem_map]
  filter_upwards [eventually_gt_atTop (reach b s)] with r hr
  exact hsu ⟨lt_of_eq_of_lt (h.index_reach hs).symm (h.index_mono hr), h.index_lt r⟩

lemma index_flat (hr : r ≤ 2 * b.R) : index b r = r := by
  have e := h.index_reach (s := r) (by linarith only [hr, h.pos])
  rw [h.reach_flat hr] at e
  exact e

lemma le_index (hr : b.R ≤ r) : b.R ≤ index b r :=
  le_of_eq_of_le (h.index_flat (by linarith only [h.pos])).symm (h.index_mono.monotone hr)

lemma beta_cd (hr : b.R ≤ r) : ContDiffAt ℝ ∞ (beta b) r :=
  (h.delay_cd (h.le_index hr) (h.index_spec _).1).comp _ (h.index_cd r)

lemma beta_flat : ∀ᶠ r in 𝓝 (seamBend b).anchor, beta b r = 0 := by
  filter_upwards [Icc_mem_nhds h.lt_anchor h.anchor_lt] with r hr
  rw [beta, Function.comp_apply, h.index_flat hr.2, delay, h.ray_flat hr.1 hr.2]
  rfl

lemma beta_bound (hr : b.R ≤ r) : beta b r ∈ Icc 0 (10 * r) := by
  have hd := h.bound (h.le_index hr) (h.index_lt _)
  rw [h.reach_index] at hd
  exact hd

lemma beta_mono : ∃ A, StrictMonoOn (beta b) (Ici A) := by
  obtain ⟨c, hc, hm⟩ := h.delay_mono
  obtain ⟨A, hA⟩ := eventually_atTop.mp (h.index_lim.eventually
    (show ∀ᶠ t in 𝓝[<] (10 * b.R), t ∈ Ioo c (10 * b.R) from Ioo_mem_nhdsLT hc))
  exact ⟨A, fun _ hx _ hy hr => hm (hA _ hx) (hA _ hy) (h.index_mono hr)⟩

lemma beta_lim : Tendsto (fun r => beta b r - r) atTop (𝓝 b.early) := by
  refine (h.ret_lim.comp h.index_lim).congr' (.of_forall (fun r => ?_))
  simp only [Function.comp_apply, h.reach_index, beta]

lemma seat_flat (hx : rad x ≤ 2 * b.R) : (seamBend b).seat3 x = x := by
  change index b (rad x) • dir x = _
  rw [h.index_flat hx, rad_smul_dir]

lemma seat_close (hx : rad x ≤ (seamBend b).anchor + 0.01 * b.R) :
    (seamBend b).seat3 x = x :=
  h.seat_flat (hx.trans (by change 1.425 * b.R + _ ≤ _; linarith only [h.pos]))

lemma seat_germ (hx : rad x < 2 * b.R) : (seamBend b).seat3 =ᶠ[𝓝 x] id :=
  (continuous_rad.continuousAt.eventually (eventually_le_nhds hx)).mono
    (fun _ hy => h.seat_flat hy)

lemma seat_rad (hx : b.R ≤ rad x) : rad ((seamBend b).seat3 x) = index b (rad x) := by
  change rad (index b (rad x) • dir x) = _
  have hn := rad_pos_iff.mp (h.pos.trans_le hx)
  rw [rad_smul, rad_dir hn, abs_of_pos (h.pos.trans_le (h.le_index hx)), mul_one]

lemma seat_before (hx : b.R ≤ rad x) : Before b ((seamBend b).seat x) :=
  h.before (by rw [h.seat_rad hx]; exact h.le_index hx)
    (by rw [h.seat_rad hx]; exact h.index_lt _)

lemma ext_seat (hx : b.R ≤ rad x) :
    toExt b ((seamBend b).seat x) = tx (beta b (rad x)) x := by
  have e := h.seat_rad hx
  have hd : dir ((seamBend b).seat3 x) = dir x := by
    change dir (index b (rad x) • dir x) = _
    rw [dir_smul (h.pos.trans_le (h.le_index hx)), dir_dir]
  rw [Bend.seat, h.seam ((h.le_index hx).trans e.ge)
    (e.trans_lt (h.index_spec _).1), e, h.reach_index, hd, rad_smul_dir]
  rfl

lemma seat_sleeve :
    ∀ᶠ r in atTop, ∀ x, rad x = r →
      (seamBend b).seat x = (sleeve b).map (plot (beta b r - r) r⁻¹ x) := by
  filter_upwards [eventually_ge_atTop b.R, h.index_lim (Ioo_mem_nhdsLT h.six')] with r hr hi
  rintro x rfl
  have hi' : rad ((seamBend b).seat3 x) ∈ Ioo (6 * b.R) (10 * b.R) :=
    (h.seat_rad hr).symm ▸ (show index b (rad x) ∈ Ioo _ _ from hi)
  have ⟨hc, hv⟩ := h.cone hi'.1.le hi'.2
  have heq : plot (beta b (rad x) - rad x) (rad x)⁻¹ x =
      efInv (toExt b ((seamBend b).seat x)) := by
    rw [h.ext_seat hr, efInv, sp_tx]
    rfl
  rw [heq, Bend.seat, hc, efInv_ef hv]
  exact (h.seat_before hr).1.left.symm

lemma index_anchor : (seamBend b).index (seamBend b).anchor = (seamBend b).anchor :=
  h.index_flat h.anchor_lt.le

lemma ok (m : Model) (hR : m.R = 10 * b.R) (hsl : m.sl = sleeve b)
    (bot : ∀ y, rad y ∈ Icc b.R m.R → tx 0 y ∈ m.K ∧ 0 < m.w (tx 0 y))
    (compact : ∀ {P : V 4 → Prop},
      (∀ x, x ≠ 0 → ∀ᶠ q in 𝓝 ((sleeve b).rim x), P q) →
      ∃ δ > 0, ∀ q ∈ (sleeve b).Collar δ, P q) :
    (seamBend b).Ok m where
  origin := le_rfl
  anchor := h.pos.trans h.lt_anchor
  index_zero := h.index_flat (by linarith only [h.pos])
  index_cont _ _ := (h.index_cd _).continuousAt.continuousWithinAt
  index_mono := h.index_mono.strictMonoOn _
  index_lim := by rw [hR]; exact h.index_lim.mono_right nhdsWithin_le_nhds
  seat_cd x hx := by
    filter_upwards [continuous_rad.continuousAt (gt_mem_nhds (hx.trans_lt h.anchor_lt))]
      with y hy
    exact contDiffAt_id.congr_of_eventuallyEq (h.seat_germ hy)
  seat_det x hx := by
    rw [(h.seat_germ (hx.trans_lt h.anchor_lt)).jacmat_eq, jacmat_id, Matrix.det_one]
    exact one_ne_zero
  flat := h.beta_flat
  bound _ hr := h.beta_bound (h.lt_anchor.le.trans hr)
  smooth _ hr := h.beta_cd (h.lt_anchor.le.trans hr)
  mono := h.beta_mono
  beta_lim := by rw [hsl]; exact h.beta_lim
  bottom y hy := by
    rw [h.index_anchor] at hy
    exact bot y ⟨h.lt_anchor.le.trans hy.1, hy.2⟩
  map x hx := by
    filter_upwards [continuous_rad.continuousAt (le_mem_nhds (h.lt_anchor.trans_le hx))]
      with y hy
    exact h.ext_seat hy
  cd _ hx := (h.seat_before (h.lt_anchor.le.trans hx)).open.mono fun _ hy => hy.cd
  det _ hx := (h.seat_before (h.lt_anchor.le.trans hx)).det
  sign _ hx := (h.seat_before (h.lt_anchor.le.trans hx.ge)).sign
  seat_sleeve := by rw [hsl]; exact h.seat_sleeve
  esc_sleeve := by
    rw [hsl]
    refine compact (fun _ hx => ?_)
    exact h.rim_ext hx

end Large

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit.AF
