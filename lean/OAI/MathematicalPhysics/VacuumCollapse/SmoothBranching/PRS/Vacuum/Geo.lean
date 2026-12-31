module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Vacuum.GeoAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Vacuum.GeoSeam
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Kernel.KernelBright
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EAlg.GeometryAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Back
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.Jets
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LaunchSliceDataAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricChart
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsMetricBasic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.BlocksChartStrong
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.GravityFacts
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.Ward.RenderWeakPatch
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Rowing.Trial
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.ChangeFace
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Vacuum.GeoCycling

/-!
# Transporting geometry to raw vacuum stations

Proofs for `GeoAPI`, `LitAPI`, `FaceAPI`, `SeamAPI`.

* Building and maintaining shields (`hardened`). The mechanism creating a
  witness in a fixed ball is local; but a station needs witnesses across
  *all* scales. We work in Cartesian coordinates, looking afresh at dilates
  of the solution on X. We only need a compact set of centers there
  (`focus`). For the raw vacuum station, in all of its dilates, we will
  have a witness in a small fixed-radius ball around **every one** of these
  centers. Such a `Stock` is stable for cylinder perturbations; and it
  supplies witnesses in other domains by propagation and coordinate change.
* Turning weak comparisons (see `PRS.Vacuum.Geo.Turn`).
* Application to paired stations (`geoAPI`, via `cycling`). As for unpaced rendering, we
  take the ride with constant limiting reference, using an artificial multiple
  of the period. From the local statistical information we get the Killing
  witnesses exactly where needed. From the ride we get damping; and from both
  turned rides we obtain chamber weak comparison. We keep track of the actual
  period of the corrections.
* Also: stability under localized perturbations for just the seam witnesses.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Vacuum.Geo

set_option autoImplicit false
noncomputable section

open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open _root_.Filter _root_.Set Metric Real Ultra Cyl
open scoped Topology Matrix.Norms.Elementwise _root_.ContDiff
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

/-! ## Uniform speed -/

variable {g : Fabric} {p : ℕ}

def Speed (c : ℝ) (g : Fabric) : Prop :=
  ∀ x ∈ X, ∀ᶠ a in 𝓝 (met g x), ∀ v, bil a v v ≤ 0 → ‖v‖ ≤ c * |v 0|

lemma compact_image (hp : 0 < p) (he : Echo p g) (hg : IsCd 0 g) :
    IsCompact (g '' X) := by
  rw [show g '' X = g '' band 0 (0 + shift p) from ?_]
  · exact (isCompact_band _ _).image_of_continuousOn
      (fun _ h => (hg.continuousAt h.1).continuousWithinAt)
  · refine Subset.antisymm ?_ (image_mono (band_subset_X _ _))
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨m, hm⟩ := exists_dy_mem_band hx 0 (Int.natCast_pos.mpr hp)
    exact ⟨_, hm, he.int_mul m x⟩

lemma speed_margin (hp : 0 < p) (he : Echo p g) (hg : IsCd 0 g) (hs : Good g) :
    ∃ c > 1, ∃ δ > 0, ∀ h : Fabric, CdBall 0 (h - g) δ → Speed c h := by
  have hk := compact_image hp he hg
  obtain ⟨c, hc, hs⟩ := exists_uniform_speed (hk.image EAlg.mat.continuous)
    (by rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact hs x hx)
  have h : {a | ∀ᶠ m in 𝓝 (EAlg.mat a), ∀ v, bil m v v ≤ 0 → ‖v‖ ≤ c * |v 0|}
      ∈ 𝓝ˢ (g '' X) := by
    apply mem_nhdsSet_iff_forall.mpr
    intro x hx
    exact (EAlg.mat.continuous.tendsto x).eventually
      (hs.filter_mono (nhds_le_nhdsSet (mem_image_of_mem _ hx))).eventually_nhds
  obtain ⟨δ, hd, hδ⟩ := (hasBasis_nhdsSet_cthickening hk).mem_iff.mp h
  refine ⟨_, lt_add_of_pos_left 1 hc, δ, hd, fun v hv x hx => ?_⟩
  have hd' : dist (v x) (g x) ≤ δ := by rw [dist_eq_norm]; exact hv.eval x
  have hi := hδ (mem_cthickening_of_dist_le _ _ _ _ (mem_image_of_mem g hx) hd')
  exact hi.mono (fun a ha y hy => (ha y hy).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (abs_nonneg _)))

/-! ## Cartesian focus and its brightness -/

def lantern (b : Bool) : Set (V 4) :=
  (fun y => into b (tx 0 y)) '' {y | rad y = 0.113}

def focus : Set (V 4) :=
  txCLE 3 '' (Icc (-0.001) 0.001 ×ˢ {y | rad y = 0.125}) ∪
    ⋃ b, lantern b

lemma focus_rim {q : ℝ} {y : V 3} (hq : |q| ≤ 0.001) (hy : rad y = 0.125) :
    tx q y ∈ focus :=
  .inl ⟨(q, y), ⟨abs_le.mp hq, hy⟩, rfl⟩

lemma rim_band {x : V 4} (hx : |x 0| < rad (sp x)) :
    x ∈ ofI '' {z | rad (sp z) ∈ Ioo (0.125 ^ 2 / 0.13) 0.13} := by
  have hn := rad_pos_iff.mp ((abs_nonneg _).trans_lt hx)
  have hn' : x ∈ X := domI_subset_X (.inl hn)
  obtain ⟨hx', h₁, h₂⟩ := near_rim hn' hx.le false
  exact ⟨outof false x, ⟨lt_of_lt_of_le (by norm_num) h₁, h₂.trans_lt (by norm_num)⟩,
    into_outof hx'⟩

lemma focus_lit (hl : Lit g) {x : V 4} (hx : x ∈ focus) : Coord.ricci (met g) x ≠ 0 := by
  rcases hx with ⟨⟨q, y⟩, ⟨hq, hy⟩, rfl⟩ | hx
  · change rad y = 0.125 at hy
    have hh : |(tx q y) 0| < rad (sp (tx q y)) := by
      rw [tx_zero, sp_tx, hy]
      exact (abs_le.mpr hq).trans_lt (by norm_num)
    obtain ⟨z, ⟨hlow, hhigh⟩, hz⟩ := rim_band hh
    change Coord.ricci _ (tx q y) ≠ 0
    rw [← hz]
    exact hl false z (.inr ⟨le_trans (by norm_num) hlow.le, hhigh.le⟩)
  · obtain ⟨b, y, (hy : rad y = _), rfl⟩ := mem_iUnion.mp hx
    apply hl
    rw [sp_tx, hy]
    exact .inr ⟨by norm_num, by norm_num⟩

lemma rim_box (q : ℝ) {y : V 3} (hy : rad y = 0.125) :
    closedBall (tx q y) 0.001 ⊆ X := by
  rintro _ h rfl
  rw [mem_closedBall, dist_zero_left, norm_tx, max_le_iff] at h
  have hr := rad_le y
  have h3 : √(↑(3 : ℕ) : ℝ) ≤ 2 := (Real.sqrt_le_iff).mpr (by norm_num)
  rw [hy] at hr
  have := hr.trans (mul_le_mul h3 h.2 (norm_nonneg _) (by norm_num))
  norm_num at this

lemma exists_seam_focus :
    ∃ x ∈ focus, ∀ᶠ z in 𝓝 x,
      z ∈ ofI '' {u | rad (sp u) ∈ Ioo (0.125 ^ 2 / 0.13) 0.13} ∩
          {u | rad u ∈ Ioo (1 / 128) (3 / 16)} := by
  let y : V 3 := Pi.single 0 0.125
  have hy : rad y = 0.125 := by
    simp only [y, rad, single_dotProduct, Pi.single_eq_same]
    exact Real.sqrt_mul_self (by norm_num)
  have hr : rad (tx 0 y) ∈ Ioo (1 / 128) (3 / 16) := by
    rw [rad_tx, hy, zero_pow (by decide), zero_add, Real.sqrt_sq (by norm_num)]
    constructor <;> norm_num
  have hs : ∀ᶠ z in 𝓝 (tx 0 y), |z 0| < rad (sp z) := by
    apply (isOpen_lt (continuous_apply 0).abs (continuous_rad.comp continuous_sp)).eventually_mem
    change |tx 0 y 0| < rad (sp (tx 0 y))
    rw [sp_tx, hy, tx_zero]
    norm_num
  refine ⟨tx 0 y, focus_rim (by norm_num) hy, ?_⟩
  filter_upwards [hs, (continuous_rad.tendsto _).eventually (isOpen_Ioo.eventually_mem hr)]
    with z hz hr using ⟨rim_band hz, hr⟩

lemma compact_lantern (b : Bool) : IsCompact (lantern b) :=
  (isCompact_rad_eq _).image ((contDiff_into b).continuous.comp
    ((txCLE 3).continuous.comp (continuous_const.prodMk continuous_id)))

lemma lantern_port (b : Bool) : lantern b ⊆ port b := by
  rintro _ ⟨_, _, rfl⟩
  exact into_mem _ _

lemma compact_focus : IsCompact focus :=
  ((isCompact_Icc.prod (isCompact_rad_eq 0.125)).image (txCLE 3).continuous).union
    (isCompact_iUnion compact_lantern)

lemma focus_X : focus ⊆ X := by
  rintro x (⟨⟨q, y⟩, ⟨_, hy⟩, rfl⟩ | hx)
  · exact rim_box q hy (mem_closedBall_self (by norm_num))
  · obtain ⟨b, hx⟩ := mem_iUnion.mp hx
    exact port_subset b (lantern_port b hx)

/-! ## Sending the Cartesian witness into a chamber -/

def launch (b : Bool) (z : V 4) := into b (Mirror.timeFlip z)

/-- Inverse chart, plus a time shift to arbitrary chamber time. -/
def send (b : Bool) (t : ℝ) (x : V 4) :=
  Mirror.timeFlip (outof b x) + tx t 0

lemma flip_cd : ContDiff ℝ ∞ Mirror.timeFlip :=
  (contDiff_apply ℝ ℝ 0).neg.tx contDiff_sp

lemma launch_cd (b : Bool) : ContDiff ℝ ∞ (launch b) := (contDiff_into b).comp flip_cd

variable {b : Bool} {x : V 4}

lemma send_cd (hx : x ∈ port b) (t : ℝ) : ContDiffAt ℝ ∞ (send b t) x :=
  (flip_cd.contDiffAt.comp x (contDiffAt_outof hx)).add contDiffAt_const

lemma launch_send (hx : x ∈ port b) (t : ℝ) :
    (launch b ∘ send b t) =ᶠ[𝓝 x] (exp t • ·) := by
  filter_upwards [(isOpen_port b).eventually_mem hx] with y hy
  have e : Mirror.timeFlip (send b t y) = outof b y + tx (-t) 0 := by
    simp only [send, Mirror.timeFlip, Pi.add_apply, sp_add, tx_zero, sp_tx, neg_add_rev,
      neg_neg]
    rw [add_comm (-t), tx_add, tx_sp]
  rw [Function.comp_apply, launch, e, into_shift, neg_neg, into_outof hy]

lemma jac_both (hx : x ∈ port b) (t : ℝ) :
    (jacmat (launch b) (send b t x)).det ≠ 0 ∧ (jacmat (send b t) x).det ≠ 0 := by
  have j := (launch_send hx t).jacmat_eq
  rw [Ward.jac_scale, jacmat_comp ((launch_cd b).differentiable (by simp) _)
    ((send_cd hx t).differentiableAt (by simp))] at j
  rw [← mul_ne_zero_iff, ← Matrix.det_mul, j]
  simp

lemma launch_jac (b : Bool) (z : V 4) : (jacmat (launch b) z).det ≠ 0 := by
  have h := (jac_both (into_mem b (Mirror.timeFlip z)) 0).1
  simpa [send, Mirror.timeFlip] using h

lemma send_maps :
    ∀ᶠ r in 𝓝 (0 : ℝ), ∀ b y, rad y = 0.113 → ∀ x ∈ ball (into b (tx 0 y)) r,
      x ∈ port b ∧ ∀ t, send b t x ∈ ball (tx t y) 0.00001 := by
  rw [eventually_all]
  intro b
  obtain ⟨ρ, hp, hs⟩ := (compact_lantern b).exists_cthickening_subset_open (isOpen_port b)
    (lantern_port b)
  let f := fun x => Mirror.timeFlip (outof b x)
  have hf : ∀ x ∈ lantern b, ContinuousAt f x := fun x hx =>
    flip_cd.continuous.continuousAt.comp (contDiffAt_outof (lantern_port b hx)).continuousAt
  have hd := (compact_lantern b).uniformContinuousAt_of_continuousAt f hf
    (dist_mem_uniformity (by norm_num : (0 : ℝ) < 0.00001))
  obtain ⟨δ, dp, hd⟩ := mem_uniformity_dist.mp hd
  filter_upwards [ge_mem_nhds hp, ge_mem_nhds dp] with r hr hr' y hy x hx
  have hy' : into b (tx 0 y) ∈ lantern b := ⟨_, hy, rfl⟩
  rw [mem_ball] at hx
  refine ⟨hs (mem_cthickening_of_dist_le _ _ _ _ hy' (hx.le.trans hr)), fun t => ?_⟩
  have h0 : dist (f (into b (tx 0 y))) (f x) < 0.00001 :=
    hd (by rw [dist_comm]; exact hx.trans_le hr') hy'
  have e : f (into b (tx 0 y)) + tx t 0 = tx t y := by
    simp [f, Mirror.timeFlip, ← tx_add]
  rw [mem_ball, dist_comm, ← e, send, dist_add_right]
  exact h0

/-! ## Using the witnesses -/

open Coord

abbrev zoom (t : ℝ) (g : Fabric) : Fabric := g ∘ (exp t • ·)

def Stock (r : ℝ) (g : Fabric) : Prop :=
  ∀ t x, x ∈ focus → NoHomothety (met (zoom t g)) (ball x r)

lemma stock_shields [KillingAPI] {c : ℝ} (hc : 1 < c) :
    ∀ᶠ r in 𝓝 (0 : ℝ), 0 < r → ∀ h, Ward.Sound 2 h → Speed c h → Stock r h → Shields h := by
  obtain ⟨z, hz, hn⟩ := exists_seam_focus
  obtain ⟨δ, hp, hd⟩ := Metric.mem_nhds_iff.mp hn
  have hc' : 1 ≤ 16 * c := by linarith only [hc]
  have he : 0 < 0.001 / (16 * c) := div_pos (by norm_num) (one_pos.trans_le hc')
  filter_upwards [send_maps, ge_mem_nhds hp, ge_mem_nhds he] with r hm hr hr'
    hr0 h hh hs hw
  constructor
  · intro a q y ha hq hy
    obtain ⟨t, rfl⟩ : ∃ t, exp t = a := ⟨_, exp_log ha⟩
    have hsound : Ward.Sound 2 (zoom t h) := hh.scale ha
    refine ⟨c, hc, fun x hx => hs _ (smul_ne_zero ha.ne' (rim_box q hy hx)), ?_⟩
    exact (hw t _ (focus_rim hq hy)).larger isOpen_ball ⟨_, mem_ball_self hr0⟩ isOpen_ball
      (convex_ball _ _).isPreconnected
      (fun _ hx => hsound.metric (rim_box q hy (ball_subset_closedBall
        (ball_subset_ball (div_le_self (by norm_num) hc') hx)))) (ball_subset_ball hr')
  · intro b t y hy
    have hf : into b (tx 0 y) ∈ focus := .inr (mem_iUnion.mpr ⟨b, y, hy, rfl⟩)
    specialize hm b y hy
    change NoHomothety (pullback (launch b) (met h)) _
    refine (hw t _ hf).transfer isOpen_ball ⟨_, mem_ball_self hr0⟩ isOpen_ball
      (convex_ball _ _).isPreconnected
      (fun w _ => (hh.metric (show launch b w ∈ X from into_ne _ _)).pullback
        ((launch_cd b).contDiffAt.of_le (by decide)) (launch_jac b w)) (send b t)
      (fun _ hx => (hm _ hx).2 t)
      (fun _ hx => (send_cd (hm _ hx).1 t).of_le (by decide))
      (fun _ hx => (jac_both (hm _ hx).1 t).2)
      (b := (exp t ^ 2)⁻¹) (by positivity) ?_
    intro x hx
    have hx' := (hm x hx).1
    rw [Pi.smul_apply, ← pullback_comp ((launch_cd b).differentiable (by simp) _)
      ((send_cd hx' t).differentiableAt (by simp)),
      (pullback_congr (launch_send hx' t) (met h)).eq_of_nhds,
      Ward.pullback_scale, Pi.smul_apply, inv_smul_smul₀ (by positivity)]
    rfl
  · intro j
    refine ⟨z, r, hr0, (ball_subset_ball hr).trans hd, ?_⟩
    have hw := hw (shift j) z hz
    rw [zoom, exp_shift] at hw
    exact hw.noKilling

/-! ## Producing the stock from fixed-ball witnesses -/

def ClearRadius (r : ℝ) : Prop := ∀ x ∈ focus, closedBall x r ⊆ X

lemma ev_clear : ∀ᶠ r in 𝓝 0, ClearRadius r := by
  obtain ⟨δ, hp, hd⟩ := compact_focus.exists_cthickening_subset_open isOpen_X focus_X
  filter_upwards [ge_mem_nhds hp] with r hr x hx y hy
  exact hd (mem_cthickening_of_dist_le _ _ _ _ hx ((mem_closedBall.mp hy).trans hr))

lemma shadow {α : Type*} [TopologicalSpace α] {s : Set α} (hs : IsCompact s)
    {u : Hy α} (hu : Ev (u ∈ s)) : ∃ a ∈ s, Tendsto @u uf (𝓝 a) :=
  hs.ultrafilter_le_nhds (ultra.map @u) (le_principal_iff.mpr hu)

variable {r : ℝ} {v : Hy Fabric}

lemma stock_halo [KillingAPI] (hr : ClearRadius r) (hv : Ev (Ward.Sound 2 v))
    (hw : ∀ (t : Hy ℝ), ∀ x ∈ focus, ∃ s ∈ Ioo 0 r,
      Ev (NoHomothety (met (zoom t v)) (ball x s))) :
    Ev (Stock r v) := by
  unfold Stock
  apply ev_forall.mpr; intro t
  apply ev_forall.mpr; intro y
  apply ev_imp.mpr; intro hy
  obtain ⟨x, hx, hlim⟩ := shadow compact_focus hy
  obtain ⟨s, hs, hw⟩ := hw t x hx
  have hm : Ev (s + dist x y ≤ r) :=
    (tendsto_const_nhds.add (tendsto_const_nhds.dist hlim)).eventually
      (ge_mem_nhds (by simpa using hs.2))
  filter_upwards [hv, hy, hw, hm] with i hv hy hw hm
  exact hw.larger isOpen_ball ⟨_, mem_ball_self hs.1⟩ isOpen_ball (convex_ball _ _).isPreconnected
    (fun _ hz => (hv.scale (exp_pos t)).metric (hr _ hy (ball_subset_closedBall hz)))
    (ball_subset_ball' hm)

/-! ## Stock stability via compactness of dilates -/

variable {k : ℕ}

lemma split_period (hp : 0 < p) (t : Hy ℝ) :
    ∃ (m : Hy ℤ) (u : ℝ), Tendsto (fun (_ : UIdx) => t - shift (m * p)) uf (𝓝 u) := by
  have h : Ev (∃ m : ℤ, t - shift (m * p) ∈ Icc 0 (shift p)) := by
    apply Ev.of_forall
    intro i
    have h := shift_pos (Int.natCast_pos.mpr hp)
    obtain ⟨m, hm⟩ := (existsUnique_sub_zsmul_mem_Ico h t 0).exists
    rw [zero_add, zsmul_eq_mul, ← shift_mul] at hm
    exact ⟨_, Ico_subset_Icc_self hm⟩
  obtain ⟨m, hm⟩ := ev_exists.mp h
  obtain ⟨u, _, hu⟩ := shadow isCompact_Icc hm
  exact ⟨m, u, hu⟩

lemma recenter_tends (he : Echo p g) (hg : IsCd k g) (hv : (cdGauge k).Tendsto @v uf g)
    (m : Hy ℤ) :
    TendsCOn k uf (fun _ => recenter (m * p) v) g X := by
  apply of_cdGauge_tendsto hg
  intro ε hp
  filter_upwards [hv ε hp] with i hv
  have h := CdBall.recenter hv (m * p)
  rw [map_sub, show recenter (m * p) g = g from funext (he.int_mul m)] at h
  exact h

lemma zoom_tends (hp : 0 < p) (he : Echo p g) (hg : IsCd k g) (hv : (cdGauge k).Tendsto @v uf g)
    (t : Hy ℝ) :
    ∃ u : ℝ, TendsCOn k uf (fun _ => zoom t v) (zoom u g) X := by
  obtain ⟨m, u, hu⟩ := split_period hp t
  have eq : (fun (_ : UIdx) => zoom t v) =
      (fun (_ : UIdx) => zoom (t - shift (m * p)) (recenter (m * p) v)) := by
    funext i x
    simp only [zoom, Function.comp_apply, recenter_apply, dy, smul_smul]
    rw [← exp_shift, ← exp_add, add_sub_cancel]
  refine ⟨u, ?_⟩
  rw [eq]
  intro x hx
  exact ((tendsCAt_const (continuous_exp.continuousAt.tendsto.comp hu)).smul tendsCAt_id).andThen
    (recenter_tends he hg hv m _ (smul_ne_zero (exp_pos u).ne' hx))

lemma margin {α : Type} (P : α → Prop) (R : α → ℝ → Prop)
    (h : ∀ (a : Hy α) (ε : Hy ℝ), Tendsto @ε uf (𝓝 0) → Ev (R a ε) → Ev (P a)) :
    ∃ ε > 0, ∀ a, R a ε → P a := by
  have he : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ a, R a ε → P a :=
    eventually_iff_near.mpr fun ε he => ev_forall.mpr fun a => ev_imp.mpr (h a ε he)
  exact (eventually_mem_nhdsWithin.and (he.filter_mono
    (nhdsWithin_le_nhds (s := Ioi 0)))).exists

lemma ball_tends {ε : Hy ℝ} (he : Tendsto @ε uf (𝓝 0)) (hv : Ev (CdBall k (v - g) ε)) :
    (cdGauge k).Tendsto @v uf g := by
  intro δ hd
  filter_upwards [hv, he.eventually (ge_mem_nhds hd)] with _ hv h using hv.mono h

lemma stock_open [KillingAPI] [RobustAPI] (hp : 0 < p) (he : Echo p g)
    (hg : Good g) (hc : IsCd 50 g) (hr : 0 < r) (hx : ClearRadius r) (hw : Stock r g) :
    ∃ ε > 0, ∀ h : Fabric, Ward.Sound 2 h ∧ CdBall 1 (h - g) ε → Stock r h := by
  apply margin
  intro h ε hε hh
  refine stock_halo hx hh.left ?_
  intro t x hx'
  obtain ⟨u, hu⟩ := zoom_tends hp he (hc.of_le (by decide)) (ball_tends hε hh.right) t
  have hgood : Ward.Sound 50 g := ⟨hg, fun _ hy => hc.contDiffAt hy⟩
  have hz : Ward.Sound 50 (zoom u g) := hgood.scale (exp_pos u)
  obtain ⟨s, hs, hw⟩ := (hw u x hx').inset_ball hr
    (fun _ hy => (hz.of_le (by decide)).metric (hx x hx' (ball_subset_closedBall hy)))
  have hsub : closedBall x s ⊆ X := (closedBall_subset_closedBall hs.2.le).trans (hx x hx')
  obtain ⟨δ, hδ, hd⟩ := Ward.robust_met hz hs.1 hsub hw
  refine ⟨s, hs, ?_⟩
  have hcl := Ward.close_eventually (isCompact_closedBall x s) hδ (fun y hy => hu y (hsub hy))
  filter_upwards [hh.left, hcl] with i hh hcl using hd _ (hh.scale (exp_pos t)) hcl

/-- Fixed-ball local witness hypothesis on the raw vacuum, at every dilation
and every bright point, suffices to produce the hardened shields. -/
theorem hardened [KillingAPI] [RobustAPI] (heg : Echo 1 g)
    (hg : Good g) (hcg : IsCd 0 g) (hl : Lit g)
    (hv : Ev (Good v ∧ IsCd 50 v ∧ ∃ p > 0, Echo p v))
    (hm : (cdGauge 0).Tendsto @v uf g)
    (hw : ∀ (t : Hy ℝ) {x s}, 0 < s → closedBall x s ⊆ X → ricci (met g) x ≠ 0 →
      Ev (NoHomothety (met (v ∘ (exp t • ·))) (ball x s))) :
    Ev (Hardened v) := by
  obtain ⟨c, hc, δ, hδ, hd⟩ := speed_margin one_pos heg hcg hg
  obtain ⟨r, hr, hx, hbase⟩ := (eventually_mem_nhdsWithin.and
    ((ev_clear.and (stock_shields hc)).filter_mono (nhdsWithin_le_nhds (s := Ioi 0)))).exists
  have hw : Ev (Stock r v) := by
    apply stock_halo hx
    · filter_upwards [hv] with i hv
      exact ⟨hv.1, fun x hx => (hv.2.1.of_le (by decide)).contDiffAt hx⟩
    · intro t x hx'
      obtain ⟨s, hpos, hs⟩ := exists_between (show 0 < r from hr)
      exact ⟨s, ⟨hpos, hs⟩, hw t hpos ((closedBall_subset_closedBall hs.le).trans (hx x hx'))
        (focus_lit hl hx')⟩
  filter_upwards [hv, hm _ (half_pos hδ), hw] with i hv hm hw
  obtain ⟨hv, hcv, p, hpos, he⟩ := hv
  obtain ⟨ε, hε, hopen⟩ := stock_open hpos he hv hcv hr hx hw
  refine ⟨_, lt_min hε (half_pos hδ), ?_⟩
  intro h hgood hch hb
  have hh : Ward.Sound 2 h := ⟨hgood, fun _ hy => hch.contDiffAt hy⟩
  refine hbase hr h hh (hd _ ?_) (hopen _ ⟨hh, CdBall.mono hb (min_le_left _ _)⟩)
  have hsum := (cdGauge_valid 0).add
    ((CdBall.mono hb (min_le_right _ _)).lower (Nat.zero_le _)) hm
  rwa [sub_add_sub_cancel, add_halves] at hsum

/-! ## Brightness stability -/

lemma ricci_center (g : Fabric) (b : Bool) (t : ℝ) (y : V 3) :
    ricci (met (zoom t g)) (into b (tx 0 y)) ≠ 0 ↔
    ricci (met g) (into b (tx (-t) y)) ≠ 0 := by
  have h := into_shift b (tx 0 y) (-t)
  rw [← tx_add, zero_add, add_zero, neg_neg] at h
  change ricci (fun z => met g (exp t • z)) _ ≠ 0 ↔ _
  rw [ricci_comp_smul, h]
  simp

lemma ricci_limit (hm : TendsCOn 2 uf (@v) g X)
    {z : Hy (V 4)} (hx : x ∈ X) (hz : Tendsto @z uf (𝓝 x)) (hs : Good g) :
    Tendsto (fun (_ : UIdx) => ricci (met v) z) uf (𝓝 (ricci (met g) x)) := by
  have ht : TendsCAt 2 uf (fun _ => met v) (met g) x :=
    (hm x hx).post EAlg.mat.contDiff.contDiffAt
  have hk := ht.riemannUp (k := 0) (by decide) (hs x hx).det_ne
  apply tendsto_matrix.mpr
  intro j l
  unfold ricci
  simp only [Matrix.of_apply]
  exact tendsto_finsetSum _ (fun i _ =>
    ((((hk.apply i).apply j).apply i).apply l).tendsto_apply hz)

public theorem litAPI : LitAPI where
  stable {g} hs he hc hl := by
    apply margin
    intro v ε ht hd
    unfold Lit
    apply eventually_all.mpr
    intro b
    apply ev_forall.mpr; intro z
    apply ev_imp.mpr; intro hz
    have hk : IsCompact {y : V 3 | rad y ∈ insert 0.099 (Icc 0.112 0.13)} := by
      have : IsCompact {y : V 3 | rad y ∈ Icc 0.112 0.13} :=
        (isCompact_rad_le _).of_isClosed_subset (isClosed_Icc.preimage continuous_rad)
          (fun _ hy => hy.2)
      exact (isCompact_rad_eq 0.099).union this
    obtain ⟨y, hy, hy'⟩ := shadow hk (u := sp z) hz
    have hlim : Tendsto (fun (_ : UIdx) => into b (tx 0 (sp z))) uf (𝓝 (into b (tx 0 y))) :=
      ((contDiff_into b).continuous.tendsto _).comp
        (((txCLE 3).continuous.tendsto _).comp (tendsto_const_nhds.prodMk_nhds hy'))
    obtain ⟨u, hu⟩ := zoom_tends one_pos he hc (ball_tends ht hd) (-(z 0))
    have h := ricci_limit hu (into_ne _ _) hlim
      (fun _ hx => hs _ (smul_ne_zero (exp_pos u).ne' hx))
    have hn := (ricci_center g b u y).mpr (hl _ _ (by simpa using hy))
    filter_upwards [h.eventually_ne hn] with i hi
    have hn := (ricci_center v b (-(z 0)) (sp z)).mp hi
    rwa [neg_neg, tx_sp] at hn

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.PRS] attribute [instance] SmoothBranching.PRS.Vacuum.Geo.litAPI

/-! ## Stability in both Cartesian frames -/

public theorem faceAPI : FaceAPI where
  stable {g p} hp he hc hb := by
    apply margin
    intro v ε ht hd
    apply eventually_all.mpr
    intro b
    obtain ⟨δ, pd, hb⟩ := (hb b).uniform hp (he.face b)
      (fun _ hx => (contDiffAt_face (by decide) hx
        (hc.contDiffAt (turn_mem.mpr hx))).continuousAt.continuousWithinAt)
    suffices Ev (∀ x ∈ X, dist (face b v x) (face b g x) < δ) from this.mono fun h => hb _ h
    apply ev_forall.mpr; intro x
    apply ev_imp.mpr; intro hx
    obtain ⟨y, hy, hy'⟩ := shadow (isCompact_rad_eq 1) (u := dir x)
      (hx.mono fun hx => rad_dir hx)
    have hyX : y ∈ X := rad_pos_iff.mp (lt_of_lt_of_eq one_pos hy.symm)
    have hj := ((contDiffAt_turn b hyX).jacmat (r := 0)
      (by decide)).continuousAt.tendsto.comp hy'
    have hv : Tendsto (fun (_ : UIdx) => (v - g) (turn b x)) uf (𝓝 0) := by
      refine squeeze_zero_norm' ?_ ht
      filter_upwards [hd, hx] with i hd hx using hd _ (turn_mem.mpr hx)
    have hp := ((EAlg.mat.continuous.tendsto _).comp hv).pull hj
    rw [map_zero, zero_pull] at hp
    have hp := ((EAlg.ten.continuous.tendsto _).comp hp).norm
    rw [map_zero, norm_zero] at hp
    filter_upwards [hx, hp.eventually (gt_mem_nhds pd)] with i hx hp
    rw [dist_eq_norm, ← Pi.sub_apply, ← face_sub, face_apply _ _ hx,
      ← jac_turn_smul b (inv_pos.mpr (rad_pos_iff.mpr hx)) x]
    exact hp

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.PRS] attribute [instance] SmoothBranching.PRS.Vacuum.Geo.faceAPI

/-! ## Comparing after a turn -/

open Sphere Bichar ChangeFace
open scoped _root_.Matrix

section
variable {P : Hy ℕ} {f : Hy Fabric} {d : Hy Corr}
variable [ChangeAPI] (R : Ride 4 P v f d (fun _ => g))
include R

lemma imitates {p : Hy ℕ} (he : Echo 1 g) (hc : IsCd 0 g) (hg : ∀ b, Base (face b g))
    (hf : Ev (Echo p f))
    (hv : Ev (0 < p ∧ Echo p v ∧ IsCd 5 v)) (hd : Ev (CorrEcho p d))
    (hm : (cdGauge 0).Tendsto @v uf g) : Imitates p v g := by
  have rf (b) := ride_face R (by decide) (fun _ => hc.at_zero)
    (hv.mono fun h => h.2.2.at_zero) b (fun _ => hg b)
  have hb : Ev (∀ b, Base (face b v)) := eventually_all.mpr (fun b => (rf b).base)
  constructor
  · filter_upwards [hv, hb] with _ hv hb using ⟨hv.1, hv.2.1, hv.2.2, hb⟩
  · intro b
    have h := (rf b).swim_i (by decide)
    refine ⟨backCorr .i (face b f) (face b v) (turned b f v d), ?_, ?_⟩
    · filter_upwards [hv, hf, hd, h.regular] with _ hv hf hd hr
      have hd := turned_echo b hf hv.2.1 hd
      unfold CorrEcho at hd
      rw [exp_shift] at hd
      exact ⟨backCorr_period .i (hf.face b) (hv.2.1.face b)
        (fun x => congrArg (fun c => c.fwd x) hd)
        (fun x => congrArg (fun c => c.bwd x) hd), fun z hz => (hr z hz).2⟩
    · intro k
      obtain ⟨_, ht⟩ := exists_tick (Cyl.shift P) (Cyl.shift k)
      exact (h.plus ht).toWeak
  · intro j
    simpa using recenter_tends he hc hm j

end

lemma metric_tends {P : Hy ℕ} {f : Hy Fabric} {d : Hy Corr}
    (R : Ride 4 P v f d (fun _ => g)) (he : Echo 1 g) (hc : IsCd 0 g)
    (hv0 : Ev (v 0 = 0)) :
    (cdGauge 0).Tendsto @v uf g := by
  refine (cd_small_iff_recenter (f := fun (_ : UIdx) => v - g) ?_).mpr ?_
  · filter_upwards [hv0] with _ h using sub_eq_zero.mpr (h.trans hc.at_zero.symm)
  intro j x hx
  have e (j : ℤ) : recenter j g = g := by
    funext y
    simpa [recenter_apply] using he.int_mul j y
  simp only [map_sub, e]
  obtain ⟨_, ht⟩ := exists_tick (Cyl.shift P) (fun [i : UIdx] => Cyl.shift (j i))
  have h := ((R.plus ht).metric x hx).clm EAlg.ten
  simp only [exp_shift, met, EAlg.ten_mat] at h
  have hm : TendsCAt 0 uf (fun i => recenter (j i) v - g) (g - g) x :=
    h.sub (hc.contDiffAt hx).tendsCAt
  rwa [sub_self] at hm

/-! ## Compactness in the station parameter -/

open Render Damping

structure Model (d : ℕ) (g : Fabric) : Prop where
  base (b : Bool) : Base (face b g)
  lit : Lit g
  css : IsCSS g
  damped : Damped d g
  cd : IsCd 100 g

variable {d : ℕ}

lemma Model.echo (h : Model d g) (p : ℕ) : Echo p g :=
  congrFun (h.css _ (by positivity))

def Criterion (m : ℕ) : Prop :=
  ∀ {d : ℕ} {g : Fabric} {p : Hy ℕ} {f v : Hy Fabric} {M : Hy ℝ},
    Near atTop M →
    Model d g →
    Ev (Model d f) → (cdGauge 100).Tendsto @f uf g →
    Ev (0 < p ∧ BaseRaw 100 p v) →
    Ev (Audition m M f v) →
    Imitates p v g ∧ Ev (Damped d v) ∧ Ev (Hardened v)

lemma of_criterion {m : ℕ} (h : Criterion m) : GeoAPI where
  transfer := by
    refine ⟨m, ?_⟩
    intro d K P hc hk hp
    have hg (g : Fabric) (hg : g ∈ K) : Model d g := by
      obtain ⟨hb, hl, hs, hd⟩ := hk g hg
      obtain ⟨_, ht⟩ := hc.mem hg
      exact ⟨hb, hl, hs, hd, ht.isCd⟩
    suffices ∀ᶠ M in atTop, ∀ f ∈ K, ∀ p, ∀ v : Fabric,
        (0 < p ∧ BaseRaw 100 p v) → Audition m M f v →
        Damped d v ∧ Hardened v ∧ P p v by
      obtain ⟨M, hm⟩ := eventually_atTop.mp this
      refine ⟨max M 2, le_max_right _ _, fun M' hM f hf p v hp hv =>
        hm _ ((le_max_left _ _).trans hM) f hf p v ⟨hp, hv⟩⟩
    refine eventually_iff_near.mpr fun M hM => ev_forall.mpr fun f => ev_imp.mpr fun hf =>
      ev_forall.mpr fun p => ev_forall.mpr fun v => ev_imp.mpr fun hv => ev_imp.mpr fun ht => ?_
    obtain ⟨g, hg', hr⟩ := hc.lim hf
    obtain ⟨hi, hd, hh⟩ := h hM (hg g hg') (hf.mono fun h => hg _ h) hr hv ht
    exact hd.and (hh.and (hp _ hg' _ _ hi))

/-! ## Using a long ride, local brightness, and short covariance -/

open Geometry

public theorem geoAPI [EAlg.GeometryAPI] [Kernel.API] [Kernel.LocalBrightAPI]
    [KillingAPI] [RobustAPI] [ChangeAPI] [CycleAPI] :
    GeoAPI := by
  obtain ⟨m, cycle⟩ := cycling
  apply of_criterion (m := m)
  intro d g p f v M hM hg hf ht hv hw
  obtain ⟨N, hl⟩ := Rowing.exists_long_repeat hv.left
  have hgoal : Ev (Goal 100 m (N*p) M f v) :=
    (hv.and hw).mono fun ⟨hv, hw⟩ => ⟨hv.2.of_dvd (dvd_mul_left ..), hw⟩
  have h : Rowing.Local 100 f g := of_cdGauge_tendsto hg.cd ht
  obtain ⟨_, R, he, bright⟩ := cycle (k := 4) (w := fun _ => g)
    (by decide) (by decide) hM (.once hl) hgoal
    (hf.mono fun hf => ⟨hf.echo _, hf.cd⟩) (fun _ => hg.base false) (fun _ => rfl)
    (fun _ => h.replace (hf.mono fun hf => (Rowing.zoom_fixed hf.css _).symm))
  have hc := hg.cd.of_le (show 0 ≤ _ from bot_le)
  have hm := metric_tends R (hg.echo _) hc (hv.mono fun h => h.2.cd.at_zero)
  refine ⟨?_, R.damped (by decide) (fun _ => hg.damped),
    hardened (hg.echo _) (hg.base false).good hc hg.lit ?_ hm ?_⟩
  · refine imitates R (hg.echo _) hc hg.base (hf.mono fun h => h.echo _)
      (hv.mono fun h => ⟨h.1, h.2.echo, h.2.cd.of_le (by decide)⟩) ?_ hm
    filter_upwards [he, hf, hv.right] with _ he hf hv using he p (hf.echo _) hv.echo
  · exact hv.mono fun h => ⟨h.2.good, h.2.cd.of_le (by decide), _, h.1, h.2.echo⟩
  · intro t x r
    obtain ⟨_, ht⟩ := exists_tick (Cyl.shift (N * p : ℕ)) t
    exact bright ht

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.PRS] attribute [instance] SmoothBranching.PRS.Vacuum.Geo.geoAPI

/-! ## Localized stability on the seam -/

lemma jet_error {h : Fabric} (hx : 1 / 128 ≤ rad x) {δ : ℝ} (hd : 0 ≤ δ)
    (hb : ‖rj1 h x - rj1 g x‖ ≤ δ / 512) :
    ‖h x - g x‖ ≤ δ ∧ ‖fderiv ℝ h x - fderiv ℝ g x‖ ≤ δ := by
  rw [Prod.norm_def, max_le_iff] at hb
  refine ⟨hb.1.trans (div_le_self hd (by norm_num)), ?_⟩
  have e : ∑ _ : Fin 4, δ / 4 = δ := by simp; ring
  refine (norm_clm_le_sum _).trans (le_trans (Finset.sum_le_sum fun i _ => ?_) e.le)
  have hpi : ‖rpd i h x - rpd i g x‖ ≤ δ / 512 :=
    (norm_le_pi_norm _ i).trans hb.2
  rw [rpd, rpd, ← smul_sub, norm_smul, Real.norm_of_nonneg (rad_nonneg _)] at hpi
  have hpi := (mul_le_mul_of_nonneg_right hx (norm_nonneg _)).trans hpi
  change ‖pd i h x - pd i g x‖ ≤ δ / 4
  linarith only [hpi]

open Outward.Exact Outward.Exact.Bog

abbrev patch := seamU ∩ bandU (1 / 128) (3 / 16)

lemma dy_seam (j : ℤ) (hx : x ∈ patch) : dy j x ∈ seam := by
  obtain ⟨z, hz, rfl⟩ := hx.1
  refine ⟨tx (z 0 - Cyl.shift j) (sp z), ?_, ?_⟩
  · rw [mem_ofPred, sp_tx]
    exact Ioo_subset_Icc_self hz
  · rw [ofI_shift, exp_shift, tx_sp]
    rfl

lemma witness_open [KillingAPI] [RobustAPI] (hg : Ward.Sound 50 g) (hw : Bog.Witness g patch) :
    ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ h, Ward.Sound 2 h → (∀ x ∈ patch, ‖rj1 h x - rj1 g x‖ ≤ ε) →
      Bog.Witness h patch := by
  have hx : patch ⊆ X := fun _ hx => rad_pos_iff.mp (lt_trans (by norm_num) hx.2.1)
  obtain ⟨x, r, hr, hsub, hw⟩ := hw
  obtain ⟨s, hs, hw⟩ := hw.inset_ball hr
    (fun _ hy => (hg.of_le (by decide)).metric (hx (hsub hy)))
  have hs' := (closedBall_subset_ball hs.2).trans hsub
  obtain ⟨δ, pd, hd⟩ := Ward.robust_met hg hs.1 (hs'.trans hx) hw
  obtain ⟨η, pe, he⟩ := Ward.close_of_c1 (E := EAlg.Ten ℝ) (isCompact_closedBall x s) pd
  filter_upwards [ge_mem_nhds (show 0 < η / 512 by positivity)] with _ he' h hh hb
  have e y (hy : y ∈ closedBall x s) :=
    jet_error (hs' hy).2.1.le pe.le ((hb y (hs' hy)).trans he')
  exact ⟨x, s, hs.1, ball_subset_closedBall.trans hs',
    hd _ hh (he (fun _ hy => (e _ hy).1) (fun _ hy => (e _ hy).2))⟩

lemma sound_recenter {n : ℕ∞ω} (hg : Ward.Sound n g) (j : ℤ) : Ward.Sound n (recenter j g) :=
  hg.scale (by positivity)

lemma jet_recenter (j : ℤ) (g : Fabric) (x : V 4) :
    rj1 (recenter j g) x = rj1 g (dy j x) :=
  congrFun (rj1_dilate (by positivity) g) x

public theorem seamAPI [KillingAPI] [RobustAPI] : SeamAPI where
  stable {g p} he hp hg hc hw := by
    have hs : Ward.Sound 50 g := ⟨hg, fun _ hy => hc.contDiffAt hy⟩
    have hall : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ j ∈ Ico (0 : ℤ) p, ∀ h, Ward.Sound 2 h →
        (∀ x ∈ patch, ‖rj1 h x - rj1 (recenter j g) x‖ ≤ ε) → Bog.Witness h patch :=
      (eventually_all_finite (finite_Ico ..)).mpr fun j _ =>
        witness_open (sound_recenter hs j) (hw j)
    obtain ⟨ε, pe, he'⟩ := (eventually_mem_nhdsWithin.and
      (hall.filter_mono (nhdsWithin_le_nhds (s := Ioi 0)))).exists
    refine ⟨ε, pe, ?_⟩
    intro h hg hc hb j
    have hp : (0 : ℤ) < p := Int.natCast_pos.mpr hp
    specialize he' (j % p) ⟨Int.emod_nonneg _ hp.ne', Int.emod_lt_of_pos _ hp⟩
    have e : recenter (j % p) g = recenter j g := by
      have hh : recenter (j / p * p) g = g := funext (he.int_mul _)
      rw [Int.emod_def, mul_comm]
      conv_lhs => rw [← hh, ← recenter_add, sub_add_cancel]
    rw [e] at he'
    refine he' (recenter j h) (sound_recenter ⟨hg, fun _ hy => hc.contDiffAt hy⟩ j) ?_
    intro x hx
    rw [jet_recenter, jet_recenter]
    exact hb _ (dy_seam j hx)

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.PRS] attribute [instance] SmoothBranching.PRS.Vacuum.Geo.seamAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Vacuum.Geo
