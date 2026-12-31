module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Align.Map.Transform
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Align.Native
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Align.Chamber
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Align.ArenaSeed
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Align.World
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetric
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorBilinearSmooth
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricLocal
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsTensor
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Launch.Price
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Core and chamber comparisons

Assuming the blend relation to the cap exterior, the seed exterior:
* limits to the static blend at fixed core radii;
* solves in Canvas throughout limited core radii in the exterior.
The latter needs the spacelike slice condition at all times;
for this the switch in the blend is constant for large core times.

We also show passage of chamber conditions from the background,
and transfer of the station comparison including through the blend.

Finally, we assemble the arena data from the portrait via native
gauge and normal alignment, using these results to verify the
remaining conditions (`ArenaAPI`, `ArenaSeedAPI`, `WorldAPI`,
`ArenaPortraitAPI` and `ArenaChamberAPI`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Align

set_option autoImplicit false
noncomputable section
open scoped RealArith

section
namespace SeedLimit
open SmoothBranching.Extensions

open Ultra _root_.Filter Canvas Launch
open scoped _root_.ContDiff Real _root_.Matrix Topology Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

lemma limited {x : Hy ℝ} {x₀ : ℝ} (h : Near (𝓝 x₀) x) : x ≲ 1 :=
  let ⟨c, _, hc⟩ := h.bounded
  bound_one_iff.mpr ⟨c, hc.mono fun h => h.le⟩

lemma near_zero {E : Type*} [SeminormedAddCommGroup E] {x : Hy E}
    (h : ‖x‖ ≺ 1) : Near (𝓝 0) x := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [h.lt_mul hε] with _ h
  rw [abs_one, mul_one, abs_norm] at h
  rwa [dist_zero_right]

lemma tends_zero {p₀ : V 4} {f : Hy (V 4 → Mat 4 4)}
    (h : ∀ p : Hy (V 4), Near (𝓝 p₀) p →
      ∃ A : Hy ℝ, A ≺ 1 ∧ AllJetAt .base A f p) :
    TendsCAt ∞ uf (fun _ => f) 0 p₀ := by
  refine .infty fun k => .of_near_jet contDiffAt_const fun p hp => ?_
  obtain ⟨A, ha, hj⟩ := h p hp
  refine ⟨(hj k).cd, fun i hi => ?_⟩
  rw [iteratedFDeriv_zero]
  have hb := Budget.bound_base.mp ((hj i).iter (.of_forall le_rfl))
  exact near_zero (fun h => ha (h.trans hb))

lemma radius_near {p₀ : V 4} {p : Hy (V 4)} (hp : Near (𝓝 p₀) p) :
    Near (𝓝 (rad (sp p₀))) (rad (sp p)) :=
  hp.map (continuous_rad.comp continuous_sp).continuousAt

public lemma core_rev [Request] [Design] [Moment] [Canvas.API] (g : V 4 → Mat 4 4) :
    corePhysical (rev g) = Coord.pullback timeFlip (corePhysical g) := by
  unfold corePhysical
  rw [dilate_rev, phys_rev]
  funext p
  rw [rev, Coord.pullback, Canvas.API.jacmat_timeFlip]

section Limits

variable [Request] [Design] [Scene]

public structure Based (δ : ℝ) (a : Hy Arena) : Prop where
  δ_pos : 0 < δ
  world : World δ a.cap
  mass : a.mass - 1 ≺ 1
  blend : Ev (∀ p : V 4, 11000 ≤ rad (sp p) → m * rad (sp p) ≤ 0.03 →
    corePhysical a.seed =ᶠ[𝓝 p] Coord.pullback (efBlend a.mass) (corePhysical a.cap))

variable {δ : ℝ} {a : Hy Arena}

lemma cap_limit [EndAPI] (h : Based δ a) {p₀ : V 4} (hr : 5 < rad (sp p₀)) (τ : Hy ℝ) :
    TendsCAt ∞ uf (fun _ p => corePhysical a.cap (tx τ 0 + p)) schw p₀ := by
  have he (t : ℝ) (q : V 4) : schw (tx t 0 + q) = schw q := by
    simp only [schw, sp_add, sp_tx, zero_add]
  have hd : TendsCAt ∞ uf
      (fun _ p => (corePhysical a.cap - schw) (tx τ 0 + p)) 0 p₀ := by
    refine tends_zero fun p hp => ?_
    have hn : Near (𝓝 (rad (sp p₀))) (rad (sp (tx τ 0 + p))) := by
      simp only [sp_add, sp_tx, zero_add]
      exact radius_near hp
    have hh := hn.ev (lt_mem_nhds hr)
    have hb : 1 ≲ rad (sp (tx τ 0 + p)) - 3 :=
      .of_le (.of_forall zero_le_one) (hh.mono fun h => by rarith [h])
    obtain ⟨A, ha, hj⟩ := h.world.core_limit
      (hh.mono fun h' => by rarith [h', h.δ_pos]) (limited hn) hb
    exact ⟨A, ha, .comp_add_left _ hj⟩
  have ht := hd.add (EndAPI.smooth_schw (by rarith [hr])).tendsCAt
  simpa only [Pi.sub_apply, he, sub_add_cancel, Pi.zero_apply, zero_add] using ht

lemma mass_near (h : Based δ a) : Near (𝓝 (1 : ℝ)) a.mass := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [h.mass.lt_mul hε] with _ h
  rwa [abs_one, mul_one] at h

lemma pull_limit [BlendAPI] [EndAPI] (h : Based δ a) {p₀ : V 4}
    (hr : 9000 < rad (sp p₀)) (τ : Hy ℝ) :
    TendsCAt ∞ uf (fun _ => Coord.pullback (efBlend a.mass)
      (fun p => corePhysical a.cap (tx τ 0 + p))) seedStatic p₀ := by
  have hr' : 5 < rad (sp (efBlend 1 p₀)) := by
    have hp : 1 ≤ rad (sp p₀) := by rarith [hr]
    rw [BlendAPI.efBlend_radius _ hp]
    exact (show 5 < rad (sp p₀) by rarith [hr]).trans_le (BlendAPI.blendRadius_mem hp).1
  have he : TendsCAt ∞ uf (fun _ => efBlend a.mass) (efBlend 1) p₀ := by
    have hf := BlendAPI.smooth_efBlend (w := (1, p₀)) (by norm_num) hr
    exact ((tendsCAt_const (mass_near h).tendsto).prodMk contDiffAt_id.tendsCAt).andThen
      hf.tendsCAt
  exact (cap_limit h hr' τ).coord_pullback he

lemma blend_eq [Sparse] (h : Based δ a) {p : Hy (V 4)}
    (hr : Ev (11000 ≤ rad (sp p))) (hb : rad (sp p) ≲ 1) :
    Ev (corePhysical a.seed =ᶠ[𝓝 p]
      Coord.pullback (efBlend a.mass) (corePhysical a.cap)) := by
  have hm : Ev (m * rad (sp p) ≤ 0.03) := by price [hb]
  filter_upwards [h.blend, hr, hm] with _ h hr hm using h _ hr hm

lemma limit [Sparse] [BlendAPI] [EndAPI] (h : Based δ a) {p₀ : V 4}
    (hr : 12000 < rad (sp p₀)) :
    TendsCAt ∞ uf (fun _ => corePhysical a.seed) seedStatic p₀ := by
  have ht := pull_limit h (p₀ := p₀) (by rarith [hr]) 0
  simp only [show tx 0 (0 : V 3) = 0 by simp, zero_add] at ht
  refine ht.congr ((eventually_prod_near (fun p =>
    Coord.pullback (efBlend a.mass) (corePhysical a.cap) p = corePhysical a.seed p)).mpr
    fun p hp => ?_) (.refl _ _)
  have hn := radius_near hp
  exact (blend_eq h ((hn.ev (lt_mem_nhds hr)).mono fun h => by rarith [h])
    (limited hn)).mono fun h => h.eq_of_nhds.symm

public lemma seedAPI [Sparse] [BlendAPI] [EndAPI] [Canvas.API] [WarpAPI] [Arenas]
    (h : Based δ arena) : ArenaSeedAPI where
  limit dir p hr := by
    cases dir with
    | past => exact limit h hr
    | future =>
      have ht := limit h (p₀ := timeFlip p) (by rwa [sp_timeFlip])
      refine (ht.coord_pullback Canvas.API.smooth_timeFlip.contDiffAt.tendsCAt).congr ?_ ?_
      · exact .of_forall fun z => by
          let : UIdx := z.1
          change _ = corePhysical (rev arena.seed) z.2
          rw [core_rev]
      · filter_upwards [(continuous_rad.comp continuous_sp).continuousAt.eventually
          (lt_mem_nhds hr)] with q hq
        rw [Coord.pullback, Canvas.API.jacmat_timeFlip]
        exact BlendAPI.rev_seedStatic ((by norm_num : (9000:ℝ) ≤ 12000).trans_lt hq)
  initial {x} hr := by
    have hp : 12000 < rad (sp (tx 0 x)) := by rwa [sp_tx]
    refine (limit h hp).congr (.of_forall fun _ => rfl) ?_
    filter_upwards [(continuous_rad.comp continuous_sp).continuousAt.eventually
      (lt_mem_nhds hp), (continuous_apply 0).abs.continuousAt.eventually
      (gt_mem_nhds (show |tx 0 x 0| < 1 by simp))] with p hr ht
    change 12000 < rad (sp p) at hr
    exact WarpAPI.seedStatic_iso (by rarith [hr]) (by rarith [ht, hr])

end Limits

/-! ## Slice signature for the blend pullback -/

-- Clamp the time so it suffices to consider limited core times,
-- with the outer metric taken at an arbitrary time translate.

def clamp (p : V 4) : ℝ := max (-rad (sp p)) (min (p 0) (rad (sp p)))
def point (p : V 4) : V 4 := tx (clamp p) (sp p)
def delay (p : V 4) : ℝ := p 0 - clamp p

lemma delay_point (p : V 4) : tx (delay p) 0 + point p = p := by
  rw [point, delay, ← tx_add, zero_add, sub_add_cancel, tx_sp]

lemma point_sp (p : V 4) : sp (point p) = sp p := sp_tx ..

lemma delay_trichotomy (p : V 4) :
    delay p = 0 ∨ (point p 0 = rad (sp p) ∧ 0 ≤ delay p) ∨
    (point p 0 = -rad (sp p) ∧ delay p ≤ 0) := by
  rw [delay, point, tx_zero, clamp]
  have hr := rad_nonneg (sp p)
  rcases le_total (p 0) (rad (sp p)) with h | h
  · rw [min_eq_left h]
    rcases le_total (-rad (sp p)) (p 0) with h' | h'
    · rw [max_eq_right h', sub_self]
      exact .inl rfl
    rw [max_eq_left h']
    exact .inr (.inr ⟨rfl, sub_nonpos.mpr h'⟩)
  rw [min_eq_right h, max_eq_right (by rarith [hr])]
  exact .inr (.inl ⟨rfl, sub_nonneg.mpr h⟩)

lemma blend_delay [BlendAPI] (μ : ℝ) {p : V 4} (hp : 1 < rad (sp p)) :
    ∀ᶠ q in 𝓝 (point p), efBlend μ (tx (delay p) 0 + q) = tx (delay p) 0 + efBlend μ q := by
  have hr : ∀ᶠ q in 𝓝 (point p), 1 < rad (sp q) :=
    (continuous_rad.comp continuous_sp).continuousAt.eventually
      (lt_mem_nhds (show 1 < rad (sp (point p)) by rwa [point_sp]))
  have hc : Continuous (fun q : V 4 => rad (sp q) * (4/10)) :=
    (continuous_rad.comp continuous_sp).mul continuous_const
  rcases delay_trichotomy p with h | ⟨he, hd⟩ | ⟨he, hd⟩
  · simp [h]
  · have ht : ∀ᶠ q in 𝓝 (point p), rad (sp q) * (4/10) < q 0 :=
      hc.continuousAt.eventually_lt (continuous_apply 0).continuousAt
        (by rw [he, point_sp]; rarith [hp])
    filter_upwards [hr, ht] with q hr ht
    rw [BlendAPI.efBlend_past μ hr.le ht.le, BlendAPI.efBlend_past]
    · rw [sp_add, sp_tx, zero_add]; exact hr.le
    · rw [sp_add, sp_tx, zero_add, Pi.add_apply, tx_zero]
      rarith [hd, ht]
  · have ht : ∀ᶠ q in 𝓝 (point p), q 0 < -(rad (sp q) * (4/10)) :=
      (continuous_apply 0).continuousAt.eventually_lt hc.neg.continuousAt
        (by rw [he, point_sp]; rarith [hp])
    filter_upwards [hr, ht] with q hr ht
    rw [BlendAPI.efBlend_future μ hr.le ht.le, BlendAPI.efBlend_future]
    · rw [sp_add, sp_tx, zero_add, Pi.add_apply, tx_zero, ← tx_add, zero_add, add_sub_assoc]
    · rw [sp_add, sp_tx, zero_add]; exact hr.le
    · rw [sp_add, sp_tx, zero_add, Pi.add_apply, tx_zero]
      rarith [hd, ht]

lemma pull_delay [BlendAPI] (μ : ℝ) {p : V 4} (hp : 1 < rad (sp p)) (g : V 4 → Mat 4 4) :
    Coord.pullback (efBlend μ) g p =
      Coord.pullback (efBlend μ) (fun q => g (tx (delay p) 0 + q)) (point p) := by
  have he : (fun q => efBlend μ (tx (delay p) 0 + q)) =ᶠ[𝓝 (point p)]
      (fun q => tx (delay p) 0 + efBlend μ q) := blend_delay μ hp
  have h0 := he.eq_of_nhds
  have hd := he.fderiv_eq (𝕜 := ℝ)
  rw [delay_point] at h0
  rw [fderiv_comp_add_left, delay_point, fderiv_const_add] at hd
  have hj : jacmat (efBlend μ) p = jacmat (efBlend μ) (point p) :=
    Matrix.ext_of_mulVec_single fun _ => by rw [jacmat_mulVec, jacmat_mulVec, hd]
  rw [Coord.pullback, Coord.pullback, h0, hj]

lemma point_bound (p : V 4) : ‖point p‖ ≤ rad (sp p) := by
  rw [point, norm_tx, Real.norm_eq_abs]
  exact max_le (abs_le.mpr ⟨le_max_left ..,
    max_le (by rarith [rad_nonneg (sp p)]) (min_le_right ..)⟩) (norm_le_rad _)

lemma pull_limit_all [Request] [Design] [Scene] [BlendAPI] [EndAPI] {δ : ℝ}
    {a : Hy Arena} (h : Based δ a) {p : Hy (V 4)}
    (hr : Ev (12000 ≤ rad (sp p))) (hb : rad (sp p) ≲ 1) :
    ∃ M₀, Sliced M₀ ∧ Near (𝓝 M₀)
      (Coord.pullback (efBlend a.mass) (corePhysical a.cap) p) := by
  obtain ⟨C, hC⟩ := bound_one_iff.mp hb
  obtain ⟨z, hz⟩ := exists_near_of_norm_le (x := point p)
    (hC.mono fun hh => (point_bound _).trans (le_trans (le_abs_self _) hh))
  have hz' : 9000 < rad (sp z) := by
    apply lt_of_lt_of_le (by norm_num : (9000:ℝ) < 12000)
    exact ge_of_tendsto (radius_near hz).tendsto
      (hr.mono fun h => by rwa [point_sp])
  refine ⟨_, BlendAPI.sliced_seedStatic hz', ((pull_limit h hz' (delay p)).near hz).congr ?_⟩
  exact hr.mono fun hp => (pull_delay _ (by rarith [hp]) _).symm

/-! Physical solution at a core point. -/
section Core

variable [Request] [Design] [Moment]

structure Space (g : V 4 → Mat 4 4) (p : V 4) : Prop where
  cd : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ g q
  sliced : ∀ᶠ q in 𝓝 p, Sliced (g q)
  ricci : Coord.ricci g p = (-3 * m ^ 2) • g p

variable {p : V 4} {g : V 4 → Mat 4 4}

lemma Space.symm (h : Space g p) : (g p).IsSymm :=
  h.sliced.self_of_nhds.isSymm

lemma Space.pull [CurvatureAPI] {f : V 4 → V 4} (h : Space g (f p))
    (hf : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ f q) (hs : Sliced (Coord.pullback f g p)) :
    Space (Coord.pullback f g) p := by
  have hc := hf.self_of_nhds.continuousAt
  have hd : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ (Coord.pullback f g) q := by
    filter_upwards [hf, hc.eventually h.cd] with q hf hg
    exact (hg.comp q hf).pull (hf.jacmat (by decide))
  refine ⟨hd, hd.self_of_nhds.continuousAt.eventually_sliced hs ?_, ?_⟩
  · filter_upwards [hc.eventually h.sliced] with q hs using hs.isSymm.pull _
  · have hj : (jacmat f p).det ≠ 0 := by
      intro hz
      exact hs.det_ne (by rw [Coord.pullback, det_pull, hz]; simp)
    have hm : Coord.IsMetricAt 2 g (f p) :=
      ⟨h.cd.self_of_nhds.of_le (by decide),
        h.sliced.mono fun _ hs => hs.isSymm, h.sliced.self_of_nhds.det_ne⟩
    rw [hm.ricci_pullback (hf.self_of_nhds.of_le (by decide)) hj, Coord.pullback,
      Coord.pullback, h.ricci, smul_pull]

lemma space_cap [Canvas.API] {δ : ℝ} (hδ : 0 < δ)
    (hg : ∀ p ∈ outerTube δ, Solution 1 ∞ g p) (hp : 2 < rad (sp p))
    (hh : m * rad (sp p) < π / 2) : Space (corePhysical g) p := by
  have hr : ∀ᶠ q in 𝓝 p, m * rad (sp q) < π / 2 :=
    (continuous_const.mul (continuous_rad.comp continuous_sp)).continuousAt.eventually
      (gt_mem_nhds hh)
  have hc : ∀ᶠ q in 𝓝 p, Solution m ∞ (dilate m g) q := by
    filter_upwards [(continuous_rad.comp continuous_sp).continuousAt.eventually
      (lt_mem_nhds hp), hr] with q hp hh
    have hq : m • q ∈ outerTube δ := by
      change 2 < rad (sp q) at hp
      simp only [outerTube, Set.mem_ofPred_eq, sp_smul, rad_smul, abs_of_pos m_pos]
      exact ⟨mul_le_mul_of_nonneg_left (by rarith [hp, hδ]) m_pos.le, hh.le⟩
    simpa only [one_mul] using Canvas.API.solution_dilate m_pos (hg _ hq)
  have h := (hc.and hr).mono fun _ h => Canvas.API.phys_regular h.1.toBasic h.2
  exact ⟨(eventually_and.mp h).1, (eventually_and.mp h).2, hc.self_of_nhds.ricci hh⟩

lemma Space.valid [Canvas.API] {f : V 4 → Mat 4 4} (h : Space f p)
    (hp : m * rad (sp p) < π / 2)
    (he : corePhysical g =ᶠ[𝓝 p] f) :
    Valid 1 ∞ g (m • p) := by
  have hv := Canvas.API.valid_coat m_pos (by decide) le_rfl hp h.cd h.sliced h.ricci
  have hv' : Valid m ∞ (dilate m g) p := by
    refine Canvas.API.valid_congr hv ?_
    filter_upwards [he,
      (continuous_const.mul (continuous_rad.comp continuous_sp)).continuousAt.eventually
        (gt_mem_nhds hp)] with q he hp
    calc
      _ = coat m (corePhysical g) q := by rw [coat, coat, he]
      _ = _ := coat_phys m_pos hp
  have hx : Valid m ∞ (dilate m g) (m⁻¹ • (m • p)) := by
    rwa [inv_smul_smul₀ m_pos.ne']
  have hc := Canvas.API.valid_dilate (inv_pos.mpr m_pos) hx
  rw [dilate_dilate, mul_inv_cancel₀ m_pos.ne', dilate_one] at hc
  exact hc

end Core

variable [Request] [Design] [Scene] [BlendAPI] [EndAPI] [CurvatureAPI] [Canvas.API] [Sparse]

public lemma valid {δ : ℝ} {a : Hy Arena} (h : Based δ a) {p : Hy (V 4)}
    (hr : Ev (12000 ≤ rad (sp p))) (hb : rad (sp p) ≲ 1) :
    Ev (Valid 1 ∞ a.seed (m • p)) := by
  have hm : Ev (m * (rad (sp p) + 2) < π / 2) :=
    (show Ev (m * (rad (sp p) + 2) < 1) by price [hb]).mono fun h =>
      h.trans_le (by rarith [Real.two_le_pi])
  have hc : Ev (Space (corePhysical a.cap) (efBlend a.mass p)) := by
    filter_upwards [hr, hm, h.world.solution] with _ hr hm hg
    have hr' : 1 ≤ rad (sp p) := by rarith [hr]
    have he := BlendAPI.efBlend_radius a.mass hr'
    obtain ⟨hl, hu⟩ := BlendAPI.blendRadius_mem hr'
    refine space_cap h.δ_pos hg (by rw [he]; rarith [hr, hl]) ?_
    rw [he]
    exact (mul_le_mul_of_nonneg_left hu m_pos.le).trans_lt hm
  obtain ⟨_, hs, hn⟩ := pull_limit_all h hr hb
  have hs' : Ev (Sliced (Coord.pullback (efBlend a.mass) (corePhysical a.cap) p)) := by
    refine hn.tendsto.eventually_sliced hs ?_
    filter_upwards [hc] with _ hc using hc.symm.pull _
  have hμ : Ev (a.mass < 2) := (mass_near h).ev (gt_mem_nhds (by norm_num))
  have he := blend_eq h (hr.mono fun hr => by rarith [hr]) hb
  filter_upwards [hr, hc, hs', hμ, he, hm] with _ hr hc hs hμ he hm
  refine (hc.pull ?_ hs).valid ((mul_le_mul_of_nonneg_left (by rarith) m_pos.le).trans_lt hm) he
  filter_upwards [(continuous_rad.comp continuous_sp).continuousAt.eventually
    (lt_mem_nhds (show 9000 < rad (sp p) by rarith [hr]))] with q hq
  exact (BlendAPI.smooth_efBlend (w := (a.mass, q)) hμ.le hq).comp q
    (contDiffAt_const.prodMk contDiffAt_id)

end SeedLimit
end

/-! ## Chamber transfer -/

section
namespace Send

open Ultra Filter Canvas Launch
open scoped ContDiff Real Matrix Topology Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

lemma scri [EndAPI] {g i : V 4 → Mat 4 4} {z : V 4} (hz : 0 < v z)
    (he : g =ᶠ[𝓝 (ef z)] i) : scriPull g =ᶠ[𝓝 z] scriPull i := by
  filter_upwards [(EndAPI.smooth_ef hz).continuousAt.eventually he] with y hy
  rw [scriPull, scriPull, Coord.pullback, Coord.pullback, hy]

section Chamber
open Seed.Chamber

lemma belt {a : ℝ} {q : V 4} (hq : Belt a q) :
    rad (sp (Ax.polar q)) ≤ a + 3 := by
  rw [Ax.polar, sp_tx, rad_smul, Ax.rad_unit, mul_one]
  have h := hq.2
  rw [normalGap] at h
  exact abs_le.mpr (by
    obtain ⟨hl, hu⟩ := abs_le.mp (le_refl |q 2 - 3|)
    constructor <;> rarith [hl, hu, h, abs_nonneg (q 3)])

variable [Request] [Design] [Scene]

lemma poly_radius {p : Hy (V 4)} (hp : ‖p‖ ≲[Seed.poly] 1) :
    rad (sp p) ≲[bh] 1 := by
  have hr : ‖sp p‖ ≲[bh] 1 := .trans
    (.of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_sp_le p))) hp
  exact .trans (.of_le (.of_forall (rad_nonneg _)) (.of_forall (rad_le _))) (by price [hr])

lemma ready [EndAPI] {δ ρ : ℝ} {g i : Hy Field} (hg : Ready δ ρ g)
    (he : ∀ p : Hy (V 4), rad (sp p) ≲[bh] 1 → Ev (i =ᶠ[𝓝 p] g)) :
    Ready δ ρ i where
  delta := hg.delta
  extent := hg.extent
  exact_metric p hp hb := by
    filter_upwards [he p (poly_radius hb), hg.exact_metric p hp hb] with _ he hg
    refine ⟨hg.cd.congr_of_eventuallyEq he, ?_, ?_⟩
    · rw [he.eq_of_nhds]; exact hg.lorentz
    · rw [Coord.ricci_congr he, he.eq_of_nhds, hg.ricci]
  comparisons := by
    obtain ⟨k, j, W, hk, hs, hlim, hr, hl⟩ := hg.comparisons
    refine ⟨k, j, W, hk, hs, fun p hp hb hgap => (hlim p hp hb hgap).congr ?_, ?_, ?_⟩
    · filter_upwards [he p (poly_radius (bh.of_bound hb))] with _ he
      exact he.sub (.refl ..)
    · obtain ⟨s, hs, a, w, b, ha, ht, hamp, herr⟩ := hr
      refine ⟨s, hs, a, w, b, ha, ht, hamp, fun q hq n => (herr q hq n).congr ?_⟩
      have hb : rad (sp (Ax.polar q)) ≲[bh] 1 := .trans
        (.of_le (.of_forall (rad_nonneg _)) (hq.mono belt)) (by price [])
      filter_upwards [he _ hb] with _ he
      exact ((he.sub (.refl ..)).comp_tendsto
        (Ax.contDiff_polar (k := 1)).continuous.continuousAt).sub (.refl ..)
    · intro z hz hv n
      have hb : rad (sp (ef z)) ≲[bh] 1 := by
        have e : Ev (rad (sp (ef z)) = (v z)⁻¹) := hz.mono (fun h => ef_radius h.2)
        price [e, hv]
      refine (hl z hz hv n).congr ?_
      filter_upwards [he _ hb, hz] with _ he hz
      exact (scri hz.2 he).sub (.refl ..)

public lemma chamberAPI [EndAPI] [Portraits] [PortraitChamberAPI]
    [Arenas] [ArenaPortraitAPI] : ArenaChamberAPI where
  ready := by
    rw [ArenaPortraitAPI.delta, ArenaPortraitAPI.rho]
    exact ready PortraitChamberAPI.ready (fun _ => ArenaPortraitAPI.core)

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Align.Send.chamberAPI

end Chamber

/-! ## Station transfer -/

@[expose] public def dispatch (μ : ℝ) (g : V 4 → Mat 4 4) : Use → V 4 → Mat 4 4
  | .seed .future => Coord.pullback (flipEF μ) g
  | _ => g

lemma congr_pullback {f i : V 4 → V 4} {g h : V 4 → Mat 4 4} {p : V 4}
    (hc : ContinuousAt f p) (hf : f =ᶠ[𝓝 p] i)
    (hg : g =ᶠ[𝓝 (i p)] h) :
    Coord.pullback f g =ᶠ[𝓝 p] Coord.pullback i h := by
  rw [← hf.eq_of_nhds] at hg
  filter_upwards [hc.eventually hg, hf.eventuallyEq_nhds] with q hg hf
  rw [Coord.pullback, Coord.pullback, hg, hf.eq_of_nhds,
    jacmat_eq_jac, jacmat_eq_jac, jac_congr hf]

def sector (p : V 4) : Prop :=
  11000 < rad (sp p) ∧ rad (sp p) * (4/10) < p 0

lemma sector_near {p : V 4} (hp : sector p) : ∀ᶠ q in 𝓝 p, sector q :=
  let hc := (continuous_rad.comp continuous_sp).continuousAt (x := p)
  (hc.eventually (lt_mem_nhds hp.1)).and
    ((hc.mul continuousAt_const).eventually_lt (continuous_apply 0).continuousAt hp.2)

lemma ef_sector {z : V 4} (hz : 0 < v z) (hl : v z < 1/100000)
    (ht : |z 0| * v z ≤ 1/10) : sector (ef z) := by
  rw [sector, ef_radius hz, ef_time]
  have hb := (le_div_iff₀ hz).mpr ht
  rw [div_eq_mul_inv (1 / 10)] at hb
  have hc : (11000:ℝ) < (v z)⁻¹ := by rw [← one_div, lt_div_iff₀ hz]; rarith [hl]
  exact ⟨hc, by rarith [hc, (abs_le.mp hb).1]⟩

section

variable [Request] [Design] [Moment] [Canvas.API] [BlendAPI]

lemma charts {p : V 4} {a : Arena} {g : V 4 → Mat 4 4}
    (hp : sector p) (hμ : a.mass ≤ 2)
    (hc : corePhysical a.cap =ᶠ[𝓝 p] g)
    (hc' : corePhysical a.cap =ᶠ[𝓝 (flipEF a.mass p)] g)
    (hs : corePhysical a.seed =ᶠ[𝓝 p]
      Coord.pullback (efBlend a.mass) (corePhysical a.cap))
    (hs' : corePhysical a.seed =ᶠ[𝓝 (timeFlip p)]
      Coord.pullback (efBlend a.mass) (corePhysical a.cap))
    (u : Use) :
    a.corePhy u =ᶠ[𝓝 p] dispatch a.mass g u := by
  have hb {q : V 4} (hq : 11000 < rad (sp q)) :
      DifferentiableAt ℝ (efBlend a.mass) q :=
    ((BlendAPI.smooth_efBlend (w := (a.mass, q)) hμ
      ((by norm_num : (9000:ℝ) ≤ 11000).trans_lt hq)).comp q
      (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by decide)
  match u with
  | .cap => exact hc
  | .seed .past =>
    have hf : efBlend a.mass =ᶠ[𝓝 p] id :=
      (sector_near hp).mono fun _ h => BlendAPI.efBlend_past _ (by rarith [h.1]) h.2.le
    refine (hs.trans (congr_pullback (hb hp.1).continuousAt hf hc)).trans ?_
    exact .of_forall (fun q => by rw [Coord.pullback, jacmat_id, pull_one]; rfl)
  | .seed .future =>
    change corePhysical (rev _) =ᶠ[_] _
    rw [SeedLimit.core_rev]
    have ht := Canvas.API.smooth_timeFlip
    have hf : efBlend a.mass ∘ timeFlip =ᶠ[𝓝 p] flipEF a.mass := by
      filter_upwards [sector_near hp] with q hq
      rw [Function.comp_apply, BlendAPI.efBlend_future, sp_timeFlip, timeFlip_coord, flipEF]
      · rw [sp_timeFlip]; rarith [hq.1]
      · rw [sp_timeFlip, timeFlip_coord]; exact neg_le_neg hq.2.le
    have hct {q : V 4} (hq : sector q) := hb (q := timeFlip q) (by rw [sp_timeFlip]; exact hq.1)
    refine EventuallyEq.trans ?_ (congr_pullback
      ((hct hp).continuousAt.comp ht.continuous.continuousAt) hf hc')
    filter_upwards [ht.continuous.continuousAt.eventually hs', sector_near hp] with q hs hq
    rw [Coord.pullback, hs, Coord.pullback, Coord.pullback,
      jacmat_comp (hct hq) (ht.differentiable (by decide) q), pull_mul]
    rfl

end

variable [Request] [Design] [Scene] [Canvas.API] [BlendAPI] [EndAPI] [Sparse]

open scoped Launch.Price in
public lemma send {δ ρ : ℝ} {a : Hy Arena} (h : SeedLimit.Based δ a)
    (hρ : ρ < 0.00001)
    {g : Hy (V 4 → Mat 4 4)}
    (he : ∀ p : Hy (V 4), rad (sp p) ≲[bh] 1 → Ev (corePhysical a.cap =ᶠ[𝓝 p] g))
    (u : Use) {s : Hy Station} (hs : Station.Matches ρ s (dispatch a.mass g u)) :
    Station.Matches ρ s (a.corePhy u) := by
  intro z ht hz hv k
  have hb : rad (sp (ef z)) ≲[bh] 1 := by
    have e : Ev (rad (sp (ef z)) = (v z)⁻¹) := hz.mono fun h => ef_radius h.1
    price [e, hv]
  have hb' : rad (sp (flipEF a.mass (ef z))) ≲[bh] 1 := by
    simpa only [flipEF, sp_tx]
  have hm : Ev (m * rad (sp (ef z)) ≤ 0.03) := by price [hb]
  refine (hs ht hz hv k).congr ?_
  filter_upwards [hz, he _ hb, he _ hb', h.blend, hm,
    (SeedLimit.mass_near h).ev (gt_mem_nhds (by norm_num : (1:ℝ) < 2))]
    with _ hz hc hc' hs hm hμ
  have hp := ef_sector hz.1 (hz.2.1.trans (hρ.trans_le (by norm_num))) hz.2.2
  exact (scri hz.1 (charts hp hμ.le hc hc' (hs _ hp.1.le hm)
    (hs _ (by rw [sp_timeFlip]; exact hp.1.le) (by rwa [sp_timeFlip])) u)).sub (.refl ..)

end Send
end

/-! ## Arena assembly -/

section
namespace Setting

open Ultra Filter Canvas Launch
open scoped ContDiff Real Matrix Topology Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

variable [Request] [Design] [Scene] [Portraits] [PortraitAPI]

def stations [UIdx] : Use → Station
  | .seed .future => PortraitAPI.future.choose
  | _ => PortraitAPI.past.choose

@[instance_reducible] public def make : Arenas where
  δ := Portraits.δ
  ρ := Portraits.ρ
  arena := Map.stage Native.model stations

attribute [local instance] make

public theorem arena_fill [UIdx] :
    arena.fill = (Map.N Native.model).act Native.model.fill := by rfl

public theorem gauss_inv [UIdx] (p : V 4) : |(arena.gauss p)⁻¹| ≤ 1 := by
  change |((factor 1 ((Map.N Native.model).map p) ^ 2)⁻¹)⁻¹| ≤ 1
  rw [inv_inv, abs_pow]
  exact pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one _)

variable [Map.TransformAPI] [Native.API]

public theorem result : Map.Result Portraits.δ Native.model arena :=
  Map.TransformAPI.result Native.API.ok stations

lemma based : SeedLimit.Based Arenas.δ arena where
  δ_pos := PortraitAPI.model.δ_pos
  world := result.world
  mass := PortraitAPI.model.mass
  blend := result.seed_blend

public lemma seed [Sparse] [BlendAPI] [EndAPI] [Canvas.API] [WarpAPI] :
    ArenaSeedAPI := SeedLimit.seedAPI based

variable [Sparse]
open scoped Launch.Price

lemma core [Gauge.API] {p : Hy (V 4)} (hp : rad (sp p) ≲[bh] 1) :
    Ev (arena.corePhy .cap =ᶠ[𝓝 p] corePhysical portrait.g) := by
  have hb : Ev (m * rad (sp p) ≤ Map.buffer) := by unfold Map.buffer; price [hp]
  have hc : Ev (m * rad (sp p) ≤ 1) := by price [hp]
  filter_upwards [hb, hc, result.cap_near, Native.API.core] with _ hb hc h1 h2
  have hr : rad (sp (m • p)) = m * rad (sp p) := by rw [sp_smul, rad_smul, abs_of_pos m_pos]
  have he := Gauge.API.agree_act (h2 _ (hr.trans_le hc)) portrait.g
  rw [Gauge.API.ident_act] at he
  have he' : arena.cap =ᶠ[𝓝 (m • p)] portrait.g :=
    (h1 _ (hr.trans_le hb)).trans he
  have hi : ContinuousAt (fun q => m • q) p := continuousAt_id.const_smul m
  filter_upwards [hi.eventually he'] with q h
  simp only [Arena.corePhy, Arena.ext, corePhysical, phys, dilate, h]

public lemma chamber [Gauge.API] : ArenaPortraitAPI where
  delta := by rfl
  rho := by rfl
  core := core
  near := by
    refine ev_forall.mpr fun p => ev_imp.mpr fun h => core (.trans ?_ (by price [] : 10 ≲[bh] 1))
    exact .of_le (.of_forall (rad_nonneg _)) h

omit [Portraits] [PortraitAPI] [Map.TransformAPI] [Native.API] in
lemma early : Ev (∀ p ∈ short, |p 0| < 1 / 10) :=
  (show Ev (10^6 * r0 < 1/10) by price []).mono fun h _ hp => hp.1.trans_lt h

omit [Sparse] in
lemma aligned : Ev (Native.twist.Aligned arena.cap) := by
  filter_upwards [Native.API.aligned, result.cap_far] with _ ha he
  refine ⟨ha.toGood, fun p hp => ?_⟩
  have hg := he p (by rarith [hp, Real.two_le_pi])
  exact (jnorm_congr (hg.sub (.refl ..))).trans (ha.match_jet p hp)

public theorem world : WorldAPI where
  cap := result.world
  mark := by
    filter_upwards [aligned, early, Native.API.restored] with _ ha he hr
    exact ⟨_, ha, fun p hp => hr p (he p hp).le⟩

section

variable [Canvas.API] [CurvatureAPI] [EndAPI] [BlendAPI]

lemma seed_solution :
    Ev (∀ p : V 4, m * 12000 ≤ rad (sp p) → rad (sp p) ≤ π / 2 →
      Solution 1 ∞ arena.seed p) := by
  refine ev_forall.mpr fun p => ev_imp.mpr fun hp => ev_imp.mpr fun hw => ?_
  by_cases hr : rad (sp p) ≲ m
  · have h : rad (sp (m⁻¹ • p)) ≲ 1 := by
      simp only [sp_smul, rad_smul]
      price [hr]
    have h' : Ev (12000 ≤ rad (sp (m⁻¹ • p))) := hp.mono fun h => by
      rw [sp_smul, rad_smul, abs_of_pos (inv_pos.mpr m_pos), le_inv_mul_iff₀ m_pos]
      exact h
    filter_upwards [SeedLimit.valid based h' h] with _ h
    rw [smul_inv_smul₀ m_pos.ne'] at h
    exact h.toSolution
  · exact result.seed_solution hr hw

lemma solution (u : Use) :
    Ev (∀ p ∈ short, m * u.bottomRadius Arenas.δ ≤ rad (sp p) →
      Solution 1 ∞ (arena.ext u) p) := by
  match u with
  | .cap => exact result.world.solution.mono fun h p hp hr => h p ⟨hr,hp.2⟩
  | .seed .past => exact seed_solution.mono fun h p hp hr => h p hr hp.2
  | .seed .future =>
    filter_upwards [seed_solution] with _ h
    intro p hp hr
    exact Canvas.API.solution_rev (h _ (by rw [sp_timeFlip]; exact hr)
      (by rw [sp_timeFlip]; exact hp.2))

end

lemma cap_edge :
    Ev (∀ p ∈ short, rad (sp p) = π / 2 →
      jnorm 2 (arena.cap - emptyMetric) p = 0) := by
  filter_upwards [aligned, Native.API.restored, early] with _ ha hr he
  intro p hp hw
  have h : Native.twist.map =ᶠ[𝓝 p] id := by
    filter_upwards [(continuous_apply 0).abs.continuousAt.eventually (gt_mem_nhds (he p hp))]
      with q h using hr q h.le
  have h' : Coord.pullback Native.twist.map emptyMetric =ᶠ[𝓝 p] emptyMetric := by
    filter_upwards [h.eventuallyEq_nhds] with q h
    have hj : jacmat Native.twist.map q = jacmat id q := by
      rw [jacmat_eq_jac, jacmat_eq_jac, jac_congr h]
    rw [Coord.pullback, h.eq_of_nhds, hj, jacmat_id, pull_one]
    rfl
  exact (jnorm_congr ((EventuallyEq.refl _ _).sub h'.symm)).trans (ha.match_jet p hw)

lemma seed_edge :
    Ev (∀ p ∈ short, rad (sp p) = π / 2 →
      jnorm 2 (arena.seed - emptyMetric) p = 0) := by
  filter_upwards [result.same_far, cap_edge] with _ he hc
  intro p hp hw
  have h := he p (by rarith [hw, Real.two_le_pi])
  exact (jnorm_congr (h.symm.sub (.refl ..))).trans (hc p hp hw)

variable [Canvas.API] [CurvatureAPI] [EndAPI] [BlendAPI] [EmptyAPI]

lemma edge (u : Use) :
    Ev (∀ p ∈ short, rad (sp p) = π / 2 → jnorm 2 (arena.ext u - emptyMetric) p = 0) := by
  match u with
  | .cap => exact cap_edge
  | .seed .past => exact seed_edge
  | .seed .future =>
    have hm : Ev (m * 12000 ≤ 1) := by price []
    filter_upwards [seed_edge, seed_solution, hm] with _ hj hs hm
    intro p hp hw
    have he : arena.ext (.seed .future) - emptyMetric =
        Coord.pullback timeFlip (arena.seed - emptyMetric) := by
      conv_lhs => rw [← EmptyAPI.rev_emptyMetric]
      funext q
      simp only [Arena.ext, Pi.sub_apply, Coord.pullback, Canvas.API.jacmat_timeFlip,
        rev, pull, sub_mul, mul_sub]
    have hw' : rad (sp (timeFlip p)) = π / 2 := by rwa [sp_timeFlip]
    have hp' : timeFlip p ∈ short := ⟨by simpa only [timeFlip_coord, abs_neg] using hp.1, hw'.le⟩
    have hc := (hs _ (by rarith [hw', hm, Real.two_le_pi]) hw'.le).cd
    rw [he]
    exact Native.pull_zero_two Canvas.API.smooth_timeFlip
      ((hc.sub EmptyAPI.smooth.contDiffAt).of_le (by decide)) (hj _ hp' hw')

lemma normalized (u : Use) : Ev (∀ p ∈ short, Normalized (arena.ext u) p) := by
  filter_upwards [edge u] with _ h
  intro p hp hw
  have he : arena.ext u p = emptyMetric p := sub_eq_zero.mp
    (norm_le_zero_iff.mp ((norm_le_jnorm 2 (arena.ext u - emptyMetric) p).trans_eq (h p hp hw)))
  rw [he]
  exact (EmptyAPI.fg p).normalized (by rwa [one_mul])

public theorem arena_api [Gauge.API] : ArenaAPI where
  δ_pos := PortraitAPI.model.δ_pos
  δ_le := PortraitAPI.model.δ_le
  ρ_pos := PortraitAPI.ρ_pos
  ρ_lt := PortraitAPI.ρ_lt
  mass := based.mass
  valid u := by
    filter_upwards [solution u, normalized u] with _ h hn
    intro p hp hr
    exact ⟨h p hp hr, fun hw => ⟨1, one_pos, hn p hp (by rwa [one_mul] at hw)⟩⟩
  same_far := result.same_far.mono fun h p _ => h p
  edge_jet := edge
  normalized := normalized
  station u := by
    match u with
    | .seed .future => exact PortraitAPI.future.choose_spec.1
    | .cap | .seed .past => exact PortraitAPI.past.choose_spec.1
  matches_station u := by
    refine Send.send based PortraitAPI.ρ_lt (fun _ => core) u ?_
    match u with
    | .seed .future => exact @PortraitAPI.future.choose_spec.2
    | .cap | .seed .past => exact @PortraitAPI.past.choose_spec.2
  alignment := result.alignment

end Setting
end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Align.Setting.make
  SmoothBranching.ADS.Align.Setting.chamber SmoothBranching.ADS.Align.Setting.world
  SmoothBranching.ADS.Align.Setting.seed SmoothBranching.ADS.Align.Setting.arena_api

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Align
