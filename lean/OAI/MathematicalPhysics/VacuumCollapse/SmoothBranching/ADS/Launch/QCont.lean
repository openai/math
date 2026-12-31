module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Launch.Deck
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WallBoundaryChargeAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectWallBoundaryFGTends

/-!
# Continuity of launch charges

Along launch families as in `Deck`. For adjusting charges while tuning
reversal. `QCont` packages this consequence for use there.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Launch

set_option autoImplicit false

open SmoothBranching.Extensions

open Ultra _root_.Filter _root_.Set Years Canvas
open scoped _root_.ContDiff Real Topology Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

public class QCont [Request] [Design] [Scene] [Dial] [Fleet] [Decks] : Prop where
  cont [Voyage] :
    Ev (ContinuousOn (fun q => charges ((wall 1 (launch q)).stressIn (edge 1)) r0) controlSet)

/-! ## Cut continuity

For tensors converging along a fixed cut of the cylinder,
also have uniform convergence in the point-based matrices.
Use finiteness of the atlas and compact subcharts.
-/

section
variable {ι : Type*} {l : Filter ι} {F : ι → cyl → Mat 3 3} {F₀ : cyl → Mat 3 3}
  {t ε : ℝ}

private theorem close_chart {q : cyl} {K : Set cyl} (hK : IsCompact K)
    (hs : K ⊆ (cyl.chart q).source) (h : ∀ x ∈ K, cyl.TendsTensorAt 0 l F F₀ x) (he : 0 < ε) :
    ∀ᶠ i in l, ∀ x ∈ K,
      ‖cyl.inChart (F i) (cyl.chart q) (cyl.chart q x)
        - cyl.inChart F₀ (cyl.chart q) (cyl.chart q x)‖ ≤ ε := by
  let S := cyl.chart q '' K
  have hc : IsCompact S := hK.image_of_continuousOn ((cyl.chart q).continuousOn.mono hs)
  have h₂ : ∀ᶠ z in l ×ˢ 𝓝ˢ S,
      ‖cyl.inChart (F z.1) (cyl.chart q) z.2 - cyl.inChart F₀ (cyl.chart q) z.2‖ ≤ ε := by
    apply hc.mem_prod_nhdsSet_of_forall
    rintro _ ⟨x, hx, rfl⟩
    have hx' := h x hx q (hs hx)
    have ht := (hx'.tendsto.sub
      (hx'.contDiffAt.continuousAt.tendsto.comp tendsto_snd)).norm
    rw [sub_self, norm_zero] at ht
    exact ht.eventually (ge_mem_nhds he)
  exact h₂.curry.mono fun _ hi x hx =>
    subset_of_mem_nhdsSet hi (mem_image_of_mem _ hx)

private theorem close_cut (h : ∀ n, cyl.TendsTensorAt 0 l F F₀ (t, n)) (he : 0 < ε) :
    ∀ᶠ i in l, ∀ n, ‖F i (t, n) - F₀ (t, n)‖ ≤ ε := by
  have hs (b : Bool) : ∀ᶠ i in l, ∀ n : sph 2, sph.side n = b →
      ‖F i (t, n) - F₀ (t, n)‖ ≤ ε := by
    let K := {n : sph 2 | 1 ≤ sph.denom b n.1}
    have hc : IsCompact K := (isClosed_le continuous_const
      ((sph.contDiff_denom b 1).continuous.comp continuous_subtype_val)).isCompact
    let q : cyl := (t, sph.pole b)
    have hk : ({t} ×ˢ K) ⊆ (cyl.chart q).source := by
      intro x hx
      refine ⟨⟨trivial, ?_⟩, trivial⟩
      change _ ∈ (sph.stereo (sph.side (sph.pole b))).source
      rw [sph.side_pole]
      exact (zero_lt_one.trans_le hx.2).ne'
    have h₁ : ∀ x ∈ {t} ×ˢ K, cyl.TendsTensorAt 0 l F F₀ x := by
      intro x hx
      rw [← Prod.eta x, show x.1 = t from hx.1]
      exact h _
    filter_upwards [close_chart (isCompact_singleton.prod hc) hk h₁ he] with i hi n hn
    have hen : cyl.chart q = cyl.chart (t, n) :=
      congrArg (fun c => prodChart line (sph 2) (line.chart t) (sph.stereo c))
        ((sph.side_pole b).trans hn.symm)
    rw [← cyl.inChart_center (F i), ← cyl.inChart_center F₀, ← hen]
    exact hi _ ⟨rfl, show 1 ≤ sph.denom b n.1 from hn ▸ sph.denom_side n⟩
  exact (eventually_all.mpr hs).mono fun i hi n => hi _ n rfl

private theorem charge_cont [Charge.API] [TopologicalSpace ι] {s : Set ι}
    (h : ∀ x ∈ s, ∀ n, cyl.TendsTensorAt 0 (𝓝[s] x) F (F x) (t, n)) :
    ContinuousOn (fun x => charges (F x) t) s := by
  obtain ⟨C, hc, hl⟩ := Charge.API.lip
  have hs (x) (hx : x ∈ s) : Charge.OnCut (F x) t :=
    fun n => (h x hx n).tensorAt
  intro x hx
  rw [ContinuousWithinAt, Metric.tendsto_nhds]
  intro ε he
  filter_upwards [close_cut (h x hx) (div_pos (half_pos he) hc), self_mem_nhdsWithin]
    with y hy hy'
  rw [dist_eq_norm]
  apply (hl (hs y hy') (hs x hx) _ hy).trans_lt
  rw [mul_div_cancel₀ _ hc.ne']
  exact half_lt_self he

end

private theorem cd_edge (k : ℕ∞ω) : Cd cyl (flat 4) k (edge 1) := by
  let B (x : V 4) := tx (x 0 / 1) ((π / 2 / 1) • sp x)
  have e : edge 1 = B ∘ cylMap := by
    funext x
    simp only [Function.comp_apply, B, cylMap, tx_zero, sp_tx, edge]
  have hb : ContDiff ℝ k B :=
    ((contDiff_apply ℝ ℝ 0).div_const _).tx (contDiff_const.fun_smul contDiff_sp)
  rw [e]
  exact ((cd_iff_contDiff (flat 4) (flat 4)).mpr hb).comp cd_cylMap

/-! ## Stress readout along a family -/

variable [Canvas.API]

private theorem tends_stressIn {ι : Type*} {l : Filter ι} {G : ι → V 4 → Mat 4 4}
    {G₀ : V 4 → Mat 4 4} {q : cyl} (hv : Valid 1 ∞ G₀ (edge 1 q))
    (hg : TendsCAt ∞ l G G₀ (edge 1 q)) :
    cyl.TendsTensorAt 0 l (fun i => (wall 1 (G i)).stressIn (edge 1))
      ((wall 1 G₀).stressIn (edge 1)) q := by
  obtain ⟨c, hc, he⟩ := hv.boundary (API.edge_radius one_pos q)
  have ht : (wall 1 G₀).h.first cyl (edge 1) q 0 0 < 0 := by
    change cyl.pullback (flat 4) _ G₀ q 0 0 < 0
    rw [(API.edge_metric one_pos _ _ _).mp he, one_pow, div_one, Matrix.smul_apply,
      cylMetric_zero_zero, smul_eq_mul, mul_neg_one]
    exact neg_neg_of_pos hc
  have hz (g) (y) : (wall 1 g).Ω (edge 1 y) = 0 := by
    change factor 1 _ / 1 = 0
    rw [factor, API.edge_radius one_pos, Real.cos_pi_div_two, div_one]
  have hf : ContDiff ℝ ∞ (fun p => factor 1 p / 1) :=
    (API.smooth_factor.comp (contDiff_const.prodMk contDiff_id)).div_const _
  exact Wall.tends_stressIn (W := fun i => wall 1 (G i)) (hg.of_le (by decide))
    hv.sliced.det_ne (hf.contDiffAt.tendsCAt.of_le (by simp))
    (cd_edge _).cdAt.tendsMCAt ht (.of_forall (hz G₀)) (.of_forall fun z => hz _ _)

variable [Request] [Design]

private theorem mem_deck [Moment] (n : sph 2) : edge 1 (r0, n) ∈ deck := by
  refine ⟨?_, ?_⟩
  · simp only [edge, tx_zero, div_one, sub_self, abs_zero]
    exact mul_nonneg (by norm_num) r2_pos.le
  · rw [← one_mul (rad _), API.edge_radius one_pos]

public theorem makeQCont [Scene] [Dial] [Fleet] [Decks] [DeckBase] [Charge.API] : QCont where
  cont := (DeckBase.valid.and DeckBase.tends).mono fun ⟨hv, ht⟩ =>
    charge_cont fun q hq n =>
      tends_stressIn (hv q hq _ (mem_deck n)) (ht q hq _ (mem_deck n))

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Launch.makeQCont

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Launch
