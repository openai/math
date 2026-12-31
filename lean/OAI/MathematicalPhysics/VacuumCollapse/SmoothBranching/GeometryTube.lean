module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.WorldFlashAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World.Signal
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManLinear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDEPrincipalCalc
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorSpaceChart
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.Limit.LorGlobalLimit
import Mathlib.Tactic.ScopedNS

/-!
# Tubes: causal stability and signal persistence

On a compact sliced set we have causal closure, including for varying
metrics; we use the compact limit theorem in `Lor.Global.Limit`.

For timelike persistence we need chords. On an open set, C⁰ convergence
suffices. On a tube we use the inflow condition to keep chords inside.
Here we also have causally convex neighborhoods by the radial face
orientations. These features let us work locally in windows up to edges
(e.g., at seams or stops in the chamber arguments).

Then we prove persistence for both Flash and Release by compactness
on windows. Their localization uses splicing and push-up in tubes.

Proves `Geometry.TubeAPI` and `World.Signal.FlashAPI`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false
public section

section
namespace Geometry
open SmoothBranching.Extensions

open _root_.Set _root_.Filter Bichar World.Signal
open Lor (ofSlice PathTheory)
open scoped Matrix.Norms.Elementwise _root_.Matrix Topology

variable {g : Met} {a b r : ℝ} {S : Set (V 4)} {p q v : V 4} {I J : Set ℝ}
variable {ι : Type} {l : Filter ι} {G : ι → Met} {x y : ι → V 4}

/-! ## From sliced regularity to Lorentz hypotheses -/

lemma regular_cont (hg : ∀ p ∈ S, Regular g p) : ContinuousOn g S :=
  fun p hp => (hg p hp).cd.continuousAt.continuousWithinAt

lemma regular_good (hg : ∀ p ∈ S, Regular g p) : (ofSlice g).GoodOn S :=
  Lor.goodOn_ofSlice (fun p hp => (hg p hp).sliced) (regular_cont hg)

lemma regular_lor (hg : ∀ p ∈ S, Regular g p) (hs : IsOpen S) :
    (ofSlice g).Regular 1 S :=
  Lor.regular_ofSlice (fun p hp => (hg p hp).sliced) hs fun p hp =>
    ((hg p hp).cd.of_le (by decide)).contDiffWithinAt

lemma regular_temporal (hg : ∀ p ∈ S, Regular g p) :
    (ofSlice g).TemporalOn (fun p => p 0) S :=
  Lor.temporalOn_ofSlice (fun p hp => (hg p hp).sliced)

lemma Tube.good (t : Tube g a b I) : (ofSlice g).GoodOn (tube a b I) :=
  regular_good t.reg

lemma Tube.temporal (t : Tube g a b I) :
    (ofSlice g).TemporalOn (fun p => p 0) (tube a b I) :=
  regular_temporal t.reg

private lemma rad_cont : Continuous (fun p : V 4 => rad (sp p)) :=
  continuous_rad.comp continuous_sp

lemma radial_grad_dot (hp : 0 < rad (sp p)) (v : V 4) :
    grad (fun y => rad (sp y)) p ⬝ᵥ v = dir (sp p) ⬝ᵥ sp v := by
  have hn := rad_eq_zero.not.mp hp.ne'
  rw [grad_dot]
  change fderiv ℝ (rad ∘ (spCLM 3)) p v = _
  change spCLM 3 p ≠ 0 at hn
  rw [fderiv_comp p (differentiableAt_rad hn) (spCLM 3).differentiableAt,
    (spCLM 3).fderiv]
  exact fderiv_rad hn (sp v)

lemma radial_temporal_iff (hp : 0 < rad (sp p)) :
    (ofSlice g).TemporalAt (fun y => rad (sp y)) p ↔ RadialAt g p := by
  have he (v : V 4) :
      (jac (flat 4) line (fun y => rad (sp y)) p *ᵥ v) 0 =
        grad (fun y => rad (sp y)) p ⬝ᵥ v := by
    rw [grad_dot, jac_mulVec]
    rfl
  have h := (cdAt_iff_contDiffAt (flat 4) line).mpr
    ((contDiffAt_rad (k := 1) (rad_eq_zero.not.mp hp.ne')).comp p contDiff_sp.contDiffAt)
  exact ⟨fun ht v hv hn => he v ▸ ht.pos v hv hn,
    fun hr => ⟨h, fun v hv hn => (he v).symm ▸ hr v hv hn⟩⟩

lemma radialAt_iff (hp : 0 < rad (sp p)) :
    RadialAt g p ↔
      ∀ v, (ofSlice g).causal p v → v ≠ 0 → 0 < sp p ⬝ᵥ sp v := by
  simp only [RadialAt, Cone.temporal, radial_grad_dot hp, dir, smul_dotProduct,
    smul_eq_mul, mul_pos_iff_of_pos_left (inv_pos.mpr hp)]
  rfl

lemma RadialAt.dot_pos (h : RadialAt g p) (hp : 0 < rad (sp p)) (hg : Regular g p)
    (hv : (ofSlice g).time p v) : 0 < sp p ⬝ᵥ sp v :=
  (radialAt_iff hp).mp h v (hg.sliced.good.causal_of_time hv) (by
    rintro rfl
    exact lt_irrefl (0 : ℝ) hv.2)

/-! ## Causal convexity and push-up -/

section
variable [PathTheory]

lemma RadialAt.eventually (h : RadialAt g p) (hp : 0 < rad (sp p)) (hg : Regular g p) :
    ∀ᶠ q in 𝓝 p, RadialAt g q := by
  have good := regular_good (g := g) (S := {q | Regular g q}) (fun _ => id)
  have t := ((radial_temporal_iff hp).mpr h).eventually good hg
  filter_upwards [eventually_nhdsWithin_iff.mp t, hg.eventually,
    rad_cont.continuousAt.eventually (lt_mem_nhds hp)] with q hq hq' hq''
  exact (radial_temporal_iff hq'').mp (hq hq')

lemma crossing (hr : 0 < r) (hg : ∀ p ∈ S, Regular g p)
    (radial : ∀ p ∈ S, rad (sp p) = r → RadialAt g p) :
    (ofSlice g).Crossing S (fun p => rad (sp p) - r) := by
  have c := (rad_cont.sub (continuous_const (y := r)))
  refine Lor.Crossing.of_local c.continuousOn ?_
  intro p hp he
  have he' := sub_eq_zero.mp he
  have ht := (radial_temporal_iff (he'.symm ▸ hr)).mpr (radial p hp he')
  have good := regular_good hg
  have ev := eventually_nhdsWithin_iff.mp (ht.eventually good hp)
  refine ⟨_, ev, c.continuousOn, fun x y h h₁ h₂ => ?_⟩
  by_contra hn
  exact (h.temporal_lt (τ := fun p => rad (sp p)) (good.mono inter_subset_left)
    (fun _ hq => hq.2 hq.1) hn).not_ge ((sub_nonpos.mp h₂).trans (sub_nonneg.mp h₁))

private lemma open_face (hg : Regular g p)
    (hr : 0 < r) (h : rad (sp p) = r → RadialAt g p) :
    ∀ᶠ q in 𝓝 p, rad (sp q) = r → RadialAt g q := by
  by_cases he : rad (sp p) = r
  · exact ((h he).eventually (he.symm ▸ hr) hg).mono fun _ ha _ => ha
  · exact (rad_cont.continuousAt.eventually (eventually_ne_nhds he)).mono
      fun _ hn he => (hn he).elim

private lemma nhds_tube (t : Tube g a b I) (hI : I.OrdConnected) :
    ∃ U, IsOpen U ∧ tube a b I ⊆ U ∧ (∀ p ∈ U, Regular g p) ∧
      (ofSlice g).CausallyConvex U (tube a b I) := by
  let U := {p | Regular g p ∧
    (0 < a → rad (sp p) = a → RadialAt g p) ∧
    (rad (sp p) = b → RadialAt g p)}
  have hb := t.inner_nonneg.trans_lt t.lt
  have hg : ∀ p ∈ U, Regular g p := fun _ hp => hp.1
  refine ⟨U, ?_, ?_, hg, ?_⟩
  · rw [isOpen_iff_mem_nhds]
    rintro p ⟨hr, h₁, h₂⟩
    exact hr.eventually.and ((eventually_all.mpr fun ha => open_face hr ha (h₁ ha)).and
      (open_face hr hb h₂))
  · exact fun _ hp => ⟨t.reg _ hp, fun ha => t.inflow ha.ne' _ hp, t.outflow _ hp⟩
  · intro _ _ _ h₁ h₂ hp hq
    refine ⟨hI.out hp.1 hq.1
      ⟨h₁.temporal_le (regular_temporal hg), h₂.temporal_le (regular_temporal hg)⟩, ?_, ?_⟩
    · rcases le_or_gt a 0 with ha | ha
      · exact ha.trans (rad_nonneg _)
      · exact sub_nonneg.mp ((crossing ha hg fun _ hu => hu.2.1 ha).future_nonneg h₁
          (sub_nonneg.mpr hp.2.1))
    · exact sub_nonpos.mp ((crossing hb hg fun _ hu => hu.2.2).past_nonpos h₂
        (sub_nonpos.mpr hq.2.2))

private lemma push_tube [Lor.PushAPI] (t : Tube g a b I) (hI : I.OrdConnected) :
    (ofSlice g).PushUp (tube a b I) := by
  obtain ⟨U, ho, sub, hg, hc⟩ := nhds_tube t hI
  have good := regular_good hg
  have push := (regular_lor hg ho).pushUp
  exact ⟨fun h k => hc.chron good (push.left (h.mono sub) (k.mono sub)) h.left_mem k.right_mem,
    fun h k => hc.chron good (push.right (h.mono sub) (k.mono sub)) h.left_mem k.right_mem⟩

end

/-! ## Time windows -/

lemma Tube.convex_time (t : Tube g a b I) (hJ : J.OrdConnected) :
    (ofSlice g).CausallyConvex (tube a b I) (tube a b J) :=
  fun _ _ _ h₁ h₂ hp hq =>
    ⟨hJ.out hp.1 hq.1 ⟨h₁.temporal_le t.temporal, h₂.temporal_le t.temporal⟩, h₁.right_mem.2⟩

lemma isCompact_tube (hI : IsCompact I) : IsCompact (tube a b I) := by
  have k : IsCompact {x : V 3 | rad x ∈ Icc a b} :=
    (isCompact_rad_le b).of_isClosed_subset (isClosed_Icc.preimage continuous_rad)
      (fun _ hx => hx.2)
  exact (txCLE 3).symm.toHomeomorph.isCompact_preimage.mpr (hI.prod k)

private lemma shift_regular {s : ℝ} (hg : Regular g (p + tx s 0)) :
    Regular (shift s g) p :=
  ⟨hg.cd.comp p (f := (· + tx s 0)) (by fun_prop),
    (continuousAt_id.add continuousAt_const).eventually hg.sliced_near⟩

lemma radialAt_shift (s : ℝ) : RadialAt (shift s g) p ↔ RadialAt g (p + tx s 0) := by
  have h := grad_translate (fun p => rad (sp p)) (tx s 0) p
  simp only [sp_add, sp_tx, add_zero] at h
  rw [RadialAt, RadialAt, h]
  rfl

private lemma shift_tube {s : ℝ} (t : Tube g a b I) (h : ∀ u ∈ J, u + s ∈ I) :
    Tube (shift s g) a b J := by
  have he (p : V 4) : sp (p + tx s 0) = sp p := by simp [sp_add]
  have hm : MapsTo (· + tx s 0) (tube a b J) (tube a b I) :=
    fun p hp => ⟨h _ hp.1, by rw [he]; exact hp.2⟩
  exact ⟨t.inner_nonneg, t.lt, fun _ hp => shift_regular (t.reg _ (hm hp)),
    fun hn _ hp e => (radialAt_shift s).mpr (t.inflow hn _ (hm hp) (by rw [he, e])),
    fun _ hp e => (radialAt_shift s).mpr (t.outflow _ (hm hp) (by rw [he, e]))⟩

/-! ## Window convergence -/

private lemma compact_ev (hS : IsCompact S) {P : ι → V 4 → Prop}
    (h : ∀ p ∈ S, ∀ᶠ z in l ×ˢ 𝓝[S] p, P z.1 z.2) :
    ∀ᶠ i in l, ∀ p ∈ S, P i p := by
  have ev : ∀ᶠ z in l ×ˢ 𝓝ˢ S, z.2 ∈ S → P z.1 z.2 := by
    apply hS.mem_prod_nhdsSet_of_forall
    intro p hp
    obtain ⟨A, hA, B, hB, sub⟩ := mem_prod_iff.mp (h p hp)
    filter_upwards [prod_mem_prod hA (eventually_nhdsWithin_iff.mp hB)] with z hz hs
    exact sub ⟨hz.1, hz.2 hs⟩
  obtain ⟨A, hA, B, hB, sub⟩ := mem_prod_iff.mp ev
  filter_upwards [hA] with i hi p hp
  exact @sub (i, p) ⟨hi, subset_of_mem_nhdsSet hB hp⟩ hp

lemma window_limit (hg : ContinuousOn g S) (lim : TendstoLocallyUniformlyOn G g l S)
    (hp : p ∈ S) :
    Tendsto (fun z => G z.1 z.2) (l ×ˢ 𝓝[S] p) (𝓝 (g p)) :=
  ((hg p hp).tendsto.comp tendsto_snd).congr_uniformity
    (tendstoLocallyUniformlyOn_iff_filter.mp lim p hp)

lemma window_cone (hg : ∀ p ∈ S, Regular g p)
    (hG : ∀ᶠ i in l, ∀ p ∈ S, Regular (G i) p)
    (lim : TendstoLocallyUniformlyOn G g l S) (hp : p ∈ S) :
    (ofSlice g).ConeLimit (l ×ˢ 𝓝[S] p) (fun z => ofSlice (G z.1)) Prod.snd p := by
  have hs := (hg p hp).sliced
  refine Lor.coneLimit_flat.mpr ⟨hs.good, tendsto_snd.mono_right nhdsWithin_le_nhds,
    (window_limit (regular_cont hg) lim hp).cone_ofSlice hs ?_⟩
  filter_upwards [prod_mem_prod hG self_mem_nhdsWithin] with z hz
  exact (hz.1 z.2 hz.2).sliced.isSymm

lemma temporal_persists [PathTheory] (hS : IsCompact S)
    (hg : ∀ p ∈ S, Regular g p) (hG : ∀ᶠ i in l, ∀ p ∈ S, Regular (G i) p)
    (lim : TendstoLocallyUniformlyOn G g l S)
    {f : V 4 → ℝ} (hf : (ofSlice g).TemporalOn f S) :
    ∀ᶠ i in l, (ofSlice (G i)).TemporalOn f S :=
  compact_ev hS fun p hp => (hf p hp).eventually_limit (window_cone hg hG lim hp)

private lemma persist_tube [PathTheory] (t : Tube g a b I) (hI : IsCompact I)
    (lim : TendstoLocallyUniformlyOn G g l (tube a b I))
    (ev : ∀ᶠ i in l, ∀ p ∈ tube a b I, Regular (G i) p) :
    ∀ᶠ i in l, Tube (G i) a b I := by
  have face (r : ℝ) (hr : 0 < r)
      (h : ∀ p ∈ tube a b I, rad (sp p) = r → RadialAt g p) :
      ∀ᶠ i in l, ∀ p ∈ tube a b I, rad (sp p) = r → RadialAt (G i) p := by
    have k : IsCompact (tube a b I ∩ {p | rad (sp p) = r}) :=
      (isCompact_tube hI).inter_right (isClosed_eq rad_cont continuous_const)
    filter_upwards [temporal_persists k (fun p hp => t.reg p hp.1)
      (ev.mono fun _ hu p hp => hu p hp.1) (lim.mono inter_subset_left)
      (f := fun p => rad (sp p)) fun p hp =>
        (radial_temporal_iff ((show rad (sp p) = r from hp.2).symm ▸ hr)).mpr (h p hp.1 hp.2)]
      with i hi p hp he
    exact (radial_temporal_iff (he.symm ▸ hr)).mp (hi p ⟨hp, he⟩)
  filter_upwards [ev, eventually_all.mpr (fun hn =>
    face a (t.inner_nonneg.lt_of_ne (Ne.symm hn)) (t.inflow hn)),
    face b (t.inner_nonneg.trans_lt t.lt) t.outflow] with i hi ha hb
  exact ⟨t.inner_nonneg, t.lt, hi, ha, hb⟩

/-! ## Timelike stability -/

/-- Timelike lower semicontinuity in one window around one point
(up to the boundary of the convergence set). -/
lemma window_time (hg : ContinuousOn g S) (lim : TendstoLocallyUniformlyOn G g l S)
    (hp : p ∈ S) (hv : (ofSlice g).time p v) :
    ∃ U ∈ 𝓝 p, ∃ W ∈ 𝓝 v, ∀ᶠ i in l, ∀ q ∈ U ∩ S, ∀ w ∈ W, (ofSlice (G i)).time q w := by
  have h : ∀ᶠ z in (l ×ˢ 𝓝[S] p) ×ˢ 𝓝 v, (ofSlice (G z.1.1)).time z.1.2 z.2 := by
    have sq := ((window_limit hg lim hp).comp tendsto_fst).bil
      (tendsto_snd (g := 𝓝 v)) tendsto_snd
    exact (sq.eventually (gt_mem_nhds hv.1)).and
      (((continuous_apply 0).tendsto v).comp tendsto_snd |>.eventually (lt_mem_nhds hv.2))
  obtain ⟨A, hA, W, hW, hw⟩ := mem_prod_iff.mp h
  obtain ⟨B, hB, C, hC, hc⟩ := mem_prod_iff.mp hA
  obtain ⟨U, hU, sub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hC
  refine ⟨U, hU, W, hW, ?_⟩
  filter_upwards [hB] with i hi q hq w hw'
  exact @hw ((i, q), w) ⟨hc ⟨hi, sub hq⟩, hw'⟩

private lemma persist_chron [PathTheory] (hc : Chordal g S)
    (hg : ContinuousOn g S) (lim : TendstoLocallyUniformlyOn G g l S)
    (h : (ofSlice g).Chron S p q)
    (hx : Tendsto x l (𝓝 p)) (hy : Tendsto y l (𝓝 q)) :
    ∀ᶠ i in l, x i ∈ S → y i ∈ S → (ofSlice (G i)).Chron S (x i) (y i) := by
  have shadows : Shadows l (fun _ => 0) S G g := by
    intro z hz v hv
    simpa only [tx_zero_zero, zero_add] using window_time hg lim hz hv
  obtain ⟨U, hU, W, hW, ev⟩ := shadows.lift (Y := S) hc
    (fun _ _ hz => by simpa only [tx_zero_zero, zero_add] using hz) h
  filter_upwards [ev, hx.eventually hU, hy.eventually hW] with i hi hx' hy' h₁ h₂
  simpa only [tx_zero_zero, zero_add] using hi (x i) ⟨hx', h₁⟩ (y i) ⟨hy', h₂⟩

private lemma persist_open [PathTheory] (o : IsOpen S)
    (hg : ContinuousOn g S) (lim : TendstoLocallyUniformlyOn G g l S)
    (h : (ofSlice g).Chron S p q)
    (hx : Tendsto x l (𝓝 p)) (hy : Tendsto y l (𝓝 q)) :
    ∀ᶠ i in l, (ofSlice (G i)).Chron S (x i) (y i) := by
  have hc : Chordal g S := by
    intro z hz v _
    obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.mp o z hz
    exact ⟨_, Metric.ball_mem_nhds z hr, _, univ_mem,
      fun _ hw _ hw' _ _ _ => ((convex_ball z r).segment_subset hw.1 hw'.1).trans hb⟩
  filter_upwards [persist_chron hc hg lim h hx hy, hx.eventually (o.mem_nhds h.left_mem),
    hy.eventually (o.mem_nhds h.right_mem)] with i hi hx' hy'
  exact hi hx' hy'

lemma Tube.chordal (t : Tube g a b I) (hI : I.OrdConnected) :
    Chordal g (tube a b I) :=
  chordal_shell (hI.convex) fun ha p hp he _ hv =>
    (t.inflow ha.ne' p hp he).dot_pos (he.symm ▸ ha) (t.reg p hp) hv

/-! ## Causal closure -/

section
variable [PathTheory]

-- Uniform version of Lor.TemporalOn.bound.

lemma window_bound (hS : IsCompact S)
    (hg : ∀ p ∈ S, Regular g p) (hG : ∀ᶠ i in l, ∀ p ∈ S, Regular (G i) p)
    (lim : TendstoLocallyUniformlyOn G g l S) {τ f : V 4 → ℝ}
    (hτ : (ofSlice g).TemporalOn τ S) (hf : ∀ p ∈ S, ContDiffAt ℝ 1 f p) :
    ∃ C > 0, ∀ᶠ i in l, ∀ p q, (ofSlice (G i)).Causal S p q →
      |f q - f p| ≤ C * (τ q - τ p) := by
  have ev := hτ.perturb (regular_good hg) hS
    (fun p hp => (cdAt_iff_contDiffAt (flat 4) line).mpr (hf p hp))
  have neg : Tendsto (fun x : ℝ => -x) (𝓝 0) (𝓝 0) := by
    simpa using continuous_neg.tendsto (0 : ℝ)
  obtain ⟨ε, hε, h₁, h₂⟩ :=
    ((frequently_gt_nhds (0 : ℝ)).and_eventually (ev.and (neg.eventually ev))).exists
  refine ⟨ε⁻¹, inv_pos.mpr hε, ?_⟩
  filter_upwards [temporal_persists hS hg hG lim h₁, temporal_persists hS hg hG lim h₂]
    with i plus minus p q h
  rw [le_inv_mul_iff₀ hε, ← abs_of_pos hε, ← abs_mul, abs_le]
  constructor
  · linarith only [h.temporal_le plus]
  · linarith only [h.temporal_le minus]

omit [PathTheory] in
lemma window_mono (lim : TendstoLocallyUniformlyOn G g l S) {m : Filter ι} (le : m ≤ l) :
    TendstoLocallyUniformlyOn G g m S := by
  rw [tendstoLocallyUniformlyOn_iff_filter] at *
  intro p hp s hs
  exact prod_mono le le_rfl (lim _ hp s hs)

private lemma causal_closed [l.NeBot] (hS : IsCompact S)
    (hg : ∀ p ∈ S, Regular g p) (hG : ∀ᶠ i in l, ∀ p ∈ S, Regular (G i) p)
    (lim : TendstoLocallyUniformlyOn G g l S)
    (h : ∀ᶠ i in l, (ofSlice (G i)).Causal S (x i) (y i))
    (hx : Tendsto x l (𝓝 p)) (hy : Tendsto y l (𝓝 q)) :
    (ofSlice g).Causal S p q :=
  Lor.Limit.causal_limit (G := fun i => ofSlice (G i))
    (regular_good hg) hS (regular_temporal hg)
    (fun _ => window_cone hg hG lim)
    (hG.mono fun _ r => ⟨regular_good r, regular_temporal r⟩) hx hy h

private lemma limit_tube [l.NeBot] (t : Tube g a b I) (hI : IsClosed I)
    (lim : TendstoLocallyUniformlyOn G g l (tube a b I))
    (ev : ∀ᶠ i in l, Tube (G i) a b I)
    (h : ∀ᶠ i in l, (ofSlice (G i)).Causal (tube a b I) (x i) (y i))
    (hx : Tendsto x l (𝓝 p)) (hy : Tendsto y l (𝓝 q)) :
    (ofSlice g).Causal (tube a b I) p q := by
  obtain ⟨s, hs⟩ := exists_lt (p 0)
  obtain ⟨u, hu⟩ := exists_gt (q 0)
  have k : IsCompact (Icc s u ∩ I) := isCompact_Icc.inter_right hI
  have sub : tube a b (Icc s u ∩ I) ⊆ tube a b I := tube_mono inter_subset_right
  refine (causal_closed (isCompact_tube k) (t.mono inter_subset_right).reg
    (ev.mono fun _ e => (e.mono inter_subset_right).reg) (lim.mono sub) ?_ hx hy).mono sub
  filter_upwards [ev, h, (tendsto_pi_nhds.mp hx 0).eventually (lt_mem_nhds hs),
    (tendsto_pi_nhds.mp hy 0).eventually (gt_mem_nhds hu)] with i e hi hs' hu'
  exact hi.restrict fun _ h₁ h₂ =>
    ⟨⟨⟨hs'.le.trans (h₁.temporal_le e.temporal), (h₂.temporal_le e.temporal).trans hu'.le⟩,
        h₁.right_mem.1⟩, h₁.right_mem.2⟩

end

theorem makeTubeAPI [PathTheory] [Lor.PushAPI] : TubeAPI where
  causal_closed := causal_closed
  chron_open := persist_open
  causal_limit := limit_tube
  chron_limit t hI := persist_chron (t.chordal hI) (regular_cont t.reg)
  pushUp := push_tube
  nhds := nhds_tube
  shift := shift_tube
  persists := persist_tube

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Geometry.makeTubeAPI

end Geometry
end

section
namespace World.Signal

open Set Filter Bichar Geometry Graph
open Lor (ofSlice PathTheory)
open scoped Matrix.Norms.Elementwise Topology

variable {g h : Met} {p q : V 4} {I J : Set ℝ} {s D low high : ℝ}

/-! ## Conformal and time shifts -/

lemma time_of_scale {S : Set (V 4)}
    (he : ∀ p ∈ S, ∃ c : ℝ, 0 < c ∧ h p = c • g p)
    (p) (hp : p ∈ S) (v) :
    (ofSlice h).time p v ↔ (ofSlice g).time p v := by
  obtain ⟨c, hc, e⟩ := he p hp
  change (Cone.ofSlice (h p)).time v ↔ _
  rw [e, Cone.ofSlice_smul hc]
  rfl

lemma causal_of_scale {S : Set (V 4)}
    (he : ∀ p ∈ S, ∃ c : ℝ, 0 < c ∧ h p = c • g p)
    (p) (hp : p ∈ S) (v) :
    (ofSlice h).causal p v ↔ (ofSlice g).causal p v := by
  obtain ⟨c, hc, e⟩ := he p hp
  change (Cone.ofSlice (h p)).causal v ↔ _
  rw [e, Cone.ofSlice_smul hc]
  exact Cone.scale_causal _ hc

private lemma congr_flash (f : Flash g I D low high)
    (he : ∀ p ∈ chamber I, ∃ c : ℝ, 0 < c ∧ h p = c • g p) :
    Flash h I D low high :=
  have hc p hp v := (causal_of_scale he p hp v).mp
  have ht p hp v := (time_of_scale he p hp v).mpr
  ⟨fun hp hr c h₁ h₂ => (f.send hp hr (c.change hc) h₁ h₂).change ht,
   fun hq hr c h₁ h₂ => (f.deliver hq hr (c.change hc) h₁ h₂).change ht⟩

private lemma congr_release (f : Release g I D)
    (he : ∀ p ∈ txDisk I, ∃ c : ℝ, 0 < c ∧ h p = c • g p) :
    Release h I D := by
  intro p hp hr ht
  obtain ⟨q, hq, hqt, c⟩ := f hp hr ht
  exact ⟨q, hq, hqt, c.change fun u hu v => (time_of_scale he u hu v).mpr⟩

lemma shift_shift (u s : ℝ) (g : Met) : shift u (shift s g) = shift (u + s) g := by
  funext p
  simp [shift, add_assoc, ← tx_add]

lemma shift_zero (g : Met) : shift 0 g = g := by
  funext p
  simp [shift, tx_zero_zero]

section
variable [PathTheory]

lemma Flash.shift_exact (f : Flash g I D low high)
    (h : ∀ u, u ∈ J ↔ u + s ∈ I) :
    Flash (Bichar.shift s g) J D low high := by
  have m (p) : p ∈ chamber J ↔ p + tx s 0 ∈ chamber I := by
    simp [chamber, h, sp_add]
  have step {p q : V 4} (e : p 0 + D ≤ q 0) :
      (p + tx s 0 : V 4) 0 + D ≤ (q + tx s 0 : V 4) 0 := by
    rw [Pi.add_apply, Pi.add_apply, add_right_comm]
    gcongr
  constructor
  · intro p q a hp hr c h₁ h₂
    exact (Lor.chron_shift_iff m).mpr (f.send ((m p).mp hp) (by simpa [sp_add])
      ((Lor.causal_shift_iff m).mp c) (step h₁) (step h₂))
  · intro p q b hq hr c h₁ h₂
    exact (Lor.chron_shift_iff m).mpr (f.deliver ((m q).mp hq) (by simpa [sp_add])
      ((Lor.causal_shift_iff m).mp c) (step h₁) (step h₂))

lemma Release.shift_exact (f : Release g I D) (h : ∀ u, u ∈ J ↔ u + s ∈ I) :
    Release (Bichar.shift s g) J D := by
  intro p hp hr ht
  have m (p) : p ∈ txDisk J ↔ p + tx s 0 ∈ txDisk I := by
    simp [txDisk, h, sp_add]
  have e : (p + tx s 0 : V 4) 0 + D = p 0 + D + s := add_right_comm _ s D
  obtain ⟨q, hq, hqt, c⟩ := f ((m p).mp hp) (by simpa [sp_add]) (by rw [e, ← h]; exact ht)
  rw [e] at hqt
  exact ⟨q - tx s 0, by simpa [sp_sub], sub_lt_iff_lt_add.mpr hqt,
    (Lor.chron_shift_iff m).mpr (by simpa)⟩

lemma Flash.restrict (f : Flash g I D low high) (t : TubeE g I)
    (hJ : J.OrdConnected) (sub : J ⊆ I) :
    Flash g J D low high :=
  have inc : chamber J ⊆ chamber I := tube_mono sub
  ⟨fun hp hr c h₁ h₂ => (t.convex_time hJ).chron t.good
    (f.send (inc hp) hr (c.mono inc) h₁ h₂) hp c.right_mem,
   fun hq hr c h₁ h₂ => (t.convex_time hJ).chron t.good
    (f.deliver (inc hq) hr (c.mono inc) h₁ h₂) c.left_mem hq⟩

lemma Release.restrict (f : Release g I D) (t : TubeI g I)
    (hJ : J.OrdConnected) (sub : J ⊆ I) :
    Release g J D := by
  intro p hp hr ht
  obtain ⟨q, hq, hqt, c⟩ := f ⟨sub hp.1, hp.2⟩ hr (sub ht)
  refine ⟨q, hq, hqt, ?_⟩
  rw [← tube_i] at hp c ⊢
  exact (t.convex_time hJ).chron t.good c hp
    ⟨hJ.out hp.1 ht ⟨(c.causal t.good).temporal_le t.temporal, hqt.le⟩, c.right_mem.2⟩

private lemma shift_flash (f : Flash g I D low high) (t : TubeE g I)
    (hJ : J.OrdConnected) (h : ∀ u ∈ J, u + s ∈ I) :
    Flash (shift s g) J D low high :=
  (f.shift_exact (J := {u | u + s ∈ I}) (fun _ => Iff.rfl)).restrict
    (Geometry.shift_tube t fun _ => id) hJ (fun _ => h _)

private lemma shift_release (f : Release g I D) (t : TubeI g I)
    (hJ : J.OrdConnected) (h : ∀ u ∈ J, u + s ∈ I) :
    Release (shift s g) J D :=
  (f.shift_exact (J := {u | u + s ∈ I}) (fun _ => Iff.rfl)).restrict
    (Geometry.shift_tube t fun _ => id) hJ (fun _ => h _)

end

/-! ## Window splicing -/

lemma intermediate_causal {M : Mfd 4} {G : Lor M} {x y : M} {S : Set M}
    {f : M → ℝ} (c : G.Causal S x y) (hf : ContinuousOn f S)
    (h : s ∈ Icc (f x) (f y)) :
    ∃ z, f z = s ∧ G.Causal S x z ∧ G.Causal S z y := by
  obtain ⟨P, hp, m, rfl, rfl⟩ := c
  obtain ⟨t, ht, he⟩ := intermediate_value_Icc zero_le_one (hf.comp hp.continuousOn m) h
  exact ⟨P t, he, hp.causal_of_le m ht.1 (Icc_subset_Icc_right ht.2),
    hp.causal_of_le m ht.2 (Icc_subset_Icc_left ht.1)⟩

private lemma diff_window (s d u : ℝ) :
    u ∈ Icc (s-d) (s+d) ↔ u + -s ∈ Icc (-d) d := by
  constructor <;> rintro ⟨h, h'⟩ <;> constructor <;> linarith

private lemma splice_flash [PathTheory] [TubeAPI] (t : TubeE g I) (hI : I.OrdConnected)
    (hD : 0 < D) (loc : ∀ s, s - D ∈ I → s + D ∈ I →
      ∃ d ∈ Ioc 0 D, Flash (shift s g) (Icc (-d) d) d low high) :
    Flash g I D low high := by
  have window {a b : V 4} (through : (ofSlice g).Causal (chamber I) a b)
      {s : ℝ} (h₁ : a 0 + D ≤ s) (h₂ : s + D ≤ b 0) :
      ∃ d J, ∃ u v : V 4, J ⊆ I ∧ s ∈ J ∧ Flash g J d low high ∧
        u 0 + d ≤ s ∧ s + d ≤ v 0 ∧ (ofSlice g).Causal (chamber J) u v ∧
        (ofSlice g).Causal (chamber I) a u ∧ (ofSlice g).Causal (chamber I) v b := by
    have sub := hI.out through.left_mem.1 through.right_mem.1
    have le : s-D ≤ s+D := by linarith only [hD]
    have ha := le_sub_iff_add_le.mpr h₁
    obtain ⟨d, ⟨hd, hd'⟩, fl⟩ := loc s (sub ⟨ha, le.trans h₂⟩) (sub ⟨ha.trans le, h₂⟩)
    have h₃ : a 0 ≤ s-d := ha.trans (by gcongr)
    have h₄ : s+d ≤ b 0 := le_trans (by gcongr) h₂
    have hs : s ∈ Icc (s-d) (s+d) := by constructor <;> linarith only [hd]
    have le' := hs.1.trans hs.2
    have con := (continuous_apply (A := fun _ : Fin 4 => ℝ) 0).continuousOn
      (s := chamber I)
    obtain ⟨u, hu, cau, cub⟩ := intermediate_causal through con ⟨h₃, le'.trans h₄⟩
    obtain ⟨v, hv, cuv, cvb⟩ := intermediate_causal cub con ⟨hu.le.trans le', h₄⟩
    have fl' := fl.shift_exact (diff_window s d)
    rw [shift_shift, neg_add_cancel, shift_zero] at fl'
    exact ⟨d, _, u, v, (Icc_subset_Icc h₃ h₄).trans sub, hs, fl',
      le_sub_iff_add_le.mp hu.le, hv.ge,
      (t.convex_time ordConnected_Icc).causal cuv
        ⟨⟨hu.ge, hu.le.trans le'⟩, cuv.left_mem.2⟩
        ⟨⟨le'.trans hv.ge, hv.le⟩, cuv.right_mem.2⟩, cau, cvb⟩
  constructor
  · intro p q a hp hr c h₁ h₂
    obtain ⟨_, _, _, _, sub, hs, f, e₁, e₂, cuv, -, cvq⟩ := window c h₁ h₂
    exact (t.pushUp hI).left ((f.send ⟨hs, hp.2⟩ hr cuv e₁ e₂).mono (tube_mono sub)) cvq
  · intro p q b hq hr c h₁ h₂
    obtain ⟨_, _, _, _, sub, hs, f, e₁, e₂, cuv, cpu, -⟩ := window c h₁ h₂
    exact (t.pushUp hI).right cpu ((f.deliver ⟨hs, hq.2⟩ hr cuv e₁ e₂).mono (tube_mono sub))

lemma txDisk_mono (sub : J ⊆ I) : txDisk J ⊆ txDisk I :=
  fun _ hp => ⟨sub hp.1, hp.2⟩

private lemma splice_release [PathTheory] (hI : I.OrdConnected)
    (loc : ∀ s, s ∈ I → s + D ∈ I →
      ∃ d ∈ Ioc 0 D, Release (shift s g) (Icc 0 d) d) :
    Release g I D := by
  intro p hp hr ht
  obtain ⟨d, ⟨hd, le⟩, r⟩ := loc (p 0) hp.1 ht
  have e (u : ℝ) : u ∈ Icc (p 0) (p 0 + d) ↔ u + -(p 0) ∈ Icc 0 d := by
    constructor <;> rintro ⟨h, h'⟩ <;> constructor <;> linarith only [h, h']
  have f := r.shift_exact e
  rw [shift_shift, neg_add_cancel, shift_zero] at f
  have a := le_add_of_nonneg_right (a := p 0) hd.le
  have b : p 0 + d ≤ p 0 + D := by gcongr
  obtain ⟨q, hq, hqt, c⟩ := f ⟨⟨le_rfl, a⟩, hp.2⟩ hr ⟨a, le_rfl⟩
  exact ⟨q, hq, hqt.trans_le b, c.mono
    (txDisk_mono ((Icc_subset_Icc_right b).trans (hI.out hp.1 ht)))⟩

/-! ## Persistence -/

variable {ι : Type} {l : Filter ι} {G : ι → Met}

private lemma via_ultra {P : ι → Prop}
    (h : ∀ u : Ultrafilter ι, ↑u ≤ l → ∀ᶠ i in u, P i) :
    ∀ᶠ i in l, P i :=
  le_principal_iff.mp (le_iff_ultrafilter.mpr fun u hu => le_principal_iff.mpr (h u hu))

private lemma via_all {α : Type} {u : Ultrafilter ι} {R : ι → α → Prop}
    (h : ∀ x : ι → α, ∀ᶠ i in u, R i (x i)) :
    ∀ᶠ i in u, ∀ p, R i p := by
  by_contra hn
  rw [not_eventually, Ultrafilter.frequently_iff_eventually] at hn
  simp only [not_forall] at hn
  obtain ⟨x, hx⟩ := hn.choice
  obtain ⟨i, hi, hi'⟩ := (hx.and (h x)).exists
  exact hi hi'

private lemma compact_lim {u : Ultrafilter ι} {x : ι → V 4} {K : Set (V 4)}
    (k : IsCompact K) (h : ∀ᶠ i in u, x i ∈ K) :
    ∃ p ∈ K, Tendsto x u (𝓝 p) :=
  k.ultrafilter_le_nhds' (u.map x) h

/-- Combining both tests for the same through path. -/
lemma flash_iff : Flash g I D low high ↔
    ∀ p a b, p ∈ chamber I → (ofSlice g).Causal (chamber I) a b →
      a 0 + D ≤ p 0 → p 0 + D ≤ b 0 →
      (rad (sp p) ≤ low → (ofSlice g).Chron (chamber I) p b) ∧
      (high ≤ rad (sp p) → (ofSlice g).Chron (chamber I) a p) :=
  ⟨fun f _ _ _ hp c h₁ h₂ =>
     ⟨fun hr => f.send hp hr c h₁ h₂, fun hr => f.deliver hp hr c h₁ h₂⟩,
   fun h => ⟨fun hp hr c h₁ h₂ => (h _ _ _ hp c h₁ h₂).1 hr,
     fun hq hr c h₁ h₂ => (h _ _ _ hq c h₁ h₂).2 hr⟩⟩

private lemma persist_flash [TubeAPI] (f : Flash g I D low high)
    (t : TubeE g I) (hI : IsCompact I) (ho : I.OrdConnected)
    (ev : ∀ᶠ i in l, TubeE (G i) I)
    (lim : TendstoLocallyUniformlyOn G g l (chamber I)) :
    ∀ᶠ i in l, Flash (G i) I D low high := by
  apply via_ultra
  intro u hu
  have lm := window_mono lim hu
  simp only [flash_iff]
  refine via_all fun x => via_all fun y => via_all fun z => ?_
  rw [Ultrafilter.eventually_imp]; intro hx
  rw [Ultrafilter.eventually_imp]; intro c
  rw [Ultrafilter.eventually_imp]; intro h₁
  rw [Ultrafilter.eventually_imp]; intro h₂
  have k : IsCompact (chamber I) := isCompact_tube hI
  obtain ⟨p, hp, lx⟩ := compact_lim k hx
  obtain ⟨a, -, ly⟩ := compact_lim k (c.mono fun _ hi => hi.left_mem)
  obtain ⟨b, -, lz⟩ := compact_lim k (c.mono fun _ hi => hi.right_mem)
  have cab := t.causal_limit hI.isClosed lm (ev.filter_mono hu) c ly lz
  have xt := tendsto_pi_nhds.mp lx 0
  obtain ⟨hs, hd⟩ := flash_iff.mp f p a b hp cab
    (le_of_tendsto_of_tendsto ((tendsto_pi_nhds.mp ly 0).add_const D) xt h₁)
    (le_of_tendsto_of_tendsto (xt.add_const D) (tendsto_pi_nhds.mp lz 0) h₂)
  have lr := (Geometry.rad_cont.tendsto p).comp lx
  rw [eventually_and, Ultrafilter.eventually_imp, Ultrafilter.eventually_imp]
  constructor
  · intro hr
    filter_upwards [t.chron_limit ho lm (hs (le_of_tendsto lr hr)) lx lz, hx, c]
      with i hi mx ci
    exact hi mx ci.right_mem
  · intro hr
    filter_upwards [t.chron_limit ho lm (hd (ge_of_tendsto lr hr)) ly lx, hx, c]
      with i hi mx ci
    exact hi ci.left_mem mx

lemma radial_step {v : V 4} (hp : 0 < rad (sp p)) (dot : 0 < sp p ⬝ᵥ sp v) (hs : 0 < s) :
    rad (sp p) < rad (sp (p + s • v)) := by
  rw [← mul_lt_mul_iff_right₀ hp, ← sq, rad_sq]
  refine lt_of_lt_of_le ?_ (dotProduct_le _ _)
  rw [sp_add, sp_smul, dotProduct_add, dotProduct_smul]
  exact lt_add_of_pos_right _ (mul_pos hs dot)

/-- Near the rim we can exit directly with a short timelike chord. -/
private lemma release_edge [PathTheory] {x : ι → V 4} (t : TubeI g I)
    (ho : I.OrdConnected) (hD : 0 < D) (ev : ∀ᶠ i in l, TubeI (G i) I)
    (lim : TendstoLocallyUniformlyOn G g l (tube 0 rim I))
    (hp : p ∈ tube 0 rim I) (hr : rad (sp p) = rim) (lx : Tendsto x l (𝓝 p)) :
    ∀ᶠ i in l, x i ∈ txDisk I → rad (sp (x i)) < rim → x i 0 + D ∈ I →
      ∃ q : V 4, rad (sp q) = rim ∧ q 0 < x i 0 + D ∧
        (ofSlice (G i)).Chron (txDisk I) (x i) q := by
  have reg := t.reg p hp
  obtain ⟨v, hv⟩ := reg.sliced.good.exists_time
  have rp : 0 < rad (sp p) := hr.symm ▸ t.lt
  have dot := (t.outflow p hp hr).dot_pos rp reg hv
  obtain ⟨U, hU, W, hW, times⟩ := window_time (regular_cont t.reg) lim hp hv
  obtain ⟨r, rr, sub⟩ := Metric.mem_nhds_iff.mp hU
  have e : ∀ᶠ z in l ×ˢ 𝓝 (0 : ℝ),
      x z.1 + z.2 • v ∈ Metric.ball p r ∧ z.2 * v 0 < D := by
    have ts : Tendsto Prod.snd (l ×ˢ 𝓝 (0 : ℝ)) (𝓝 0) := tendsto_snd
    have a := (lx.comp tendsto_fst).add (ts.smul (tendsto_const_nhds (x := v)))
    rw [zero_smul, add_zero] at a
    exact (a.eventually (Metric.ball_mem_nhds p rr)).and
      ((ts.mul_const (v 0)).eventually (gt_mem_nhds (by simpa)))
  obtain ⟨A, hA, B, hB, good⟩ := mem_prod_iff.mp e
  obtain ⟨a, b, ⟨ha, hb⟩, inc⟩ := mem_nhds_iff_exists_Ioo_subset.mp hB
  obtain ⟨δ, hδ, hδ'⟩ := exists_between hb
  have gap := hr ▸ radial_step rp dot hδ
  have out := (Geometry.rad_cont.tendsto _).comp (lx.add_const (δ • v))
  filter_upwards [ev, times, hA, out.eventually (lt_mem_nhds gap)]
    with i ti time hi exit hx lt mem
  obtain ⟨s, hs, he⟩ := intermediate_value_Icc hδ.le
    (f := fun s => rad (sp (x i + s • v)))
    (Geometry.rad_cont.comp (by fun_prop)).continuousOn
    (show rim ∈ Icc _ _ from ⟨by simpa using lt.le, exit.le⟩)
  have pos : 0 < s := lt_of_le_of_ne hs.1 (by rintro rfl; simp [lt.ne] at he)
  let q := x i + s • v
  obtain ⟨hq, hD'⟩ := @good (i, s) ⟨hi, inc ⟨ha.trans pos, hs.2.trans_lt hδ'⟩⟩
  have h₁ : x i 0 ≤ q 0 := le_add_of_nonneg_right (mul_pos pos hv.2).le
  have h₂ : q 0 < x i 0 + D := add_lt_add_of_le_of_lt le_rfl hD'
  have qm : q ∈ txDisk I := ⟨ho.out hx.1 mem ⟨h₁, h₂.le⟩, he.le⟩
  have ball : x i ∈ Metric.ball p r := by
    simpa using (@good (i, 0) ⟨hi, inc ⟨ha, hb⟩⟩).1
  have seg : segment ℝ (x i) q ⊆ txDisk I := (convexSlab ho.convex rim).segment_subset hx qm
  refine ⟨q, he, h₂, Lor.Chron.of_segment seg ?_⟩
  intro z hz
  have zm : z ∈ tube 0 rim I := by rw [tube_i]; exact seg hz
  rw [show q - x i = s • v from add_sub_cancel_left _ _]
  exact (ti.reg z zm).sliced.good.time_smul pos (time z
    ⟨sub ((convex_ball p r).segment_subset ball hq hz), zm⟩ v (mem_of_mem_nhds hW))

private lemma persist_release [PathTheory] [TubeAPI] (f : Release g I D)
    (t : TubeI g I) (hD : 0 < D) (hI : IsCompact I) (ho : I.OrdConnected)
    (ev : ∀ᶠ i in l, TubeI (G i) I)
    (lim : TendstoLocallyUniformlyOn G g l (txDisk I)) :
    ∀ᶠ i in l, Release (G i) I D := by
  rw [← tube_i] at lim
  apply via_ultra
  intro u hu
  have lm := window_mono lim hu
  refine via_all fun x => ?_
  rw [Ultrafilter.eventually_imp]
  intro hx
  have k : IsCompact (txDisk I) := tube_i ▸ isCompact_tube hI
  obtain ⟨p, hp, lx⟩ := compact_lim k hx
  rcases (mem_disk.mp hp.2).eq_or_lt with he | lt
  · have p' : p ∈ tube 0 rim I := by rwa [tube_i]
    filter_upwards [release_edge t ho hD (ev.filter_mono hu) lm p' he lx, hx]
      with i hi hxi
    exact hi hxi
  · rw [Ultrafilter.eventually_imp]; intro _
    rw [Ultrafilter.eventually_imp]; intro ht
    have time := (tendsto_pi_nhds.mp lx 0).add_const D
    obtain ⟨q, hq, hqt, c⟩ := f hp lt (hI.isClosed.mem_of_tendsto time ht)
    rw [← tube_i] at hx c ⊢
    filter_upwards [t.chron_limit ho lm c lx tendsto_const_nhds, hx,
      time.eventually (lt_mem_nhds hqt)] with i hi hxi ti
    exact ⟨q, hq, ti, hi hxi c.right_mem⟩

lemma tolerance {S : Set (V 4)} {P Q : Met → Prop}
    (h : ∀ {F : ℝ → Met}, (∀ᶠ i in 𝓝[>] 0, P (F i)) →
      TendstoLocallyUniformlyOn F g (𝓝[>] 0) S → ∀ᶠ i in 𝓝[>] 0, Q (F i)) :
    ∃ ε > 0, ∀ g', P g' → (∀ p ∈ S, dist (g' p) (g p) < ε) → Q g' := by
  by_contra! hn
  have pos : ∀ᶠ i : ℝ in 𝓝[>] 0, 0 < i := self_mem_nhdsWithin
  obtain ⟨F, bad⟩ := (pos.mono hn).choice
  have lim : TendstoUniformlyOn F g (𝓝[>] 0) S := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro δ hδ
    filter_upwards [bad, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hδ)] with i hi lt p hp
    rw [dist_comm]
    exact (hi.2.1 p hp).trans lt
  have good := h (eventually_and.mp bad).1 lim.tendstoLocallyUniformlyOn
  obtain ⟨i, hi, hi'⟩ := (bad.and good).exists
  exact hi.2.2 hi'

/-! ## Periodic chambers -/

variable {P : ℝ}

lemma phase (per : shift P g = g) (hP : 0 < P) (s : ℝ) :
    ∃ u ∈ Icc 0 P, shift s g = shift u g := by
  have h : Function.Periodic (fun s => shift s g) P := fun s => by
    change shift (s + P) g = shift s g
    rw [← shift_shift, per]
  obtain ⟨n, hn, -⟩ := existsUnique_sub_zsmul_mem_Ico hP s 0
  have mem : s - n • P ∈ Ico 0 P := by simpa using hn
  refine ⟨_, Ico_subset_Icc_self mem, ?_⟩
  simpa only [sub_add_cancel] using h.zsmul n (s - n • P)

variable [PathTheory] [TubeAPI]

private lemma periodic_flash (f : Flash g univ D low high)
    (t : TubeE g univ) (hD : 0 < D) (hP : 0 < P)
    (ev : ∀ᶠ i in l, TubeE (G i) univ ∧ shift P (G i) = G i)
    (lim : TendstoLocallyUniformlyOn G g l (chamber univ)) :
    ∀ᶠ i in l, Flash (G i) univ D low high := by
  have sub := subset_univ (Icc (-D) (D+P))
  have slab := persist_flash (f.restrict t ordConnected_Icc sub) (t.mono sub)
    isCompact_Icc ordConnected_Icc (ev.mono fun _ hi => hi.1.mono sub)
    (lim.mono (tube_mono sub))
  filter_upwards [ev, slab] with i hi fi
  apply splice_flash hi.1 ordConnected_univ hD
  intro s _ _
  obtain ⟨u, hu, he⟩ := phase hi.2 hP s
  rw [he]
  exact ⟨D, ⟨hD, le_rfl⟩, shift_flash fi (hi.1.mono sub) ordConnected_Icc fun _ hv =>
    ⟨hv.1.trans (le_add_of_nonneg_right hu.1), add_le_add hv.2 hu.2⟩⟩

private lemma periodic_release (f : Release g univ D)
    (t : TubeI g univ) (hD : 0 < D) (hP : 0 < P)
    (ev : ∀ᶠ i in l, TubeI (G i) univ ∧ shift P (G i) = G i)
    (lim : TendstoLocallyUniformlyOn G g l (txDisk univ)) :
    ∀ᶠ i in l, Release (G i) univ D := by
  have sub := subset_univ (Icc 0 (D+P))
  have slab := persist_release (f.restrict t ordConnected_Icc sub) (t.mono sub)
    hD isCompact_Icc ordConnected_Icc (ev.mono fun _ hi => hi.1.mono sub)
    (lim.mono (txDisk_mono sub))
  filter_upwards [ev, slab] with i hi fi
  apply splice_release ordConnected_univ
  intro s _ _
  obtain ⟨u, hu, he⟩ := phase hi.2 hP s
  rw [he]
  exact ⟨D, ⟨hD, le_rfl⟩, shift_release fi (hi.1.mono sub) ordConnected_Icc fun _ hv =>
    ⟨hv.1.trans (le_add_of_nonneg_right hu.1), add_le_add hv.2 hu.2⟩⟩

end World.Signal
end

section
namespace World.Signal

theorem makeFlashAPI [Lor.PathTheory] [Geometry.TubeAPI] : FlashAPI where
  flash_congr := congr_flash
  flash_shift := shift_flash
  flash_localize := splice_flash
  flash_tolerance f t _ k o := tolerance (persist_flash f t k o)
  flash_persists f t _ := persist_flash f t
  flash_periodic := periodic_flash
  release_congr := congr_release
  release_shift := shift_release
  release_localize _ o _ := splice_release o
  release_tolerance f t d k o := tolerance (persist_release f t d k o)
  release_persists := persist_release
  release_periodic := periodic_release

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.World.Signal.makeFlashAPI

end World.Signal
end

namespace Geometry

open Set Filter Bichar
open Lor (ofSlice PathTheory)
open scoped Matrix.Norms.Elementwise Topology

/-! ## Sweeping

If on an entire shell the radius is temporal, in steady geometry, we have
a duration bound and can reach both faces (future and past respectively).
-/

structure Sweep (g : Met) (a b : ℝ) : Prop where
  steady : ∀ t, shift t g = g
  pos : 0 < a
  lt : a < b
  reg : ∀ p ∈ shell a b, Regular g p
  radial : ∀ p ∈ shell a b, RadialAt g p

variable {g : Met} {a b r : ℝ} {p q : V 4} {I : Set ℝ}

lemma Sweep.setup (s : Sweep g a b) : Setup g a b :=
  ⟨s.pos.le, s.lt, fun _ hp => s.reg _ hp.2, fun _ _ hp _ => s.radial _ hp.2,
    fun _ hp _ => s.radial _ hp.2⟩

lemma Sweep.temporal (s : Sweep g a b) :
    (ofSlice g).TemporalOn (fun p => rad (sp p)) (shell a b) :=
  fun _ hp => (radial_temporal_iff (s.pos.trans_le hp.1)).mpr (s.radial _ hp)

lemma Tube.closed_causal [TubeAPI] (t : Tube g a b I) (hI : IsClosed I) :
    IsClosed {z : V 4 × V 4 | (ofSlice g).Causal (tube a b I) z.1 z.2} := by
  rw [isClosed_iff_forall_filter]
  intro p f _ h lim
  have conv : TendstoUniformlyOn (fun _ => g) g f (tube a b I) :=
    Metric.tendstoUniformlyOn_iff.mpr fun ε hε => .of_forall fun _ _ _ => by simpa
  exact t.causal_limit hI conv.tendstoLocallyUniformlyOn (.of_forall fun _ => t)
    (le_principal_iff.mp h)
    ((continuous_fst.tendsto p).mono_left lim)
    ((continuous_snd.tendsto p).mono_left lim)

variable [PathTheory]

lemma Sweep.duration (s : Sweep g a b) :
    ∃ D > 0, ∀ ⦃p q⦄, (ofSlice g).Causal (shell a b) p q → q 0 ≤ p 0 + D := by
  let S := tube a b (Icc (-1) 1)
  have sub : S ⊆ shell a b := fun _ hp => hp.2
  obtain ⟨C, hC, bound⟩ := (s.temporal.mono sub).bound ((regular_good s.reg).mono sub)
    (isCompact_tube isCompact_Icc) (f := fun p : V 4 => p 0)
    (fun _ _ => (cdAt_iff_contDiffAt (flat 4) line).mpr (by fun_prop))
  refine ⟨C * (b - a), mul_pos hC (sub_pos.mpr s.lt), fun p q c => ?_⟩
  suffices q 0 - p 0 ≤ C * (rad (sp q) - rad (sp p)) from
    sub_le_iff_le_add'.mp (this.trans (mul_le_mul_of_nonneg_left
      (sub_le_sub c.right_mem.2 c.left_mem.1) hC.le))
  refine c.of_local (fun x y => y 0 - x 0 ≤ C * (rad (sp y) - rad (sp x))) ?_ ?_
  · intro x y z h₁ h₂
    linarith only [h₁, h₂]
  · intro z _
    let t := -(z 0)
    let V := {x : V 4 | x 0 + t ∈ Icc (-1) 1}
    refine ⟨V, ((continuous_apply 0).add continuous_const).continuousAt
      (Icc_mem_nhds (by simp) (by simp)), ?_⟩
    intro x y cxy
    have e (x) : x ∈ shell a b ∩ V ↔ x + tx t 0 ∈ S := by
      simp [shell, V, S, tube, sp_add, and_comm]
    rw [← s.steady t] at cxy
    have k := bound _ _ ((Lor.causal_shift_iff e).mp cxy)
    simpa [sp_add] using (le_abs_self _).trans k

variable [TubeAPI]

private lemma open_sweep (s : Sweep g a b) :
    ∃ U, IsOpen U ∧ shell a b ⊆ U ∧ (ofSlice g).GoodOn U ∧
      (ofSlice g).CausallyConvex U (shell a b) ∧
      (ofSlice g).TemporalOn (fun p => rad (sp p)) U := by
  obtain ⟨U, o, sub, reg, hc⟩ := s.setup.nhds ordConnected_univ
  rw [tube_univ] at sub hc
  let S := {p | (ofSlice g).TemporalAt (fun x => rad (sp x)) p}
  have good := regular_good reg
  refine ⟨U ∩ S, isOpen_iff_mem_nhds.mpr ?_, fun _ hp => ⟨sub hp, s.temporal _ hp⟩,
    good.mono inter_subset_left, hc.mono inter_subset_left, fun _ hp => hp.2⟩
  rintro p ⟨hp, ht⟩
  exact inter_mem (o.mem_nhds hp)
    ((o.nhdsWithin_eq hp) ▸ (Lor.TemporalAt.eventually ht good hp))

lemma Sweep.reaches (s : Sweep g a b) (hp : p ∈ shell a b) :
    (∃ q, rad (sp q) = a ∧ (ofSlice g).Causal (shell a b) q p) ∧
    (∃ q, rad (sp q) = b ∧ (ofSlice g).Causal (shell a b) p q) := by
  obtain ⟨D, -, bound⟩ := s.duration
  have ht := regular_temporal s.reg
  have cl := s.setup.closed_causal isClosed_univ
  rw [tube_univ] at cl
  obtain ⟨U, o, sub, good, hc, temp⟩ := open_sweep s
  have refl : (ofSlice g).Causal (shell a b) p p := .refl hp
  constructor
  · have k : IsCompact {q | (ofSlice g).Causal (shell a b) q p} :=
      (isCompact_tube (a := a) (b := b) (I := Icc (p 0 - D) (p 0)) isCompact_Icc)
        |>.of_isClosed_subset
        (cl.preimage (continuous_id.prodMk continuous_const))
        (fun _ c => ⟨⟨sub_le_iff_le_add.mpr (bound c), c.temporal_le ht⟩, c.left_mem⟩)
    obtain ⟨q, c, mn⟩ := k.exists_isMinOn ⟨p, refl⟩ rad_cont.continuousOn
    change (ofSlice g).Causal _ q p at c
    have hq := c.left_mem
    refine ⟨q, le_antisymm ?_ hq.1, c⟩
    by_contra! lt
    obtain ⟨z, h, hz⟩ :=
      ((PathTheory.frequent_chron good (o.mem_nhds (sub hq))).2.and_eventually
        (rad_cont.continuousAt.eventually (lt_mem_nhds lt))).exists
    have r := h.temporal_lt good temp
    exact r.not_ge (mn ((hc.causal (h.causal good) ⟨hz.le, r.le.trans hq.2⟩ hq).trans c))
  · have k : IsCompact {q | (ofSlice g).Causal (shell a b) p q} :=
      (isCompact_tube (a := a) (b := b) (I := Icc (p 0) (p 0 + D)) isCompact_Icc)
        |>.of_isClosed_subset
        (cl.preimage (continuous_const.prodMk continuous_id))
        (fun _ c => ⟨⟨c.temporal_le ht, bound c⟩, c.right_mem⟩)
    obtain ⟨q, c, mx⟩ := k.exists_isMaxOn ⟨p, refl⟩ rad_cont.continuousOn
    change (ofSlice g).Causal _ p q at c
    have hq := c.right_mem
    refine ⟨q, le_antisymm hq.2 ?_, c⟩
    by_contra! lt
    obtain ⟨z, h, hz⟩ :=
      ((PathTheory.frequent_chron good (o.mem_nhds (sub hq))).1.and_eventually
        (rad_cont.continuousAt.eventually (gt_mem_nhds lt))).exists
    have r := h.temporal_lt good temp
    exact r.not_ge (mx (c.trans (hc.causal (h.causal good) hq ⟨hq.1.trans r.le, hz.le⟩)))

lemma Sweep.reach_future (s : Sweep g a b) (hp : p ∈ shell a b)
    (hr : r ∈ Icc (rad (sp p)) b) :
    ∃ q, rad (sp q) = r ∧ (ofSlice g).Causal (shell a b) p q := by
  obtain ⟨z, hz, c⟩ := (s.reaches hp).2
  obtain ⟨q, hq, cpq, -⟩ :=
    World.Signal.intermediate_causal c rad_cont.continuousOn (hz.symm ▸ hr)
  exact ⟨q, hq, cpq⟩

lemma Sweep.reach_past (s : Sweep g a b) (hp : p ∈ shell a b)
    (hr : r ∈ Icc a (rad (sp p))) :
    ∃ q, rad (sp q) = r ∧ (ofSlice g).Causal (shell a b) q p := by
  obtain ⟨z, hz, c⟩ := (s.reaches hp).1
  obtain ⟨q, hq, -, cqp⟩ :=
    World.Signal.intermediate_causal c rad_cont.continuousOn (hz.symm ▸ hr)
  exact ⟨q, hq, cqp⟩

open World World.Signal Graph

omit [TubeAPI] in
private lemma core_time (t : Setup g rim stop) (L : Sweep g rim a) (R : Sweep g b stop) :
    ∃ d > 0, ∀ ⦃x y z⦄, (ofSlice g).Causal (chamber univ) x z →
      (ofSlice g).Causal (chamber univ) z y →
      x 0 + d < z 0 → z 0 + d < y 0 → z ∈ shell a b := by
  obtain ⟨d, hd, dl⟩ := L.duration
  obtain ⟨e, he, dr⟩ := R.duration
  refine ⟨d + e, add_pos hd he, ?_⟩
  intro x y z c c' ht ht'
  constructor
  · by_contra! lt
    have cross := crossing (L.pos.trans L.lt) t.reg (fun p _ => L.setup.outer p)
    have bound := dl (c.restrict fun _ _ h =>
      ⟨h.left_mem.2.1, sub_nonpos.mp (cross.past_nonpos h (sub_nonpos.mpr lt.le))⟩)
    linarith only [bound, ht, he]
  · by_contra! gt
    have cross := crossing R.pos t.reg (fun p _ => R.setup.inner R.pos.ne' p)
    have bound := dr (c'.restrict fun _ h _ =>
      ⟨sub_nonneg.mp (cross.future_nonneg h (sub_nonneg.mpr gt.le)), h.right_mem.2.2⟩)
    linarith only [bound, ht', hd]

/-- Flash criterion. Longer paths spend their middle in the core `[a,b]`.
A continuous phase function `F` (differing by a bounded amount from time)
lets us synchronize signals to or from the core. -/
lemma flash_of_core (t : Setup g rim stop) (L : Sweep g rim a) (R : Sweep g b stop)
    (hab : a ≤ b)
    {low high l r : ℝ} (hl : l ∈ Icc low a) (hr : r ∈ Icc b high)
    {F : V 4 → ℝ} (cont : Continuous F) {B : ℝ} (hB : 0 < B)
    (close : ∀ p, |F p - p 0| ≤ B)
    (send : ∀ p q, rad (sp p) = l → q ∈ shell a b → F p = F q →
      (ofSlice g).Chron (chamber univ) p q)
    (deliver : ∀ p q, p ∈ shell a b → rad (sp q) = r → F p = F q →
      (ofSlice g).Chron (chamber univ) p q) :
    HasFlash g low high := by
  obtain ⟨d, hd, core⟩ := core_time t L R
  obtain ⟨u, hu, left⟩ := L.duration
  obtain ⟨v, hv, right⟩ := R.duration
  refine ⟨d + (u + v) + (B + B), by positivity, flash_iff.mpr ?_⟩
  intro p x y hp c hx hy
  have find (w : V 4) (h₁ : p 0 ≤ w 0 + v) (h₂ : w 0 ≤ p 0 + u) :
      ∃ z, F z = F w ∧ z ∈ shell a b ∧
        (ofSlice g).Causal (chamber univ) x z ∧ (ofSlice g).Causal (chamber univ) z y := by
    obtain ⟨lo, hi⟩ := abs_le.mp (close w)
    have tx : x 0 + d < F w - B := by linarith only [lo, h₁, hx, hu]
    have ty : F w + B + d < y 0 := by linarith only [hi, h₂, hy, hv]
    have between : F w ∈ Icc (F x) (F y) :=
      ⟨by linarith only [tx, hd, (abs_le.mp (close x)).2],
       by linarith only [ty, hd, (abs_le.mp (close y)).1]⟩
    obtain ⟨z, hz, xz, zy⟩ := intermediate_causal c cont.continuousOn between
    obtain ⟨zl, zh⟩ := abs_le.mp (close z)
    exact ⟨z, hz, core xz zy (by linarith only [hz, tx, zh])
      (by linarith only [hz, ty, zl]), xz, zy⟩
  have push := t.pushUp ordConnected_univ
  constructor
  · intro low_p
    have le := low_p.trans hl.1
    obtain ⟨w, hw, h⟩ := L.reach_future (p := p) ⟨hp.2.1, le.trans hl.2⟩ ⟨le, hl.2⟩
    have cw : (ofSlice g).Causal (chamber univ) p w :=
      h.mono fun _ m => ⟨trivial, m.1, (m.2.trans hab).trans R.lt.le⟩
    obtain ⟨z, hz, mz, -, zy⟩ := find w
      ((cw.temporal_le t.temporal).trans (le_add_of_nonneg_right hv.le)) (left h)
    exact push.right cw (push.left (send w z hw mz hz.symm) zy)
  · intro high_p
    have le := hr.2.trans high_p
    obtain ⟨w, hw, h⟩ := R.reach_past (p := p) ⟨hr.1.trans le, hp.2.2⟩ ⟨hr.1, le⟩
    have cw : (ofSlice g).Causal (chamber univ) w p :=
      h.mono fun _ m => ⟨trivial, L.lt.le.trans (hab.trans m.1), m.2⟩
    obtain ⟨z, hz, mz, xz, -⟩ := find w (right h)
      ((cw.temporal_le t.temporal).trans (le_add_of_nonneg_right hu.le))
    exact push.left (push.right xz (deliver z w mz hw hz)) cw

end Geometry

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
