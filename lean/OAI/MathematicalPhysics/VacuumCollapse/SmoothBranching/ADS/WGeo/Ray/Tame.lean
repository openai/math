module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Ray.Delay
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact

/-!
# Lipschitz controls for ray delay

A small calculus, used for uniformity of our second-order expansion even
around glancing despite only C² regularity of the metric. We work with
families, typically perturbations going to zero in jet norms. We have
a C¹ map of parameters (including a pencil parameter ε), with C¹
convergence. But we also have a Lipschitz bound on its derivative *from*
ε = 0, i.e. the difference between derivatives at two points, one with
ε = 0. This is preserved by smooth operations (and integration), and
for a term with an ε factor it is even automatic from C¹ convergence
of the remaining factor.

That applies to our flow, by Duhamel. We bootstrap the estimate through
the slope itself, and likewise get it on the reading.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Ray

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix

open Set Filter Matrix
open scoped Real ContDiff Topology Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

namespace Delay
open SmoothBranching.Extensions

variable {ι E F G : Type*} {l : Filter ι}
  [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G]
  {f : ι → E → F} {x : E} {s : Set E}

structure Cool (l : Filter ι) (s : Set E) (f : ι → E → F) (x : E) (b : F) : Prop where
  tendsto : Tendsto (Function.uncurry f) (l ×ˢ 𝓝 x) (𝓝 b)
  lip : ∃ C : ℝ, 0 < C ∧ ∀ᶠ z in l ×ˢ 𝓝 (x,x), z.2.1 ∈ s →
    ‖f z.1 z.2.1 - f z.1 z.2.2‖ ≤ C * ‖z.2.1-z.2.2‖

lemma pair_eventually {p : ι × E → Prop}
    (h : ∀ᶠ z in l ×ˢ 𝓝 x, p z) :
    ∀ᶠ z in l ×ˢ 𝓝 (x,x), p (z.1,z.2.1) ∧ p (z.1,z.2.2) :=
  ((tendsto_fst.prodMk tendsto_snd.fst_nhds).eventually h).and
    ((tendsto_fst.prodMk tendsto_snd.snd_nhds).eventually h)

lemma locally_ball {p : ι × E → Prop} (h : ∀ᶠ z in l ×ˢ 𝓝 x, p z) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ i in l, ∀ y ∈ _root_.Metric.ball x δ, p (i,y) := by
  obtain ⟨_,ha,_,hb,hab⟩ := mem_prod_iff.mp h
  obtain ⟨δ,hδ,hd⟩ := _root_.Metric.mem_nhds_iff.mp hb
  exact ⟨δ,hδ,eventually_of_mem ha fun i hi y hy => @hab (i,y) ⟨hi,hd hy⟩⟩

namespace Cool

variable {b : F}

lemma weaken (hf : Cool l s f x b) {s' : Set E} (hs : s' ⊆ s) :
    Cool l s' f x b :=
  let ⟨C,hc,h⟩ := hf.lip
  ⟨hf.tendsto, C, hc, h.mono fun _ hz hs' => hz (hs hs')⟩

lemma congr (hf : Cool l s f x b) {g : ι → E → F}
    (he : ∀ᶠ z in l ×ˢ 𝓝 x, f z.1 z.2 = g z.1 z.2) :
    Cool l s g x b := by
  obtain ⟨C,hc,h⟩ := hf.lip
  refine ⟨hf.tendsto.congr' he,C,hc,?_⟩
  filter_upwards [h,pair_eventually he] with z hz he
  rwa [← he.1,← he.2]

lemma andThen (hf : Cool l s f x b) {g : ι → F → G} {t : Set F} {c : G}
    (hg : Cool l t g b c) (ht : ∀ i, MapsTo (f i) s t) :
    Cool l s (fun i => g i ∘ f i) x c := by
  obtain ⟨C,hc,hC⟩ := hf.lip
  obtain ⟨D,hd,hD⟩ := hg.lip
  refine ⟨hg.tendsto.comp (tendsto_fst.prodMk hf.tendsto),D*C,mul_pos hd hc,?_⟩
  have hi := hf.tendsto
  have hu : Tendsto (fun z => (f z.1 z.2.1, f z.1 z.2.2))
      (l ×ˢ 𝓝 (x,x)) (𝓝 (b,b)) :=
    (hi.comp (tendsto_fst.prodMk tendsto_snd.fst_nhds)).prodMk_nhds
      (hi.comp (tendsto_fst.prodMk tendsto_snd.snd_nhds))
  filter_upwards [hC,(tendsto_fst.prodMk hu).eventually hD] with z hf hg hz
  rw [mul_assoc]
  exact (hg (ht _ hz)).trans (mul_le_mul_of_nonneg_left (hf hz) hd.le)

lemma pair (hf : Cool l s f x b) {g : ι → E → G} {c : G}
    (hg : Cool l s g x c) :
    Cool l s (fun i y => (f i y, g i y)) x (b,c) := by
  obtain ⟨C,hc,hC⟩ := hf.lip
  obtain ⟨D,_,hD⟩ := hg.lip
  refine ⟨hf.tendsto.prodMk_nhds hg.tendsto,max C D,hc.trans_le (le_max_left ..),?_⟩
  filter_upwards [hC,hD] with z hf hg hz
  exact max_le ((hf hz).trans (mul_le_mul_of_nonneg_right (le_max_left ..) (norm_nonneg _)))
    ((hg hz).trans (mul_le_mul_of_nonneg_right (le_max_right ..) (norm_nonneg _)))

end Cool

variable [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℝ G]
  {f₀ : E → F}

lemma cool (h : TendsCAt 1 l f f₀ x) : Cool l s f x (f₀ x) := by
  obtain ⟨C,hC⟩ := exists_gt (jnorm 1 f₀ x)
  have hc := lt_of_le_of_lt (jnorm_nonneg ..) hC
  obtain ⟨δ,hδ,hd⟩ := locally_ball (JetOK.eventual h hC)
  refine ⟨h.tendsto,C,hc,?_⟩
  have hv := _root_.Metric.ball_mem_nhds (x,x) hδ
  filter_upwards [tendsto_fst.eventually hd,tendsto_snd.eventually (eventually_mem_set.mpr hv)]
    with z hz hz' _
  rw [_root_.Metric.mem_ball, Prod.dist_eq, max_lt_iff] at hz'
  exact (convex_ball x δ).norm_image_sub_le_of_norm_fderiv_le
    (fun y hy => (hz y hy).1.differentiableAt_one)
    (fun y hy => (fderiv_le_jnorm le_rfl).trans (hz y hy).2) hz'.2 hz'.1

omit [NormedSpace ℝ E] in
lemma Cool.post {b : F} (hf : Cool l s f x b) {g : F → G} (hg : ContDiffAt ℝ 1 g b) :
    Cool l s (fun i => g ∘ f i) x (g b) :=
  hf.andThen (cool hg.tendsCAt) (fun _ => mapsTo_univ ..)

omit [NormedSpace ℝ E] in
lemma Cool.add {b : F} (hf : Cool l s f x b) {g : ι → E → F} {c : F}
    (hg : Cool l s g x c) :
    Cool l s (fun i y => f i y + g i y) x (b+c) :=
  without_expected_type (hf.pair hg).post (contDiffAt_fst.add contDiffAt_snd)

def push (u : E → F) (z : E × E) : F :=
  fderiv ℝ u z.1 z.2

structure Tame (l : Filter ι) (s : Set E) (f : ι → E → F) (f₀ : E → F) (x : E) : Prop where
  tends : TendsCAt 1 l f f₀ x
  tangent (v : E) :
    Cool l (Prod.fst ⁻¹' s) (fun i => push (f i)) (x,v) (push f₀ (x,v))

lemma tends_push {k m : ℕ∞ω} (h : TendsCAt m l f f₀ x) (hm : k+1 ≤ m) (v : E) :
    TendsCAt k l (fun i => push (f i)) (push f₀) (x,v) := by
  have hi := tendsCAt_id (l := l) (n := k) (x := (x,v))
  exact without_expected_type
    (hi.fst.andThen (h.fderiv_right hm)).clm_apply hi.snd

lemma tendsto_push (h : TendsCAt 1 l f f₀ x) (v : E) :
    Tendsto (fun z => push (f z.1) z.2) (l ×ˢ 𝓝 (x,v)) (𝓝 (push f₀ (x,v))) :=
  (tends_push h (k := 0) (by simp) v).tendsto

lemma tame (h : TendsCAt 2 l f f₀ x) : Tame l s f f₀ x :=
  ⟨h.of_le (by decide),fun v => cool (tends_push h le_rfl v)⟩

lemma tame_const (h : ContDiffAt ℝ 2 f₀ x) :
    Tame l s (fun _ => f₀) f₀ x := tame h.tendsCAt

lemma tame_id : Tame l s (fun _ => id) id x := tame_const contDiffAt_id

lemma Cool.tangent {g : ι → E × E → F} {b : F} (h : TendsCAt 1 l f f₀ x)
    {v : E} (hg : Cool l (Prod.fst ⁻¹' s) g (x,v) b)
    (he : ∀ᶠ z in l ×ˢ 𝓝 (x,v), g z.1 z.2 = push (f z.1) z.2) :
    Cool l (Prod.fst ⁻¹' s) (fun i => push (f i)) (x,v) (push f₀ (x,v)) :=
  ⟨tendsto_push h v,(hg.congr (g := fun i => push (f i)) he).lip⟩

lemma ev_d (h : TendsCAt 1 l f f₀ x) :
    ∀ᶠ z in l ×ˢ 𝓝 x, DifferentiableAt ℝ (f z.1) z.2 :=
  (h.eventually_contDiffAt le_rfl (by decide)).mono
    fun _ hz => hz.differentiableAt_one

omit [NormedSpace ℝ E] in
lemma ev_fst {p : ι × E → Prop} (h : ∀ᶠ z in l ×ˢ 𝓝 x, p z) (v : E) :
    ∀ᶠ z in l ×ˢ 𝓝 (x,v), p (z.1,z.2.1) :=
  (tendsto_fst.prodMk tendsto_snd.fst_nhds).eventually h

namespace Tame

lemma weaken (hf : Tame l s f f₀ x) {s' : Set E} (hs : s' ⊆ s) :
    Tame l s' f f₀ x :=
  ⟨hf.tends, fun v => (hf.tangent v).weaken (preimage_mono hs)⟩

lemma pair (hf : Tame l s f f₀ x) {g : ι → E → G} {g₀ : E → G} (hg : Tame l s g g₀ x) :
    Tame l s (fun i y => (f i y,g i y)) (fun y => (f₀ y,g₀ y)) x := by
  have ht := hf.tends.prodMk hg.tends
  refine ⟨ht,fun v => Cool.tangent ht ((hf.tangent v).pair (hg.tangent v)) ?_⟩
  filter_upwards [ev_fst ((ev_d hf.tends).and (ev_d hg.tends)) v] with z hz
  exact ((HasTan.of_diff hz.1).prod (.of_diff hz.2)).eq.symm

lemma andThen (hf : Tame l s f f₀ x)
    {g : ι → F → G} {g₀ : F → G} {t : Set F} (hg : Tame l t g g₀ (f₀ x))
    (ht : ∀ i, MapsTo (f i) s t) :
    Tame l s (fun i => g i ∘ f i) (g₀ ∘ f₀) x := by
  have hu := hf.tends.andThen hg.tends
  refine ⟨hu,fun v => ?_⟩
  have hc := cool (s := Prod.fst ⁻¹' s)
    ((tendsCAt_id (x := (x,v))).fst.andThen hf.tends)
  have hb := (hc.pair (hf.tangent v)).andThen (hg.tangent _)
    (fun i _ hz => ht i hz)
  apply Cool.tangent hu hb
  have he := (ev_d hf.tends).and
    ((tendsto_fst.prodMk hf.tends.tendsto).eventually (ev_d hg.tends))
  filter_upwards [ev_fst he v] with z hz
  exact ((HasTan.of_diff hz.1).comp (.of_diff hz.2)).eq.symm

lemma thenAll (hf : Tame l s f f₀ x)
    {g : ι → F → G} {g₀ : F → G} (hg : Tame l univ g g₀ (f₀ x)) :
    Tame l s (fun i => g i ∘ f i) (g₀ ∘ f₀) x :=
  hf.andThen hg (fun _ => mapsTo_univ ..)

lemma post (hf : Tame l s f f₀ x) {g : F → G}
    (hg : ContDiffAt ℝ 2 g (f₀ x)) :
    Tame l s (fun i => g ∘ f i) (g ∘ f₀) x :=
  hf.thenAll (tame_const hg)

lemma add (hf : Tame l s f f₀ x)
    {g : ι → E → F} {g₀ : E → F} (hg : Tame l s g g₀ x) :
    Tame l s (fun i y => f i y + g i y) (fun y => f₀ y + g₀ y) x :=
  without_expected_type (hf.pair hg).post (contDiffAt_fst.add contDiffAt_snd)

lemma smul {a : ι → E → ℝ} {a₀ : E → ℝ}
    (ha : Tame l s a a₀ x) (hf : Tame l s f f₀ x) :
    Tame l s (fun i y => a i y • f i y) (fun y => a₀ y • f₀ y) x :=
  without_expected_type (ha.pair hf).post (contDiffAt_fst.smul contDiffAt_snd)

lemma congr (hf : Tame l s f f₀ x)
    {g : ι → E → F} {g₀ : E → F} (he : ∀ᶠ z in l ×ˢ 𝓝 x, f z.1 z.2 = g z.1 z.2)
    (he₀ : f₀ =ᶠ[𝓝 x] g₀) :
    Tame l s g g₀ x := by
  have ht := hf.tends.congr he he₀
  obtain ⟨δ,hδ,hd⟩ := locally_ball he
  have he' : ∀ᶠ z in l ×ˢ 𝓝 x, f z.1 =ᶠ[𝓝 z.2] g z.1 := by
    filter_upwards [tendsto_fst.eventually hd, tendsto_snd.eventually
      (eventually_mem_set.mpr (_root_.Metric.ball_mem_nhds x hδ))] with z hd hz
    exact eventually_of_mem (_root_.Metric.isOpen_ball.mem_nhds hz) (fun y hy => hd y hy)
  refine ⟨ht,fun v => Cool.tangent ht (hf.tangent v) ?_⟩
  filter_upwards [ev_fst he' v] with z hz
  rw [push,push,hz.fderiv_eq]

end Tame

/-! ## A vanishing factor -/

omit [NormedSpace ℝ E] in
lemma Cool.smul_weak {a : ι → E → ℝ} {b : ℝ} {c : F}
    (ha : Cool l s a x b)
    (hf : Tendsto (Function.uncurry f) (l ×ˢ 𝓝 x) (𝓝 c))
    (hz : ∀ i, ∀ y ∈ s, a i y = 0) :
    Cool l s (fun i y => a i y • f i y) x (b • c) := by
  obtain ⟨D,hd⟩ := exists_gt ‖c‖
  obtain ⟨C,hc,hC⟩ := ha.lip
  refine ⟨ha.tendsto.smul hf,C*D,mul_pos hc ((norm_nonneg _).trans_lt hd),?_⟩
  filter_upwards [hC,pair_eventually (hf.norm.eventually (gt_mem_nhds hd))] with z hc' hd' hs
  rw [hz _ _ hs,zero_smul,zero_sub,norm_neg,norm_smul,mul_right_comm C]
  exact mul_le_mul (by simpa only [hz _ _ hs,zero_sub,norm_neg] using hc' hs) hd'.2.le
    (norm_nonneg _) (mul_nonneg hc.le (norm_nonneg _))

lemma Tame.smul_vanish {a : ι → E → ℝ} {a₀ : E → ℝ}
    (ha : Tame l s a a₀ x) (hf : TendsCAt 1 l f f₀ x)
    (hz : ∀ i, ∀ y ∈ s, a i y = 0) :
    Tame l s (fun i y => a i y • f i y) (fun y => a₀ y • f₀ y) x := by
  have ht := ha.tends.smul hf
  refine ⟨ht,fun v => ?_⟩
  have hi := tendsCAt_id (l := l) (n := 1) (x := (x,v))
  have hc := ((ha.tangent v).pair (cool (hi.fst.andThen hf))).post
    (contDiffAt_fst.smul contDiffAt_snd)
  have hd := (cool (s := Prod.fst ⁻¹' s) (hi.fst.andThen ha.tends)).smul_weak
    (f := fun i => push (f i)) (tendsto_push hf v) (fun _ _ hw => hz _ _ hw)
  refine Cool.tangent ht (hc.add hd) ?_
  filter_upwards [ev_fst ((ev_d ha.tends).and (ev_d hf)) v] with z hz'
  exact ((HasTan.of_diff hz'.1).smul (.of_diff hz'.2)).eq.symm

/-! ## Integration -/

section

open MeasureTheory
open scoped unitInterval
variable [CompleteSpace F]

def average (g : E × ℝ → F) (y : E) : F :=
  ∫ t in (0 : ℝ)..1, g (y,t)

lemma push_avg {g : E × ℝ → F} (v : E)
    (h : ∀ t ∈ I, ContDiffAt ℝ 1 g (x,t)) :
    push (average g) (x,v) = ∫ t in (0 : ℝ)..1, push g ((x,t),(v,0)) := by
  have hi (t) (ht : t ∈ uIcc (0 : ℝ) 1) := h t (by rwa [uIcc_of_le zero_le_one] at ht)
  have hd : ContDiffAt ℝ 1 (average g) x :=
    without_expected_type cd_integral (by simp) contDiffAt_const contDiffAt_const hi
  let y (r : ℝ) := x + r • v
  have hy : HasDerivAt y v 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x
  have e : y 0 = x := by simp [y]
  let G (z : ℝ × ℝ) := sl g ((x,z.2),(v,0),z.1)
  have hG : ContinuousAt (average G) 0 := by
    apply ContDiffAt.continuousAt (𝕜 := ℝ) (n := 0)
    refine cd_integral (g := G) (by simp) contDiffAt_const contDiffAt_const (fun t ht => ?_)
    have hs := cd_sl (k := 0) (by simp) (by simpa using hi t ht : ContDiffAt ℝ (0+1) g (x,t))
      (v,0)
    exact hs.comp (f := fun z => ((x,z.2),(v,0),z.1)) (0,t)
      ((contDiffAt_const.prodMk contDiffAt_snd).prodMk
        (contDiffAt_const.prodMk contDiffAt_fst))
  have ha : ∀ᶠ u in 𝓝 x, IntervalIntegrable (fun t => g (u,t)) volume 0 1 := by
    have hc : ∀ᶠ u in 𝓝 x, ∀ t ∈ uIcc (0 : ℝ) 1, ContDiffAt ℝ 1 g (u,t) :=
      isCompact_uIcc.eventually_all fun t ht =>
        (tendsto_fst.prodMk_nhds tendsto_snd).eventually ((hi t ht).eventually (by decide))
    exact hc.mono fun u hu => ContinuousOn.intervalIntegrable (fun t ht =>
      ((hu t ht).continuousAt.comp (f := fun t => (u,t))
        (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt)
  have ht : HasDerivAt (average g ∘ y) (average G 0) 0 := by
    refine slope_deriv (y := average g x) hG ?_
    filter_upwards [hy.continuousAt.eventually (e.symm ▸ ha)] with r hr
    rw [Function.comp_apply, ← sub_eq_iff_eq_add', average, average, average,
      ← intervalIntegral.integral_sub hr ha.self_of_nhds,
      ← intervalIntegral.integral_smul]
    simp only [G, smul_sl, Prod.smul_mk, smul_zero, Prod.mk_add_mk, add_zero]
    rfl
  rw [← e] at hd
  have he := (hd.differentiableAt_one.hasFDerivAt.comp_hasDerivAt 0 hy).unique ht
  rw [e] at he
  simp only [G,average,sl_self] at he
  exact he

omit [NormedSpace ℝ E] [NormedSpace ℝ F] [CompleteSpace F] in
lemma Cool.top {b : F} (hf : Cool l s f x b) :
    ∀ᶠ z in atTop ×ˢ l ×ˢ 𝓝 (x,x), z.2.2.1 ∈ s →
      ‖f z.2.1 z.2.2.1 - f z.2.1 z.2.2.2‖ ≤ z.1 * ‖z.2.2.1-z.2.2.2‖ := by
  obtain ⟨C,_,hC⟩ := hf.lip
  filter_upwards [tendsto_fst.eventually (eventually_ge_atTop C),
    tendsto_snd.eventually hC] with z hc hz hs
  exact (hz hs).trans (mul_le_mul_of_nonneg_right hc (norm_nonneg _))

omit [NormedSpace ℝ E] [NormedSpace ℝ F] [CompleteSpace F] in
lemma cool_fiber {g : ι → E × ℝ → F} {b : ℝ → F}
    (h : ∀ t ∈ I, Cool l (Prod.fst ⁻¹' s) g (x,t) (b t)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ z in l ×ˢ 𝓝 (x,x), ∀ t ∈ I, z.2.1 ∈ s →
      ‖g z.1 (z.2.1,t) - g z.1 (z.2.2,t)‖ ≤ C * ‖z.2.1-z.2.2‖ := by
  have he : ∀ᶠ p in atTop ×ˢ l ×ˢ 𝓝 (x,x), ∀ t ∈ I, p.2.2.1 ∈ s →
      ‖g p.2.1 (p.2.2.1,t) - g p.2.1 (p.2.2.2,t)‖ ≤ p.1 * ‖p.2.2.1-p.2.2.2‖ := by
    refine isCompact_Icc.eventually_all (fun t ht => ?_)
    have hi := tendsto_id (x := (atTop (α := ℝ) ×ˢ l ×ˢ 𝓝 (x,x)) ×ˢ 𝓝 t)
    have hp := hi.fst
    have hv := hp.snd.snd
    have hu := hp.fst.prodMk (hp.snd.fst.prodMk
      ((hv.fst_nhds.prodMk_nhds hi.snd).prodMk_nhds (hv.snd_nhds.prodMk_nhds hi.snd)))
    simpa only [id_eq, mem_preimage, Prod.mk_sub_mk, sub_self,
      Prod.norm_mk, norm_zero, max_eq_left (norm_nonneg _)] using hu.eventually (h t ht).top
  exact ((eventually_gt_atTop (0:ℝ)).and he.curry).exists

lemma tame_average {g : ι → E × ℝ → F} {g₀ : E × ℝ → F}
    (h : ∀ t ∈ I, Tame l (Prod.fst ⁻¹' s) g g₀ (x,t)) :
    Tame l s (fun i => average (g i)) (average g₀) x := by
  have ht := tends_unitIntegral (by simp) (fun t hs => (h t hs).tends)
  refine ⟨ht,fun v => ⟨tendsto_push ht v,?_⟩⟩
  let liftV (z : (E × E) × ℝ) := ((z.1.1,z.2),(z.1.2,(0 : ℝ)))
  let a (i : ι) := push (g i) ∘ liftV
  let a₀ := push g₀ ∘ liftV
  let S : Set ((E × E) × ℝ) := Prod.fst ⁻¹' (Prod.fst ⁻¹' s)
  have hc : ContDiff ℝ 1 liftV :=
    (contDiff_fst.fst.prodMk contDiff_snd).prodMk (contDiff_fst.snd.prodMk contDiff_const)
  have ha (t : ℝ) (ht : t ∈ I) : Cool l S a ((x,v),t) (a₀ ((x,v),t)) :=
    (cool hc.contDiffAt.tendsCAt).andThen ((h t ht).tangent (v,0)) (fun _ _ hz => hz)
  obtain ⟨C,hC,hb⟩ := cool_fiber ha
  have hd : ∀ᶠ z in l ×ˢ 𝓝 (x,v), (push (average (g z.1)) z.2 =
        ∫ t in (0 : ℝ)..1, a z.1 (z.2,t)) ∧
      IntervalIntegrable (fun t => a z.1 (z.2,t)) volume 0 1 := by
    have he : ∀ᶠ z in l ×ˢ 𝓝 (x,v), ∀ t ∈ I, ContDiffAt ℝ 1 (g z.1) (z.2.1,t) :=
      isCompact_Icc.eventually_all fun t ht =>
        let hi := tendsto_id (x := (l ×ˢ 𝓝 (x,v)) ×ˢ 𝓝 t)
        without_expected_type (hi.fst.fst.prodMk (hi.fst.snd.fst_nhds.prodMk_nhds hi.snd)).eventually
          ((h t ht).tends.eventually_contDiffAt le_rfl (by decide))
    filter_upwards [he] with z hz
    refine ⟨push_avg z.2.2 hz, ContinuousOn.intervalIntegrable (fun t ht => ?_)⟩
    rw [uIcc_of_le zero_le_one] at ht
    exact without_expected_type ((((hz t ht).continuousAt_fderiv one_ne_zero).comp
      (f := fun t => (z.2.1,t)) (continuousAt_const.prodMk continuousAt_id)).clm_apply
        (continuousAt_const (y := (z.2.2,(0 : ℝ))))).continuousWithinAt
  refine ⟨C,hC,?_⟩
  filter_upwards [hb,pair_eventually hd] with z hb hd hs
  rw [hd.1.1,hd.2.1, ← intervalIntegral.integral_sub hd.1.2 hd.2.2]
  have he := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := 0) (b := 1) (fun t ht => hb t (by
      rw [uIoc_of_le zero_le_one] at ht; exact ⟨ht.1.le,ht.2⟩) hs)
  simpa only [sub_zero, abs_one,mul_one] using he

lemma tame_integral {g : ι → E × ℝ → F} {g₀ : E × ℝ → F} {a b : E → ℝ}
    (ha : ContDiffAt ℝ 2 a x) (hb : ContDiffAt ℝ 2 b x)
    (h : ∀ t, Tame l (Prod.fst ⁻¹' s) g g₀ (x,t)) :
    Tame l s (fun i y => ∫ t in a y..b y, g i (y,t))
      (fun y => ∫ t in a y..b y, g₀ (y,t)) x := by
  let K (z : E × ℝ) := (z.1, a z.1 + (b z.1-a z.1) * z.2)
  have hk (t : ℝ) : ContDiffAt ℝ 2 K (x,t) :=
    contDiffAt_fst.prodMk ((ha.comp (x,t) contDiffAt_fst).add (without_expected_type
      ((hb.sub ha).comp (x,t) contDiffAt_fst).mul contDiffAt_snd))
  refine ((tame_const (hb.sub ha)).smul (tame_average (fun t _ =>
    (tame_const (hk t)).andThen (h _) (fun _ _ hz => hz)))).congr ?_ ?_
  · exact Eventually.of_forall fun z => (rescale_integral (fun t => g z.1 (z.2,t)) _ _).symm
  · exact Eventually.of_forall fun y => (rescale_integral (fun t => g₀ (y,t)) _ _).symm

end

/-! ## Two piece inputs -/

def lipOn (s : Set E) (f : E → F) (C : ℝ) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, ‖f x - f y‖ ≤ C * ‖x-y‖

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
lemma lip_mono {k : E → F} {C D : ℝ} (h : lipOn s k C)
    {s' : Set E} (hs : s' ⊆ s) (hle : C ≤ D) :
    lipOn s' k D :=
  fun _ hx _ hy => (h _ (hs hx) _ (hs hy)).trans (mul_le_mul_of_nonneg_right hle (norm_nonneg _))

omit [NormedSpace ℝ F] in
lemma lip_choice {u g h : E → F} {C : ℝ} (hc : 0 ≤ C) (hs : Convex ℝ s)
    (hu : ContinuousOn u s) (hg : lipOn s g C) (hh : lipOn s h C)
    (he : ∀ x ∈ s, u x = g x ∨ u x = h x) :
    lipOn s u (2*C) := by
  intro x hx y hy
  rw [← dist_eq_norm, ← dist_eq_norm,mul_assoc]
  let D := dist (u x) (u y)
  have hK := convex_segment x y (𝕜 := ℝ)
  have ht := hK.isPreconnected.intermediate_value (left_mem_segment ..)
    (right_mem_segment ..)
    (f := fun p => dist (u x) (u p))
    (fun _ hp => tendsto_const_nhds.dist ((hu.mono (hs.segment_subset hx hy)) _ hp))
    (show D/2 ∈ Icc (dist (u x) (u x)) (dist (u x) (u y)) from
      ⟨by rw [dist_self]; exact div_nonneg dist_nonneg (by norm_num), half_le_self dist_nonneg⟩)
  obtain ⟨z,hz,hD⟩ := ht
  change dist (u x) (u z) = D/2 at hD
  let share (p q : E) := ((u p = g p) ∧ (u q = g q)) ∨ ((u p = h p) ∧ (u q = h q))
  have bound {p q : E} (hp : p ∈ s) (hq : q ∈ s) (hd : dist p q ≤ dist x y)
      (lo : D/2 ≤ dist (u p) (u q)) (h : share p q) : D ≤ 2 * (C * dist x y) := by
    rw [← div_le_iff₀' (by norm_num : (0:ℝ)<2)]
    refine lo.trans (le_trans ?_ (mul_le_mul_of_nonneg_left hd hc))
    rw [dist_eq_norm, dist_eq_norm]
    rcases h with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · rw [h₁,h₂]; exact hg p hp q hq
    · rw [h₁,h₂]; exact hh p hp q hq
  have hz' := hs.segment_subset hx hy hz
  have pigeon : share x y ∨ share x z ∨ share z y := by
    rcases he x hx with ex | ex <;> rcases he y hy with ey | ey
    · exact .inl (.inl ⟨ex,ey⟩)
    · right
      exact (he z hz').imp (fun ez => .inl ⟨ex,ez⟩) (fun ez => .inr ⟨ez,ey⟩)
    · right
      exact (he z hz').symm.imp (fun ez => .inr ⟨ex,ez⟩) (fun ez => .inl ⟨ez,ey⟩)
    · exact .inl (.inr ⟨ex,ey⟩)
  rcases pigeon with h | h | h
  · exact bound hx hy le_rfl (half_le_self dist_nonneg) h
  · exact bound hx hz' ((dist_comm x z).trans_le (segment_subset_closedBall_left x y hz))
      hD.ge h
  · refine bound hz' hy (segment_subset_closedBall_right x y hz) ?_ h
    have h : D ≤ _ := dist_triangle (u x) (u z) (u y)
    rw [hD] at h
    linarith only [h]

open _root_.Metric

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
lemma Cool.ball_lip {b : F} (hf : Cool l univ f x b) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ᶠ i in l, lipOn (ball x δ) (f i) C := by
  obtain ⟨C,hc,hC⟩ := hf.lip
  obtain ⟨δ,hδ,hd⟩ := locally_ball hC
  exact ⟨δ,C,hδ,hc,hd.mono fun i hi y hy z hz => hi (y,z)
    (by rw [mem_ball,Prod.dist_eq,max_lt_iff]; exact ⟨hy,hz⟩) trivial⟩

omit [NormedSpace ℝ F] in
lemma Cool.choice {b c d : F} {g h : ι → E → F}
    (ht : Tendsto (Function.uncurry f) (l ×ˢ 𝓝 x) (𝓝 b))
    (hg : Cool l univ g x c) (hh : Cool l univ h x d)
    (he : ∀ᶠ z in l ×ˢ 𝓝 x, ContinuousAt (f z.1) z.2 ∧
      (f z.1 z.2 = g z.1 z.2 ∨ f z.1 z.2 = h z.1 z.2)) :
    Cool l univ f x b := by
  obtain ⟨r,C,hr,hc,hC⟩ := hg.ball_lip
  obtain ⟨s,D,hs,_,hD⟩ := hh.ball_lip
  obtain ⟨u,hu,he⟩ := locally_ball he
  let δ := min u (min r s)
  have hδ : 0 < δ := lt_min hu (lt_min hr hs)
  have hl : 0 < max C D := hc.trans_le (le_max_left ..)
  refine ⟨ht,2*max C D,mul_pos (by norm_num) hl,?_⟩
  filter_upwards [tendsto_fst.eventually hC, tendsto_fst.eventually hD,
    tendsto_fst.eventually he,
    tendsto_snd.eventually (eventually_mem_set.mpr (ball_mem_nhds (x,x) hδ))]
    with z hg hh he hz _
  have hr : δ ≤ r := (min_le_right ..).trans (min_le_left ..)
  have hs : δ ≤ s := (min_le_right ..).trans (min_le_right ..)
  have hu : ball x δ ⊆ ball x u := ball_subset_ball (min_le_left ..)
  rw [mem_ball,Prod.dist_eq, max_lt_iff] at hz
  exact lip_choice hl.le (convex_ball x δ)
    (fun y hy => (he y (hu hy)).1.continuousWithinAt)
    (lip_mono hg (ball_subset_ball hr) (le_max_left ..))
    (lip_mono hh (ball_subset_ball hs) (le_max_right ..))
    (fun y hy => (he y (hu hy)).2) _ hz.1 _ hz.2

lemma jet_choice {u g h : E → F} (hf : ContDiffAt ℝ 1 u x)
    (hg : ContDiffAt ℝ 1 g x) (hh : ContDiffAt ℝ 1 h x)
    (he : ∀ᶠ y in 𝓝 x, u y = g y ∨ u y = h y) :
    (u x = g x ∧ fderiv ℝ u x = fderiv ℝ g x) ∨ (u x = h x ∧ fderiv ℝ u x = fderiv ℝ h x) := by
  have H {k : E → F} (hk : ContDiffAt ℝ 1 k x) (hq : ∃ᶠ y in 𝓝 x, u =ᶠ[𝓝 y] k) :
      u x = k x ∧ fderiv ℝ u x = fderiv ℝ k x :=
    ⟨tendsto_nhds_unique_of_frequently_eq hf.continuousAt hk.continuousAt
      (hq.mono fun _ hy => hy.self_of_nhds),
     tendsto_nhds_unique_of_frequently_eq (hf.continuousAt_fderiv one_ne_zero)
      (hk.continuousAt_fderiv one_ne_zero) (hq.mono fun _ hy => hy.fderiv_eq)⟩
  exact (frequently_choice (k := 1) hf hg he).imp (H hg) (H hh)

lemma tame_choice {g h : ι → E → F} {g₀ h₀ : E → F}
    (hf : TendsCAt 1 l f f₀ x)
    (hg : Tame l univ g g₀ x) (hh : Tame l univ h h₀ x)
    (he : ∀ᶠ z in l ×ˢ 𝓝 x, ∀ᶠ y in 𝓝 z.2, f z.1 y = g z.1 y ∨ f z.1 y = h z.1 y) :
    Tame l univ f f₀ x := by
  refine ⟨hf,fun v => Cool.choice (tendsto_push hf v) (hg.tangent v) (hh.tangent v) ?_⟩
  filter_upwards [ev_fst (hf.eventually_contDiffAt le_rfl (by decide)) v,
    ev_fst (hg.tends.eventually_contDiffAt le_rfl (by decide)) v,
    ev_fst (hh.tends.eventually_contDiffAt le_rfl (by decide)) v,
    ev_fst he v] with z hf hg hh he
  constructor
  · exact without_expected_type
      ((hf.continuousAt_fderiv one_ne_zero).comp_of_eq continuousAt_fst rfl).clm_apply
        continuousAt_snd
  · exact (jet_choice hf hg hh he).imp (fun H => by rw [push,push,H.2])
      (fun H => by rw [push,push,H.2])

/-! ## The filter

Take the filter on data (two pencil and two test coefficients with
piecewise smooth covers) corresponding to letting the bound on piecewise
third jets go to zero. This is enough for quantitative estimates thanks
to scaling. We show uniform Lipschitz bounds from the slice ε = 0.
-/

namespace Quant

abbrev Place := ℝ × V 4

structure DyeLot where
  m : Metric
  side : Sense → Metric

structure OK (d : DyeLot) (r : ℝ) : Prop where
  coeff : Coeff d.m
  smooth (s : Sense) : (d.side s).Smooth
  thinSide (s : Sense) : Thin 3 (d.side s) r
  either (p : ESU) : d.m p = d.side .pos p ∨ d.m p = d.side .neg p

lemma exists_lot {m : Metric} {r : ℝ} (h : Coated m r) :
    ∃ d : DyeLot, d.m = m ∧ OK d r := by
  choose g hg hb he using h.cover
  refine ⟨⟨m,g⟩,rfl,h.toCoeff,hg,fun s y hy hy' => ?_,fun p => ?_⟩
  · have hn := rad_pos_iff.mp (lt_of_lt_of_le (by norm_num) hy)
    exact ⟨((hg s).cd y hn).of_le (by decide),hb s y hy hy'⟩
  · rcases le_total 0 (ESU.z p) with hz | hz
    · exact .inl (he _ p (by simpa only [Sense.val,one_mul]))
    · exact .inr (he _ p (by simpa only [Sense.val,neg_one_mul,neg_nonneg]))

namespace OK

variable {d : DyeLot} {r : ℝ} (h : OK d r)
include h

lemma mono {s : ℝ} (hrs : r ≤ s) : OK d s :=
  ⟨h.coeff,h.smooth,fun t => (h.thinSide t).mono hrs,h.either⟩

lemma thin : Thin 2 d.m r := by
  intro y hy hy'
  have hn := rad_pos_iff.mp (lt_of_lt_of_le (by norm_num) hy)
  have hj (s : Sense) : JetOK 2 (lift (d.side s)) y r :=
    let ha := h.thinSide s y hy hy'
    ⟨ha.cd.of_le (by decide), (jnorm_mono (by decide : 2 ≤ 3)).trans ha.le⟩
  exact JetOK.choice (h.coeff.cd y hn) (hj .pos) (hj .neg)
    (Eventually.of_forall fun z => h.either _)

lemma data_either (y : Place) (hy : y.2 ≠ 0) :
    data d.m y = data (d.side .pos) y ∨ data d.m y = data (d.side .neg) y := by
  have hd (s : Sense) : ContDiffAt ℝ 1 (lift (d.side s)) y :=
    ((h.smooth s).cd y hy).of_le (by decide)
  exact (jet_choice ((h.coeff.cd y hy).of_le (by decide)) (hd .pos) (hd .neg)
    (Eventually.of_forall fun z => h.either _)).imp (fun he => Prod.ext he.1 he.2)
      (fun he => Prod.ext he.1 he.2)

end OK

structure Batch where
  I : DyeLot
  II : DyeLot
  test : DyeLot
  nextTest : DyeLot

abbrev Batch.first (i : Batch) := i.I.m
abbrev Batch.h (i : Batch) := i.II.m
abbrev Batch.j (i : Batch) := i.test.m
abbrev Batch.k (i : Batch) := i.nextTest.m

structure Fine (δ : ℝ) (i : Batch) : Prop where
  I : OK i.I δ
  II : OK i.II δ
  test : OK i.test δ
  nextTest : OK i.nextTest δ

lemma fine_mono : Monotone Fine :=
  fun _ _ h _ d => ⟨d.I.mono h,d.II.mono h,d.test.mono h,d.nextTest.mono h⟩

def limit : Filter Batch := fine Fine fine_mono

lemma limit_fine {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ i in limit, Fine δ i :=
  fine_eventually fine_mono hδ

def Component (d : Batch → DyeLot) : Prop :=
  ∀ {δ i}, Fine δ i → OK (d i) δ

lemma first : Component Batch.I := fun h => h.I
lemma secondLot : Component Batch.II := fun h => h.II
lemma test : Component Batch.test := fun h => h.test
lemma nextTest : Component Batch.nextTest := fun h => h.nextTest

lemma tends_data {u : Batch → Metric} {k : ℕ∞ω} {y : Place}
    (h : TendsCAt (k+1) limit (fun i => lift (u i)) (lift (0 : Metric)) y) :
    TendsCAt k limit (fun i => data (u i)) (data 0) y :=
  without_expected_type (h.of_le le_self_add).prodMk (h.fderiv_right le_rfl)

lemma near_phase (y : Place) (hy : rad y.2 = 1) :
    ∀ᶠ z : Place in 𝓝 y, z.2 ≠ 0 :=
  continuousAt_snd.eventually (eventually_ne_nhds
    (rad_eq_zero.not.mp (ne_of_eq_of_ne hy one_ne_zero)))

namespace Component

variable {d : Batch → DyeLot} (h : Component d) {y : Place} (hy : rad y.2 = 1)
include h hy

lemma tends :
    TendsCAt 2 limit (fun i => lift (d i).m) (lift (0 : Metric)) y :=
  without_expected_type Thin.tends (u := fun i => (d i).m) (k := 2)
    (fun _ hr => (limit_fine hr).mono fun _ hi => (h hi).thin) hy

lemma tends_side (s : Sense) :
    TendsCAt 3 limit (fun i => lift ((d i).side s)) (lift (0 : Metric)) y :=
  without_expected_type Thin.tends (u := fun i => (d i).side s) (k := 3)
    (fun _ hr => (limit_fine hr).mono fun _ hi => (h hi).thinSide s) hy

lemma tame_data : Tame limit univ (fun i => data (d i).m) (data 0) y := by
  refine tame_choice (tends_data (h.tends hy))
    (tame (tends_data (h.tends_side hy .pos))) (tame (tends_data (h.tends_side hy .neg))) ?_
  filter_upwards [tendsto_fst.eventually (limit_fine zero_lt_one),
    tendsto_snd.eventually (near_phase y hy).eventually_nhds] with z hi he
  exact he.mono fun w hw => (h hi).data_either w hw

end Component

def dy (i : Batch) := dye i.first i.h

def plain := dye 0 0

lemma pencil00 (ε : ℝ) : pencil 0 0 ε = empty := by
  rw [affine,smul_zero,add_zero]

lemma eventual_good :
    ∀ᶠ z in limit ×ˢ 𝓝 (0 : ℝ), Good (pencil z.1.first z.1.h z.2) := by
  obtain ⟨r,hr,hg⟩ := near_empty_good
  have hc : ContinuousAt (fun ε : ℝ => |ε| * 1 + |ε^2| * 1) 0 :=
    (continuousAt_id.abs.mul continuousAt_const).add
      ((continuousAt_id.pow 2).abs.mul continuousAt_const)
  have he := hc.eventually (gt_mem_nhds (a := r) (by simpa [sq]))
  filter_upwards [tendsto_fst.eventually (limit_fine zero_lt_one),
    tendsto_snd.eventually he] with z hz hε
  refine hg _ (hz.I.coeff.pencil_regular hz.II.coeff.toRegular z.2) fun p => ?_
  rw [pencil, add_assoc, add_sub_cancel_left]
  refine (norm_add_le ..).trans_lt (lt_of_le_of_lt ?_ hε)
  rw [norm_smul, norm_smul]
  exact add_le_add (mul_le_mul_of_nonneg_left (hz.I.thin.norm p) (norm_nonneg _))
    (mul_le_mul_of_nonneg_left (hz.II.thin.norm p) (norm_nonneg _))

theorem tends : Dye.Tends 1 limit dy plain 0 where
  pos := le_rfl
  order := by simp
  small := rfl
  step := tendsCAt_id
  dir y hy := by
    have hi := tendsCAt_id (l := limit) (n := 2) (x := ((0 : ℝ),y))
    have hm := hi.snd.andThen (first.tends hy)
    exact without_expected_type hm.add (hi.fst.smul (hi.snd.andThen (secondLot.tends hy)))
  good := by
    simp only [dy,dye_metric]
    exact eventual_good
  good₀ := .of_forall (fun ε => by rw [plain,dye_metric,pencil00]; exact empty_good)

lemma data_dye {m n : Metric} (hm : Coeff m) (hn : Coeff n) (ε : ℝ)
    {y : Place} (hy : y.2 ≠ 0) :
    data (dye m n ε).dir y = data m y + ε • data n y := by
  refine Prod.ext rfl ?_
  change fderiv ℝ (lift m + ε • lift n) y = fderiv ℝ (lift m) y + ε • fderiv ℝ (lift n) y
  have ha := (hm.cd y hy).differentiableAt (by decide)
  have hb := (hn.cd y hy).differentiableAt (by decide)
  rw [fderiv_add ha (hb.const_smul _), fderiv_const_smul hb]

lemma tame_dye {y : Place} (hy : rad y.2 = 1) :
    Tame limit univ (fun i z => data (dy i z.1).dir z.2)
      (fun z => data (plain z.1).dir z.2) (0,y) := by
  have ha := tame_const (l := limit) (s := univ) (x := ((0 : ℝ),y)) contDiffAt_fst
  have hb := tame_const (l := limit) (s := univ) (x := ((0 : ℝ),y)) contDiffAt_snd
  have he : ∀ᶠ z in 𝓝 ((0 : ℝ),y), z.2.2 ≠ 0 :=
    without_expected_type (continuousAt_snd (p := ((0 : ℝ), y))).eventually (near_phase y hy)
  refine ((hb.thenAll (first.tame_data hy)).add
    (ha.smul (hb.thenAll (secondLot.tame_data hy)))).congr ?_ ?_
  · filter_upwards [tendsto_fst.eventually (limit_fine zero_lt_one),
      tendsto_snd.eventually he] with z hi he
    exact (data_dye hi.I.coeff hi.II.coeff z.2.1 he).symm
  · exact he.mono fun z he => (data_dye .zero .zero z.1 he).symm

end Quant

lemma Tame.fst {g : ι → E → F × G} {g₀ : E → F × G} (h : Tame l s g g₀ x) :
    Tame l s (fun i y => (g i y).1) (fun y => (g₀ y).1) x :=
  without_expected_type h.post contDiffAt_fst

lemma Tame.snd {g : ι → E → F × G} {g₀ : E → F × G} (h : Tame l s g g₀ x) :
    Tame l s (fun i y => (g i y).2) (fun y => (g₀ y).2) x :=
  without_expected_type h.post contDiffAt_snd

namespace Quant

def slice : Set (ℝ × E) := {z | z.1 = 0}

/-! ## Duhamel bootstrap -/

lemma tame_kick {y : Space} (hy : rad y.1 = 1) (hn : y.2 ≠ 0) (t : ℝ) :
    Tame limit univ (fun i z => kick .pos (dy i z.1).dir z.1 z.2.1 z.2.2)
      (fun z => kick .pos (plain z.1).dir z.1 z.2.1 z.2.2) (0,t,y) := by
  have hi := tame_id (l := limit) (s := univ) (x := ((0 : ℝ),t,y))
  have hd := (hi.fst.pair (hi.snd.fst.pair hi.snd.snd.fst)).thenAll
    (tame_dye (y := (t,y.1)) hy)
  have hc := cd_kickOf .pos (k := 2) (by simp) hn (data (plain 0).dir (t,y.1))
  exact without_expected_type (hi.snd.snd.pair (hd.pair hi.fst)).post hc

abbrev In := ℝ × Args

variable [FlowTheory]

lemma section_eq (d : Dye) (hg : Good d.metric) (y : Args) (hy : y.2.2 ∈ valid) :
    joint empty .pos y + d.step • d.change .pos y = d.sectionMap .pos y := by
  unfold Dye.change
  rw [smul_changeFlow hg _ hy.2, add_sub_cancel]

lemma tame_section {y : Args} (hy : y.2.2 ∈ valid) :
    Tame limit slice (fun i z => (dy i z.1).sectionMap .pos z.2)
      (fun z => (plain z.1).sectionMap .pos z.2) (0,y) := by
  have hi := tame_id (l := limit) (s := slice) (x := (0,y))
  have hj := hi.snd.post (cd_joint_empty .pos (by simp) (x := y) hy)
  have hu := hi.fst.smul_vanish (tends.tends_change .pos (x := y) hy) (fun _ _ hz => hz)
  have hv : ∀ᶠ z in 𝓝 ((0 : ℝ),y), z.2.2.2 ∈ valid := by
    exact without_expected_type (continuousAt_snd (p := ((0 : ℝ),y))).snd.snd.eventually
      (eventually_mem_set.mpr (valid_open.mem_nhds hy))
  refine (hj.add hu).congr ?_ ?_
  · filter_upwards [(tendsto_fst.prodMk tendsto_snd.fst_nhds).eventually tends.good,
      tendsto_snd.eventually hv] with z hg hz
    exact section_eq _ hg _ hz
  · filter_upwards [continuousAt_fst.eventually tends.good₀, hv] with z hg hz
    exact section_eq _ hg _ hz

def leg (d : ℝ → Dye) (z : In × ℝ) : Space :=
  (d z.1.1).sectionMap .pos (z.1.2.1,z.2,z.1.2.2.2)

variable {y : Args} (hy : y.2.2 ∈ valid)
include hy

lemma leg_valid (t : ℝ) : leg plain ((0,y),t) ∈ valid :=
  tends.good₀.self_of_nhds.liftFlow_valid .pos _ _ hy.2

lemma tame_leg (t : ℝ) :
    Tame limit (Prod.fst ⁻¹' slice) (fun i => leg (dy i)) (leg plain) ((0,y),t) := by
  have hi := tame_id (l := limit) (s := Prod.fst ⁻¹' slice) (x := ((0,y),t))
  exact without_expected_type
    (hi.fst.fst.pair (hi.fst.snd.fst.pair (hi.snd.pair hi.fst.snd.snd.snd))).andThen
      (tame_section (y := (y.1,t,y.2.2)) hy) (fun _ _ hz => hz)

lemma tame_source (t : ℝ) :
    Tame limit (Prod.fst ⁻¹' slice) (fun i z => source .pos (dy i z.1.1).dir z.1.1 z.1.2 z.2)
      (fun z => source .pos (plain z.1.1).dir z.1.1 z.1.2 z.2) ((0,y),t) := by
  have hi := tame_id (l := limit) (s := Prod.fst ⁻¹' slice) (x := ((0,y),t))
  let q := leg plain ((0,y),t)
  have hq := leg_valid hy t
  have hL := tame_leg hy t
  have hk := (hi.fst.fst.pair (hi.snd.pair hL)).thenAll
    (tame_kick (y := q) (rad_joint ..) hq.2 t)
  have hp := (hi.snd.pair (hi.fst.snd.snd.fst.pair hL)).post
    (cd_port_empty .pos (by simp) (x := (t,y.2.1,q)) hq)
  exact without_expected_type (hp.pair hk).post (contDiffAt_fst.clm_apply contDiffAt_snd)

def slopeMap (m n : Metric) (z : In) :=
  Z m n z.2.1 z.2.2.1 z.2.2.2 z.1

theorem tame_Z :
    Tame limit slice (fun i => slopeMap i.first i.h) (slopeMap 0 0) (0,y) :=
  without_expected_type tame_integral contDiffAt_snd.fst contDiffAt_snd.snd.fst (tame_source hy)

variable {j k : Batch → DyeLot} (hj : Component j) (hk : Component k)
  {c : ℝ → ℝ} (hc : ContDiffAt ℝ 2 c 0)
include hj hk hc

def density (c : ℝ → ℝ) (d : ℝ → Dye) (J K : Metric) (z : In × ℝ) :=
  weight (d z.1.1).metric (J + c z.1.1 • K) z.2 (leg d z)

lemma tame_density (t : ℝ) :
    Tame limit (Prod.fst ⁻¹' slice) (fun i => density c (dy i) (j i).m (k i).m)
      (density c plain 0 0) ((0,y),t) := by
  have hi := tame_id (l := limit) (s := Prod.fst ⁻¹' slice) (x := ((0,y),t))
  let q := leg plain ((0,y),t)
  have hr : rad (t,q.1).2 = 1 := rad_joint ..
  have hq := leg_valid hy t
  have hL := tame_leg hy t
  have hv := hi.snd.pair hL.fst
  have hg := (hi.fst.fst.pair hv).thenAll (tame (tends.tends_metric hr))
  have hJ := hv.thenAll (tame (hj.tends hr))
  have hK := hv.thenAll (tame (hk.tends hr))
  have ht := hJ.add ((hi.fst.fst.post hc).smul hK)
  have hm := hL.snd.pair (hg.pair ht)
  have hd := hm.post (g := senseOp) (cd_senseOp
    (tends.good₀.self_of_nhds.reg_lift (t,q.1)).base hq.2)
  exact hd

def column (c : ℝ → ℝ) (m n J K : Metric) (z : In) :=
  reading (pencil m n z.1) (J + c z.1 • K) z.2.1 z.2.2.1 (unpack z.2.2.2)

omit [FlowTheory] hy hj hk hc in
lemma column_eq (c : ℝ → ℝ) (m n J K : Metric) :
    column c m n J K = fun z =>
      ∫ t in z.2.1..z.2.2.1, density c (dye m n) J K (z,t) := by
  funext z
  rw [column, ← dye_metric, reading]
  simp only [record_weight]
  rfl

theorem tame_column :
    Tame limit slice (fun i => column c i.first i.h (j i).m (k i).m)
      (column c 0 0 0 0) (0,y) := by
  simp only [column_eq]
  exact without_expected_type tame_integral contDiffAt_snd.fst contDiffAt_snd.snd.fst
    (tame_density hy hj hk hc)

end Quant

namespace Quant

/-! ## Uniform estimates -/

lemma eventually_le {u v : ι → ℝ} {a : ℝ}
    (hu : Tendsto u l (𝓝 a)) (hv : Tendsto v l atTop) :
    ∀ᶠ i in l, u i ≤ v i :=
  let ⟨_,hb⟩ := exists_gt a
  ((hu.eventually_le_const hb).and (hv.eventually (eventually_ge_atTop _))).mono
    fun _ h => h.1.trans h.2

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
lemma cool_pair {b c : F} {y : E} (hx : Cool l s f x b) (hy : Cool l s f y c) :
    ∀ᶠ z in atTop ×ˢ l ×ˢ 𝓝 (x,y), z.2.2.1 ∈ s →
      ‖f z.2.1 z.2.2.1 - f z.2.1 z.2.2.2‖ ≤ z.1 * ‖z.2.2.1-z.2.2.2‖ := by
  rcases eq_or_ne x y with rfl | hn
  · exact hx.top
  have hi := tendsto_id (x := atTop (α := ℝ) ×ˢ l ×ˢ 𝓝 (x,y))
  have ha := hi.snd.snd.fst_nhds
  have hd := hi.snd.snd.snd_nhds
  have h := (ha.sub hd).norm
  have hn' := norm_pos_iff.mpr (sub_ne_zero.mpr hn)
  have hu := hx.tendsto.comp (hi.snd.fst.prodMk ha)
  have hv := hy.tendsto.comp (hi.snd.fst.prodMk hd)
  filter_upwards [eventually_le ((hu.sub hv).norm.div h hn'.ne') hi.fst,
    h.eventually_const_lt hn'] with z hz hp _
  exact (div_le_iff₀ hp).mp hz

lemma remainder {u d : ℝ → F} {δ ε C : ℝ} (hc : 0 ≤ C) (hε : |ε| < δ)
    (hd : ∀ t, |t| < δ → HasDerivAt u (d t) t ∧ ‖d t - d 0‖ ≤ C * |t|) :
    ‖u ε - (u 0 + ε • d 0)‖ ≤ C * |ε|^2 := by
  have hb (t : ℝ) (ht : t ∈ _root_.Metric.closedBall 0 |ε|) :
      HasDerivAt (fun v => u v - v • d 0) (d t - d 0) t ∧
      ‖d t - d 0‖ ≤ C * |ε| := by
    have h : |t| ≤ |ε| := mem_closedBall_zero_iff.mp ht
    obtain ⟨ha,hb⟩ := hd t (h.trans_lt hε)
    refine ⟨ha.sub ?_,hb.trans (mul_le_mul_of_nonneg_left h hc)⟩
    simpa using (hasDerivAt_id' t).smul_const (d 0)
  have hm := (convex_closedBall (0:ℝ) |ε|).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht => (hb t ht).1.hasDerivWithinAt) (fun t ht => (hb t ht).2)
    (_root_.Metric.mem_closedBall_self (abs_nonneg _))
    (y := ε) (mem_closedBall_zero_iff.mpr le_rfl)
  rw [zero_smul,sub_zero,sub_zero,Real.norm_eq_abs] at hm
  rwa [add_comm, ← sub_sub, sq, ← mul_assoc]

def rate (u : ℝ × E → F) (z : ℝ × E) := push u (z,(1,0))

lemma cool_rate {u : ι → ℝ × E → F} {v : ℝ × E → F} (h : Tame l slice u v (0,x)) :
    Cool l slice (fun i => rate (u i)) (0,x) (rate v (0,x)) :=
  without_expected_type
    (cool (s := slice) ((tendsCAt_id (l := l) (x := (0,x))).prodMk
      (contDiffAt_const (c := ((1:ℝ),(0:E)))).tendsCAt)).andThen
        (h.tangent (1,0)) (fun _ _ hz => hz)

structure Bounds (u : ℝ × E → F) (K : Set E) (C δ : ℝ) : Prop where
  deriv {x : E} (hx : x ∈ K) : HasDerivAt (fun ε => u (ε,x)) (rate u (0,x)) 0
  norm {x : E} (hx : x ∈ K) : ‖rate u (0,x)‖ ≤ C
  lip {x y : E} (hx : x ∈ K) (hy : y ∈ K) : ‖rate u (0,x) - rate u (0,y)‖ ≤ C * ‖x-y‖
  rem {x : E} (hx : x ∈ K) {ε : ℝ} (hε : |ε| < δ) :
    ‖u (ε,x) - (u (0,x) + ε • rate u (0,x))‖ ≤ C * |ε|^2

lemma bounds {K : Set E} (hK : IsCompact K)
    {u : ι → ℝ × E → F} {v : ℝ × E → F} (h : ∀ x ∈ K, Tame l slice u v (0,x)) :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∀ᶠ i in l, Bounds (u i) K C δ := by
  let L := atTop (α := ℝ) ×ˢ l ×ˢ 𝓝 (0:ℝ)
  have he : ∀ᶠ w in L, ∀ z ∈ K ×ˢ K,
      HasDerivAt (fun ε => u w.2.1 (ε,z.2)) (rate (u w.2.1) (w.2.2,z.2)) w.2.2 ∧
      ‖rate (u w.2.1) (0,z.1)‖ ≤ w.1 ∧
      ‖rate (u w.2.1) (0,z.1) - rate (u w.2.1) (w.2.2,z.2)‖ ≤
        w.1 * ‖(0,z.1) - (w.2.2,z.2)‖ := by
    apply (hK.prod hK).eventually_all
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    have cx := cool_rate (h x hx)
    have cy := cool_rate (h y hy)
    have hi := tendsto_id (x := L ×ˢ 𝓝 (x,y))
    have ha := (tendsto_const_nhds (x := (0:ℝ))).prodMk_nhds hi.snd.fst_nhds
    have hb := hi.fst.snd.snd.prodMk_nhds hi.snd.snd_nhds
    have hj := hi.fst.snd.fst
    refine Eventually.and ?_ (Eventually.and (eventually_le
      ((cx.tendsto.comp (hj.prodMk ha)).norm) hi.fst.fst) ?_)
    · filter_upwards [(hj.prodMk hb).eventually (ev_d (h y hy).tends)] with w hw
      exact hw.hasFDerivAt.comp_hasDerivAt _ ((hasDerivAt_id' _).prodMk (hasDerivAt_const ..))
    · filter_upwards [(hi.fst.fst.prodMk (hj.prodMk (ha.prodMk_nhds hb))).eventually
        (cool_pair cx cy)] with w hw using hw rfl
  obtain ⟨C,hc,hev⟩ := ((eventually_gt_atTop (0:ℝ)).and he.curry).exists
  obtain ⟨δ,hδ,hv⟩ := locally_ball hev
  refine ⟨C,δ,hc,hδ,?_⟩
  filter_upwards [hv] with i hi
  have h0 := hi 0 (_root_.Metric.mem_ball_self hδ)
  refine ⟨fun {x} hx => (h0 (x,x) ⟨hx,hx⟩).1,
    fun {x} hx => (h0 (x,x) ⟨hx,hx⟩).2.1,fun {x y} hx hy => ?_,fun {x} hx ε hε => ?_⟩
  · simpa [Prod.norm_mk] using (h0 (x,y) ⟨hx,hy⟩).2.2
  · refine remainder (u := fun t => u i (t,x)) (d := fun t => rate (u i) (t,x))
      hc.le hε (fun t ht => ?_)
    have hz := hi t (mem_ball_zero_iff.mpr ht) (x,x) ⟨hx,hx⟩
    refine ⟨hz.1,?_⟩
    rw [norm_sub_rev]
    simpa [Prod.norm_mk] using hz.2.2

def span : Set ℝ := Icc (-2) (2*π+2)

lemma reduce {α : Type*} {a : ℝ → α}
    (h : Function.Periodic a (2*π)) (t : ℝ) :
    ∃ u ∈ span, a t = a u := by
  obtain ⟨u,⟨hu,hu'⟩,e⟩ := h.exists_mem_Ico Real.two_pi_pos t 0
  exact ⟨u,⟨by linarith,by linarith⟩,e⟩

omit [NormedSpace ℝ E] in
lemma control {I : Set ℝ} {C : ℝ} (hc : 0 ≤ C) {a : ℝ → Point → E}
    (h : ∀ p, rad p.2 ∈ I → Function.Periodic (fun t => a t p) (2*π))
    (hb : ∀ t ∈ span, ∀ p, rad p.2 ∈ I → ‖a t p‖ ≤ C)
    (hl : ∀ t ∈ span, ∀ u ∈ span, ∀ p q, rad p.2 ∈ I → rad q.2 ∈ I →
      ‖a t p - a u q‖ ≤ C * ‖(t,pack p)-(u,pack q)‖) : Control a I C := by
  have hn (t) (p) (hp : rad p.2 ∈ I) : ‖a t p‖ ≤ C :=
    let ⟨_,hu,e⟩ := reduce (h p hp) t
    le_of_eq_of_le (congrArg _ e) (hb _ hu p hp)
  refine ⟨fun t p hp => hn t p hp,fun t u p q hp hq => ?_⟩
  rcases le_total 2 |t-u| with he|he
  · refine (norm_sub_le ..).trans ((add_le_add (hn t p hp) (hn u q hq)).trans ?_)
    rw [← mul_two]
    exact mul_le_mul_of_nonneg_left (he.trans (le_add_of_nonneg_right dist_nonneg)) hc
  · have hp' : Function.Periodic (fun v => a v p - a (v-(t-u)) q) (2*π) := fun v => by
      dsimp only
      rw [add_sub_right_comm]
      exact congrArg₂ (· - ·) (h p hp v) (h q hq _)
    obtain ⟨v,⟨hv,hv'⟩,e⟩ := hp'.exists_mem_Ico Real.two_pi_pos t 0
    rw [sub_sub_cancel] at e
    rw [e]
    rw [abs_le] at he
    refine (hl v ⟨by linarith,by linarith⟩ _ ⟨?_,?_⟩ p q hp hq).trans
      (mul_le_mul_of_nonneg_left ?_ hc)
    · linarith
    · linarith
    · rw [Prod.mk_sub_mk,sub_sub_cancel,Prod.norm_mk,pack_dist,← Prod.dist_eq,Real.norm_eq_abs]
      exact max_le (le_add_of_nonneg_right dist_nonneg) (le_add_of_nonneg_left (abs_nonneg _))

end Quant
end Delay

namespace Delay.Quant

def triple (f h j k : Metric) (z : ℝ × ℝ × Space) :=
  let x := unpack z.2.2
  let t := z.2.1
  let b := t + 2*π
  (Z f h t b z.2.2 z.1, action f h t b z.1 x / 2,
   reading (pencil f h z.1) (j + z.1 • k) t b x)

def target (f h j k : Metric) (t : ℝ) (p : Point) :=
  (motion (delay2 f h t) p, delay2 f h t p, mixed f j k t p)

lemma tame_triple [FlowTheory] {y : ℝ × Space} (hy : y.2 ∈ valid) :
    Tame limit slice (fun i => triple i.first i.h i.j i.k) (triple 0 0 0 0) (0,y) := by
  let x := (y.1,y.1+2*π,y.2)
  have hx : x.2.2 ∈ valid := hy
  have ht := tame_column hx first secondLot ((contDiffAt_const (c := 2)).mul contDiffAt_id)
  have hu := (tame_Z hx).pair ((ht.post (contDiffAt_id.div_const 2)).pair
    (tame_column hx test nextTest contDiffAt_id))
  have hi := tame_id (x := (0,y)) (l := limit) (s := slice)
  exact without_expected_type
    (hi.fst.pair (hi.snd.fst.pair
      ((hi.snd.fst.add (tame_const (contDiffAt_const (c := 2*π)))).pair hi.snd.snd))).andThen
        hu (fun _ _ hz => hz)

def Errors (f h j k : Metric) (C ε t : ℝ) (p : Point) : Prop :=
  ‖pack (flow (pencil f h ε) .pos t (t+2*π) p) -
      (pack p + ε^2 • motion (delay2 f h t) p)‖ ≤ C * |ε|^3 ∧
  |reading (pencil f h ε) (j + ε • k) t (t+2*π) p -
      (delay1 j t p + ε * mixed f j k t p)| ≤ C * |ε|^2

variable [FlowTheory] {f h j k : Metric} {p : Point} {C δ ε : ℝ}

lemma mot_per (hf : Coeff f) (hh : Coeff h) (hp : p.2 ≠ 0) (t : ℝ) :
    motion (delay2 f h (t+2*π)) p = motion (delay2 f h t) p := by
  apply motion_congr
  filter_upwards [valid_open.mem_nhds (pack_valid hp)] with y hy
  exact second_per (p := unpack y) hf hh t _ hy.2

section

variable (hf : Coeff f) (hh : Coeff h) (hj : Coeff j) (hk : Coeff k)
include hf hh hj hk

lemma target_deriv (hm : Muted f) (t : ℝ) (hp : p.2 ≠ 0) :
    HasDerivAt (fun a => triple f h j k (a,t,pack p)) (target f h j k t p) 0 := by
  simp only [triple,unpack_pack]
  refine HasDerivAt.prodMk ?_ (HasDerivAt.prodMk ?_ (deriv_read hf hh hj hk hm t hp))
  · rw [← muted_motion hf hh hm t hp]
    exact ((paint hf hh).cd_Z_slice _ _ (pack_valid hp)).differentiableAt_one.hasDerivAt
  · simpa only [delay2,mul_div_cancel_left₀ _ (two_ne_zero (α := ℝ))] using
      (deriv_action hf hh t _ hp).div_const 2

omit hh in
lemma mixed_per (hp : p.2 ≠ 0) (t : ℝ) :
    mixed f j k (t+2*π) p = mixed f j k t p := by
  unfold mixed delay2
  rw [second_per (hf.add hj) hk _ _ hp,
    second_per hf .zero _ _ hp, second_per hj .zero _ _ hp]

lemma target_per (hp : p.2 ≠ 0) :
    Function.Periodic (fun t => target f h j k t p) (2*π) := fun t =>
  Prod.ext (mot_per hf hh hp t) (Prod.ext (second_per hf hh _ _ hp) (mixed_per hf hj hk hp t))

lemma errors_per (hg : Good (pencil f h ε)) (C : ℝ) (hp : p.2 ≠ 0) :
    Function.Periodic (fun t => Errors f h j k C ε t p) (2*π) := by
  intro t
  dsimp only [Errors]
  have e := delay1_shift hj t (t+2*π) hp
  rw [flow_empty_period .pos _ _ hp, empty_good.flow_self .pos _ hp] at e
  rw [flow_per hf hh hg _ _ hp, mot_per hf hh hp t,
    reading_per hf hh hg (hj.add (hk.smul ε)) _ _ hp,e,mixed_per hf hj hk hp t]

omit hj hk in
lemma errors_of_rem (hm : Muted f) (hg : Good (pencil f h ε)) (t : ℝ) (hp : p.2 ≠ 0)
    (hr : ‖triple f h j k (ε,t,pack p) -
      (triple f h j k (0,t,pack p) + ε • target f h j k t p)‖ ≤ C * |ε|^2) :
    Errors f h j k C ε t p := by
  have hz := ((paint hf hh).deriv_endpoint t _ (pack_valid hp)).symm.trans
    ((paint hf hh).mute_deriv hm t hp)
  simp only [triple,target,unpack_pack,hz,pencil_zero,zero_smul,add_zero,Prod.smul_mk,
    Prod.mk_add_mk,zero_add,Prod.mk_sub_mk,Prod.norm_mk,max_le_iff] at hr
  refine ⟨?_,hr.2.2⟩
  have he := endpoint_eq hg t (t+2*π) (pack_valid hp).2
  rw [endpoint,liftFlow_pack,liftFlow_pack,flow_empty_period .pos _ _ hp,
    empty_good.flow_self .pos _ hp] at he
  rw [he,add_sub_add_left_eq_sub,sq,mul_smul,← smul_sub,norm_smul,Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left hr.1 (abs_nonneg ε)).trans_eq (by ring)

def Law (r s C δ : ℝ) (f h j k : Metric) : Prop :=
  Control (target f h j k) (Icc r s) C ∧
    ∀ ⦃ε⦄, |ε| < δ → ∀ t ⦃p⦄, rad p.2 ∈ Icc r s → Errors f h j k C ε t p

lemma law {r s d : ℝ} (hr : 0 < r) (hc : 0 ≤ C) (hd : δ ≤ d)
    (hm : Muted f)
    (hb : Bounds (triple f h j k) (span ×ˢ annulus r s) C d)
    (hg : ∀ ε, |ε| < δ → Good (pencil f h ε)) :
    Law r s C δ f h j k := by
  have e {t} (ht : t ∈ span) {p} (hp : rad p.2 ∈ Icc r s) :
      target f h j k t p = rate (triple f h j k) (0,t,pack p) :=
    (target_deriv hf hh hj hk hm t (phase_ne hr hp)).unique
      (hb.deriv ⟨ht,annulus_pack hp⟩)
  refine ⟨control hc (fun _ hp => target_per hf hh hj hk (phase_ne hr hp))
    (fun t ht p hp => ?_) (fun t ht u hu p q hp hq => ?_), ?_⟩
  · rw [e ht hp]
    exact hb.norm ⟨ht,annulus_pack hp⟩
  · rw [e ht hp,e hu hq]
    exact hb.lip ⟨ht,annulus_pack hp⟩ ⟨hu,annulus_pack hq⟩
  · intro ε hε a p hp
    have hn := phase_ne hr hp
    have hεg := hg ε hε
    obtain ⟨t,ht,he⟩ := reduce (errors_per hf hh hj hk hεg C hn) a
    rw [he]
    apply errors_of_rem hf hh hm hεg t hn
    rw [e ht hp]
    exact hb.rem ⟨ht,annulus_pack hp⟩ (hε.trans_le hd)

end

theorem small (r s : ℝ) (hr : 0 < r) :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ δ ≤ 1 ∧
      ∀ {f h j k : Metric}, Coated f δ → Coated h δ → Coated j δ → Coated k δ →
        Muted f → Law r s C δ f h j k := by
  have hK : IsCompact (span ×ˢ annulus r s) := isCompact_Icc.prod (annulus_compact r s)
  obtain ⟨C,a,hc,ha,hB⟩ := bounds hK (fun _ hx => tame_triple (annulus_valid hr hx.2))
  obtain ⟨b,hb,hg⟩ := locally_ball eventual_good
  obtain ⟨d,hd,he⟩ := hB.and hg
  let δ := min (min a b) (min d 1)
  refine ⟨C,δ,hc,lt_min (lt_min ha hb) (lt_min hd zero_lt_one),
    (min_le_right ..).trans (min_le_right ..),?_⟩
  intro f h j k hf hh hj hk hm
  obtain ⟨v,rfl,hv⟩ := exists_lot hf
  obtain ⟨w,rfl,hw⟩ := exists_lot hh
  obtain ⟨y,rfl,hy⟩ := exists_lot hj
  obtain ⟨z,rfl,hz⟩ := exists_lot hk
  have hi : Fine δ ⟨v,w,y,z⟩ := ⟨hv,hw,hy,hz⟩
  obtain ⟨hii,hig⟩ := he _ (fine_mono ((min_le_right ..).trans (min_le_left ..)) _ hi)
  exact law hv.coeff hw.coeff hy.coeff hz.coeff hr hc.le
    ((min_le_left ..).trans (min_le_left ..)) hm hii (fun ε hε => hig ε
      (mem_ball_zero_iff.mpr (hε.trans_le ((min_le_left ..).trans (min_le_right ..)))))

end Delay.Quant

/-! ## Scaling -/

namespace Delay.Quant

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F] {I : Set ℝ} {C : ℝ}

lemma control_fst {u : ℝ → Point → E × F} (h : Control u I C) :
    Control (fun t p => (u t p).1) I C :=
  ⟨fun t _ hp => (max_le_iff.mp (h.norm t hp)).1,
   fun t v _ _ hp hq => (max_le_iff.mp (h.lip t v hp hq)).1⟩

lemma control_snd {u : ℝ → Point → E × F} (h : Control u I C) :
    Control (fun t p => (u t p).2) I C :=
  ⟨fun t _ hp => (max_le_iff.mp (h.norm t hp)).2,
   fun t v _ _ hp hq => (max_le_iff.mp (h.lip t v hp hq)).2⟩

lemma control_mul [NormedSpace ℝ E] {u v : ℝ → Point → E} (h : Control u I C)
    {a D : ℝ} (ha : 0 ≤ a) (hd : a*C ≤ D)
    (he : ∀ t p, rad p.2 ∈ I → v t p = a • u t p) : Control v I D where
  norm t p hp := by
    rw [he t p hp,norm_smul,Real.norm_eq_abs,abs_of_nonneg ha]
    exact (mul_le_mul_of_nonneg_left (h.norm t hp) ha).trans hd
  lip t s p q hp hq := by
    rw [he t p hp, he s q hq, ← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg ha]
    refine (mul_le_mul_of_nonneg_left (h.lip t s hp hq) ha).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hd (by positivity)

lemma shrink {j k : Metric} {a R δ : ℝ} (ha : 1 ≤ a) (hd : R = a * δ) (hd' : 0 ≤ δ)
    (hj : Coated j R) (hk : Coated k R) :
    ∃ v w : Metric, j = a • v ∧ k = a^2 • w ∧ Coated v δ ∧ Coated w δ := by
  subst R
  have h := zero_lt_one.trans_le ha
  refine ⟨_,_,(smul_inv_smul₀ h.ne' j).symm,
    (smul_inv_smul₀ (sq_pos_of_pos h).ne' k).symm,(hj.smul _).mono ?_,(hk.smul _).mono ?_⟩
  · rw [abs_inv,abs_of_pos h,inv_mul_cancel_left₀ h.ne']
  · rw [abs_inv,abs_of_pos (sq_pos_of_pos h),inv_mul_le_iff₀ (sq_pos_of_pos h)]
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ ha (by decide)) hd'

lemma muted_descent {f : Metric} {a : ℝ} (ha : a ≠ 0) (hm : Muted (a • f)) : Muted f := by
  simpa only [inv_smul_smul₀ ha] using hm.smul a⁻¹

theorem quantitative [FlowTheory] (r s : ℝ) (hr : 0 < r) :
    ∃ D d : ℝ, 0 < D ∧ 0 < d ∧ ∀ R : ℝ, 1 ≤ R →
      ∀ {f h : Metric}, Coated f R → Coated h R → Muted f →
      ReturnLaw f h (Icc r s) D d R := by
  obtain ⟨C,δ,hc,hδ,hd,hl⟩ := small r s hr
  refine ⟨C/δ^3,δ^2,by positivity,by positivity,?_⟩
  intro R hR f h hf hh hm
  obtain ⟨a,ha,rfl⟩ : ∃ a, 1 ≤ a ∧ R = a*δ :=
    ⟨R/δ,(one_le_div hδ).mpr (hd.trans hR),(div_mul_cancel₀ R hδ.ne').symm⟩
  have ha' := zero_lt_one.trans_le ha
  obtain ⟨f,h,rfl,rfl,hf,hh⟩ := shrink ha rfl hδ.le hf hh
  have hm := muted_descent ha'.ne' hm
  have hv := hl hf hh hf hh hm
  have hb : a^2 * C ≤ C/δ^3 * (a*δ)^2 := by
    rw [show C/δ^3 * (a*δ)^2 = (a^2 * C)/δ by field_simp]
    exact le_div_self (by positivity) hδ hd
  have he (t) (p) (hp : rad p.2 ∈ Icc r s) :
      motion (delay2 (a • f) (a^2 • h) t) p = a^2 • motion (delay2 f h t) p := by
    rw [delay2_smul]
    exact motion_smul (cd_delay hf.toCoeff hh.toCoeff t
      (pack_valid (phase_ne hr hp))).differentiableAt_one _
  have he' {ε : ℝ} (hε : |ε| * (a*δ) < δ^2) : |a*ε| < δ := by
    rw [abs_mul,abs_of_pos ha',mul_comm]
    exact lt_of_mul_lt_mul_right (by rwa [mul_assoc,← sq] : |ε| * a*δ < δ*δ) hδ.le
  constructor
  · exact control_mul (control_fst (control_snd hv.1)) (sq_nonneg a) hb
      (fun t p _ => congrFun (delay2_smul f h a t) p)
  · exact control_mul (control_fst hv.1) (sq_nonneg a) hb he
  · intro ε hε t p hp
    rw [pencil_smul,he t p hp,smul_smul, mul_comm (ε^2), ← mul_pow]
    refine (hv.2 (he' hε) t hp).1.trans_eq ?_
    rw [abs_mul,abs_of_pos ha']
    field_simp
  · intro j k hj hk ε hε t p hp
    obtain ⟨j,k,rfl,rfl,hj,hk⟩ := shrink ha rfl hδ.le hj hk
    rw [pencil_smul,mixed_smul,delay1_smul,sq, mul_smul a a k,
      smul_comm ε a, smul_comm ε a, ← smul_add, smul_smul a ε,reading_smul]
    rw [show ε * (a*a * mixed f j k t p) = a * (a*ε * mixed f j k t p) by ring,
      ← mul_add, ← mul_sub, abs_mul, abs_of_pos ha']
    refine (mul_le_mul_of_nonneg_left
      ((hl hf hh hj hk hm).2 (he' hε) t hp).2 ha'.le).trans_eq ?_
    rw [abs_mul,abs_of_pos ha']
    field_simp

end Delay.Quant

theorem makeTaylorTheory [FlowTheory] : TaylorTheory where
  chord hg hk _ _ hp _ _ hy hz := Delay.chord hg hk hp hy hz
  delay2_shift hf hh hm t u _ hp := Delay.shift hf hh hm t u hp
  probe := Delay.Probe.bound
  cd_delay2 hf hh t _ hx := Delay.cd_delay hf hh t hx
  quantitative := Delay.Quant.quantitative

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.WGeo.Ray.makeTaylorTheory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Ray
