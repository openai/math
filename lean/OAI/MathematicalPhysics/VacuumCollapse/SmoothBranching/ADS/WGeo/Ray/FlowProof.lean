module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Ray.ShortAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTends
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODEParam
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNormOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectCommonEmptyFrameESU

/-!
# Complete fixed-section flow; dependence on the metric

We work with metrics in the `Good` class, which is flexible enough to allow
the actual `C²` doubled metrics in ADS. The ODE in the global quaternion
frame is positively homogeneous; we use the compact projective space
(more precisely, unit cosphere) for continuation.
The completeness result for the null-ray section map itself doesn't
require *any* global uniform bounds.

We also give the technical regularity and convergence arguments used
later. In particular, Duhamel comparing a perturbed flow to the empty
one gives estimates right up to the top derivatives of the flow allowed
by the metric regularity. The Duhamel expression jointly resolves
the difference divided by the perturbation parameter.
This gives the short-leg estimates of `ShortTheory`. See e.g.
ADS ysetup and yearly.
The final part (Gauge equivariance) is geometric rather than quantitative.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Ray

set_option autoImplicit false

noncomputable section
open SmoothBranching.Extensions
open scoped Extensions.Matrix

section

open _root_.Set _root_.Filter Matrix
open scoped Real _root_.ContDiff Topology Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

namespace Good

variable {g : Metric} (h : Good g) (s : Sense)
include h

local notation "P" => evolution g s

lemma dom {z : ℝ × Space} (hz : z.2 ∈ valid) : z ∈ (P).domain :=
  ⟨hz, h.cd_field s z.1 hz⟩

lemma evolution_good : (P).Good := by
  refine ode_good ?_ fun _ hx => OdeAt.of_contDiffAt hx.2
  exact isOpen_iff_mem_nhds.mpr fun z hz =>
    (continuousAt_snd.eventually (valid_open.mem_nhds hz.1)).mono (fun _ => h.dom s)

variable {s} {x : Space} {a b : ℝ}

lemma conserve (hl : (P).Lives a x b) : rad ((P).flow a x b).1 = rad x.1 := by
  have hg := h.evolution_good s
  have hd t (ht : t ∈ (P).life a x) :
      HasDerivAt (fun u => rad ((P).flow a x u).1) 0 t := by
    have hp := (hg.finish ht).1.1
    have dd : HasDerivAt (fun u => ((P).flow a x u).1) (field g s t ((P).flow a x t)).1 t :=
      (ContinuousLinearMap.fst ℝ (V 4) (V 3)).hasFDerivAt.comp_hasDerivAt _ (hg.hasDerivAt ht)
    have de := (differentiableAt_rad hp).hasFDerivAt.comp_hasDerivAt t dd
    rw [fderiv_rad hp, dir, smul_dotProduct, dotProduct_comm, field_eq, vector_radial,
      smul_zero] at de
    exact de
  refine ((hg.isOpen_life a x).is_const_of_deriv_eq_zero (hg.isPreconnected_life a x)
    (fun _ ht => (hd _ ht).differentiableAt.differentiableWithinAt)
    (fun _ ht => (hd _ ht).deriv) hl (hg.lives_refl (hg.start hl))).trans ?_
  rw [(P).flow_self]

lemma lives_smul (hl : (P).Lives a x b) {r : ℝ} (hr : 0 < r) :
    (P).Lives a (x.1, r • x.2) b := by
  have hg := h.evolution_good s
  let L : Space →L[ℝ] Space :=
    (ContinuousLinearMap.fst ..).prod (r • ContinuousLinearMap.snd ..)
  refine ⟨L ∘ (P).flow a x, ?_, by rw [Function.comp_apply, (P).flow_self]; rfl⟩
  intro t ht
  have hl' := hg.uIcc_life hl ht
  let y := (P).flow a x t
  have hy : y ∈ valid := (hg.finish hl').1
  refine ⟨h.dom s ⟨hy.1, smul_ne_zero hr.ne' hy.2⟩, ?_⟩
  change HasDerivWithinAt _ (field g s t (y.1, r • y.2)) _ _
  rw [h.field_smul s t hy hr]
  exact (L.hasFDerivAt.comp_hasDerivAt t (hg.hasDerivAt hl')).hasDerivWithinAt

variable (s)

lemma complete (a b) (hx : x ∈ valid) : (P).Lives a x b := by
  have hg := h.evolution_good s
  refine Evolution.induction_clopen isPreconnected_univ (mem_univ a) _
    (hg.lives_refl (h.dom s hx))
    (fun _ _ hl => nhdsWithin_le_nhds ((hg.isOpen_life a x).mem_nhds hl))
    ?_ b (mem_univ b)
  intro t _ hf
  -- Uniform time-step for extension from the compact unit cosphere.
  let K : Set Space := {q | rad q = rad x.1} ×ˢ {p | rad p = 1}
  have hk : IsCompact K := (isCompact_rad_eq _).prod (isCompact_rad_eq _)
  have he : ∀ᶠ u in 𝓝 t, ∀ y ∈ K, (P).Lives u y t := by
    refine hk.eventually_all fun y hy => ?_
    have hv : y ∈ valid :=
      ⟨rad_eq_zero.not.mp (ne_of_eq_of_ne hy.1 (rad_eq_zero.not.mpr hx.1)),
        rad_eq_zero.not.mp (ne_of_eq_of_ne hy.2 one_ne_zero)⟩
    exact (tendsto_fst.prodMk_nhds (tendsto_snd.prodMk_nhds tendsto_const_nhds))
      (hg.isOpen_flowSet.mem_nhds (hg.lives_refl (h.dom s hv)))
  rw [nhdsWithin_univ] at hf
  obtain ⟨u, hl, hu⟩ := (hf.and_eventually he).exists
  apply hg.lives_trans hl
  let y := (P).flow a x u
  have hy : y ∈ valid := (hg.finish hl).1
  have hc := hu (y.1, dir y.2) ⟨h.conserve hl, rad_dir hy.2⟩
  have hl' : (P).Lives u (y.1, rad y.2 • dir y.2) t :=
    h.lives_smul hc (rad_pos_iff.mpr hy.2)
  rw [rad_smul_dir] at hl'
  exact hl'

variable {p : Point}

lemma packed (a b) (hp : p.2 ≠ 0) :
    pack (flow g s a b p) = (P).flow a (pack p) b := by
  let y := (P).flow a (pack p) b
  have he : rad y.1 = 1 :=
    (h.conserve (h.complete s a b (pack_valid hp))).trans (rad_eq_one.mpr p.1.2)
  exact Prod.ext ((unit_val (rad_eq_zero.not.mp (ne_of_eq_of_ne he one_ne_zero))).trans
    (dir_eq he)) rfl

lemma coord_ne (a b) (hp : p.2 ≠ 0) : (flow g s a b p).2 ≠ 0 :=
  ((h.evolution_good s).finish (h.complete s a b (pack_valid hp))).1.2

lemma packed_deriv (a b) (hp : p.2 ≠ 0) :
    HasDerivAt (fun t => pack (flow g s a t p)) (field g s b (pack (flow g s a b p))) b := by
  simp only [h.packed s a _ hp]
  exact (h.evolution_good s).hasDerivAt (h.complete s a b (pack_valid hp))

end Good

/-! ## Dependence on the metric

We allow a convergence argument simultaneously with dependence on
external parameters. This includes smoothness. -/

section

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {l : Filter ι} {k : ℕ∞ω} {m : ι → E → Metric} {g : E → Metric}
  {ε : E} {t : ℝ} {x : Space}

public lemma tends_vector {H : ι → E → Space → ℝ} {H₀ : E → Space → ℝ}
    (h : TendsCAt (k+1) l (fun i => Function.uncurry (H i))
      (Function.uncurry H₀) (ε,x)) :
    TendsCAt k l (fun i p => vector (H i p.1) p.2) (fun p => vector (H₀ p.1) p.2) (ε,x) := by
  have hd := h.fderiv2 (m := k) le_rfl
  have hw := (contDiffAt_snd.tendsCAt.prodMk hd).andThen
    (cd_velocityOf contDiffAt_fst contDiffAt_snd).tendsCAt
  exact hw

public lemma tends_field_param (s : Sense)
    (hr : RootOpen (lift (g ε) (t,x.1))) (hx : x.2 ≠ 0)
    (hm : TendsCAt (k+1) l (fun i p => lift (m i p.1) p.2)
      (fun p => lift (g p.1) p.2) (ε,t,x.1)) :
    TendsCAt k l (fun i p => field (m i p.1) s p.2.1 p.2.2)
      (fun p => field (g p.1) s p.2.1 p.2.2) (ε,t,x) := by
  have hv := tendsCAt_id (l := l) (x := ((ε,t),x)) (n := k+1)
  have hG := (hv.fst.fst.prodMk (hv.fst.snd.prodMk hv.snd.fst)).andThen hm
  have hH := (hG.prodMk hv.snd.snd).andThen (hr.cd_signed s hx).tendsCAt
  have hX := tends_vector (H := fun i p => symbol (m i p.1) s p.2)
    (H₀ := fun p => symbol (g p.1) s p.2) (ε := (ε,t)) (x := x) hH
  have hw := tendsCAt_id (l := l) (x := (ε,t,x)) (n := k)
  have hY := ((hw.fst.prodMk hw.snd.fst).prodMk hw.snd.snd).andThen hX
  exact hY

variable [CompleteSpace E]

/-- Smooth parametric convergence of the flow. It suffices to test
the metric convergence around unit positions. -/
public theorem tends_joint_param (s : Sense) (hk : 1 ≤ k) (hk' : k ≠ ω)
    (hg : ∀ᶠ δ in 𝓝 ε, Good (g δ))
    (hm : ∀ᶠ z in l ×ˢ 𝓝 ε, Good (m z.1 z.2))
    (hd : ∀ y : ℝ × V 4, rad y.2 = 1 →
      TendsCAt (k+1) l (fun i p => lift (m i p.1) p.2)
        (fun p => lift (g p.1) p.2) (ε,y))
    (a b : ℝ) (hx : x ∈ valid) :
    TendsCAt k l (fun i p => joint (m i p.1) s p.2)
      (fun p => joint (g p.1) s p.2) (ε,a,b,x) := by
  let Y := fun t => (evolution (g ε) s).flow a (normalize x) t
  have h := hg.self_of_nhds
  have hl t := h.complete s a t (x := normalize x) (pack_valid hx.2)
  have hy t : Y t ∈ valid := ((h.evolution_good s).finish (hl t)).1
  have hu t : rad (Y t).1 = 1 :=
    (h.conserve (hl t)).trans (rad_eq_one.mpr (unpack x).1.2)
  have he (t : ℝ) : ∀ᶠ p in 𝓝 (ε,t,Y t), p.2.2 ∈ valid :=
    (continuousAt_snd.snd).eventually (valid_open.mem_nhds (hy t))
  have hf := (tendsCAt_flowMap_param (a := ε)
    (D := fun δ => (evolution (g δ) s).domain)
    (v := fun δ => Function.uncurry (field (g δ) s))
    (D' := fun i δ => (evolution (m i δ) s).domain)
    (w := fun i δ => Function.uncurry (field (m i δ) s)) (hl b)
    (hg.mono fun _ hz => hz.evolution_good s)
    (hm.mono fun _ hz => hz.evolution_good s)
    hk hk'
    (fun t _ => ((continuousAt_fst.eventually hg).and (he t)).mono
      fun _ hz => hz.1.dom s hz.2)
    (fun t _ => (((tendsto_fst.prodMk tendsto_snd.fst_nhds).eventually hm).and
      (tendsto_snd.eventually (he t))).mono fun _ hz => hz.1.dom s hz.2)
    (fun t _ => tends_field_param s (h.reg_lift _).base (hy t).2 (hd _ (hu t)))).1
  have hi := tendsCAt_id (l := l) (x := (ε,a,b,x)) (n := k)
  have hn := hi.snd.snd.snd.andThen (cd_normalize hx.1).tendsCAt
  have hj := (hi.fst.prodMk (hi.snd.fst.prodMk (hn.prodMk hi.snd.snd.fst))).andThen hf
  have ho := hj.andThen (cd_normalize (hy b).1).tendsCAt
  exact ho

lemma cd_param (s : Sense) (hk : 1 ≤ k) (hk' : k ≠ ω)
    (hg : ∀ᶠ δ in 𝓝 ε, Good (g δ))
    (hd : ∀ y : ℝ × V 4, y.2 ≠ 0 →
      ContDiffAt ℝ (k+1) (fun p => lift (g p.1) p.2) (ε,y))
    (a b : ℝ) (hx : x ∈ valid) :
    ContDiffAt ℝ k (fun p => joint (g p.1) s p.2) (ε,a,b,x) :=
  (tends_joint_param (m := fun _ => g) (l := pure ()) s hk hk' hg
    (tendsto_snd.eventually hg)
    (fun y hy => (hd y (rad_eq_zero.not.mp (ne_of_eq_of_ne hy one_ne_zero))).tendsCAt)
    a b hx).contDiffAt

end

public theorem makeFlowTheory : FlowTheory where
  flow_self {_} _ _ _ {_} _ := by rw [flow, Evolution.flow_self, unpack_pack]
  flow_ne {_} h s a b {_} hp := h.coord_ne s a b hp
  flow_deriv {_} h s a b {_} hp := h.packed_deriv s a b hp
  flow_of_deriv {_} h s {a b p} hn hd := by
    have he := (h.evolution_good s).eq_of_sol (γ := fun t => pack (p t))
      (isPreconnected_uIcc (a := a) (b := b))
      (fun t ht => ⟨h.dom s (pack_valid (hn t ht)), hd t ht⟩)
      left_mem_uIcc right_mem_uIcc
    exact (congrArg unpack he).trans (unpack_pack _)
  cd_joint_param {_} s {_ _} hk hk' hm hd a b {_} hx :=
    cd_param s hk hk' hm hd a b hx
  variation {g} h s a b {x} hx v := by
    let f (p : ℝ × Space) := liftFlow g s a p.1 p.2
    have hj := cd_param (g := fun _ => g) (ε := (0 : ℝ)) s le_rfl (by simp)
      (Eventually.of_forall (fun _ => h))
      (fun y hy => without_expected_type (h.cd y hy).comp ((0 : ℝ),y) contDiffAt_snd)
      a b hx
    have hf : ContDiffAt ℝ 1 f (b,x) :=
      hj.comp (f := fun p => (0,a,p)) _ (contDiffAt_const.prodMk (contDiffAt_const.prodMk
        contDiffAt_id))
    have hy : f (b,x) ∈ valid := pack_valid (h.coord_ne s a b hx.2)
    have hd := ode_variation hf (h.cd_field s b hy)
      ((continuousAt_snd.eventually (valid_open.mem_nhds hx)).mono
        (fun p hp => h.packed_deriv s a p.1 (p := unpack p.2) hp.2))
    have he := (ContinuousLinearMap.apply ℝ Space v).hasFDerivAt.comp_hasDerivAt b hd
    exact he

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.WGeo.Ray.makeFlowTheory

/-! ## Integration -/

@[expose] public section

variable {ι E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {l : Filter ι} {k : ℕ∞ω}

section

open scoped unitInterval
variable [CompleteSpace F] {f : ι → E × ℝ → F} {g : E × ℝ → F} {x : E}

omit [NormedSpace ℝ E] in
private lemma path_primitive_mkD {g : E × ℝ → F} (h : ∀ t ∈ I, ContinuousAt g (x,t)) :
    pathPrimitive (ContinuousMap.mkD (fun t : I => g (x,t)) 0) 1 =
    ∫ t in (0 : ℝ)..1, g (x,t) := by
  have hc : Continuous (fun t : I => g (x,t)) :=
    continuous_iff_continuousAt.mpr fun t =>
      (h _ t.2).comp (f := fun t : I => (x,t.val)) (continuousAt_const.prodMk
        continuous_subtype_val.continuousAt)
  rw [pathPrimitive_apply]
  refine intervalIntegral.integral_congr fun t ht => ?_
  change t ∈ uIcc 0 1 at ht
  rw [uIcc_of_le zero_le_one] at ht
  rw [show pathProj t = ⟨t,ht⟩ from pathProj_coe ⟨t,ht⟩]
  rw [ContinuousMap.mkD_of_continuous hc]
  rfl

lemma tends_unitIntegral (hk : k ≠ ω) (h : ∀ t ∈ I, TendsCAt k l f g (x,t)) :
    TendsCAt k l (fun i y => ∫ t in (0 : ℝ)..1, f i (y,t))
      (fun y => ∫ t in (0 : ℝ)..1, g (y,t)) x := by
  let p : C(I,ℝ) := ⟨Subtype.val, continuous_subtype_val⟩
  have hm := TendsCAt.mkD (γ := p) (fun t => h _ t.2) hk
  refine ((hm.clm pathPrimitive).clm (ContinuousMap.evalCLM ℝ 1)).congr ?_ ?_
  · have hc : ∀ᶠ z in l ×ˢ 𝓝 x, ∀ t ∈ I, ContinuousAt (f z.1) (z.2,t) :=
      isCompact_Icc.eventually_all fun t ht =>
        ((tendsto_fst.comp tendsto_fst).prodMk ((tendsto_snd.comp tendsto_fst).prodMk_nhds
          tendsto_snd)).eventually (h t ht).eventually_continuousAt
    exact hc.mono fun _ => path_primitive_mkD
  · have hc : ∀ᶠ y in 𝓝 x, ∀ t ∈ I, ContinuousAt g (y,t) :=
      isCompact_Icc.eventually_all fun t ht =>
        (tendsto_fst.prodMk_nhds tendsto_snd).eventually (h t ht).eventually_continuousAt₀
    exact hc.mono fun _ => path_primitive_mkD

omit [CompleteSpace F] in
lemma rescale_integral (r : ℝ → F) (a b : ℝ) :
    ∫ t in a..b, r t = (b-a) • ∫ t in (0 : ℝ)..1, r (a + (b-a)*t) := by
  rw [intervalIntegral.smul_integral_comp_add_mul, mul_one, mul_zero, add_zero,
    add_sub_cancel]

lemma tends_integral (hk : k ≠ ω) {a b : E → ℝ}
    (ha : ContDiffAt ℝ k a x) (hb : ContDiffAt ℝ k b x)
    (h : ∀ t ∈ uIcc (a x) (b x), TendsCAt k l f g (x,t)) :
    TendsCAt k l (fun i y => ∫ t in a y..b y, f i (y,t))
      (fun y => ∫ t in a y..b y, g (y,t)) x := by
  let shift (z : E × ℝ) := (z.1, a z.1 + (b z.1 - a z.1)*z.2)
  have hr t (ht : t ∈ I) :
      TendsCAt k l (fun i => f i ∘ shift) (g ∘ shift) (x,t) := by
    have hc : ContDiffAt ℝ k shift (x,t) := contDiffAt_fst.prodMk
      ((ha.comp _ contDiffAt_fst).add (without_expected_type
        ((hb.sub ha).comp (x,t) contDiffAt_fst).mul contDiffAt_snd))
    have ht' : a x + (b x - a x)*t ∈ uIcc (a x) (b x) := by
      rw [mul_comm]
      exact pathTime_mem _ _ ⟨t,ht⟩
    exact hc.tendsCAt.andThen (h _ ht')
  exact ((hb.sub ha).tendsCAt.smul (tends_unitIntegral hk hr)).congr
    (Eventually.of_forall fun z => (rescale_integral (fun t => f z.1 (z.2,t)) _ _).symm)
    (Eventually.of_forall fun y => (rescale_integral (fun t => g (y,t)) _ _).symm)

lemma cd_integral (hk : k ≠ ω) {a b : E → ℝ}
    (ha : ContDiffAt ℝ k a x) (hb : ContDiffAt ℝ k b x)
    (h : ∀ t ∈ uIcc (a x) (b x), ContDiffAt ℝ k g (x,t)) :
    ContDiffAt ℝ k (fun y => ∫ t in a y..b y, g (y,t)) x :=
  (tends_integral (l := pure ()) hk ha hb fun t ht => (h t ht).tendsCAt).contDiffAt

end

/-! ## Smooth slope -/

section

def sl (f : E → F) (p : E × E × ℝ) : F :=
  if p.2.2 = 0 then fderiv ℝ f p.1 p.2.1
  else p.2.2⁻¹ • (f (p.1 + p.2.2 • p.2.1) - f p.1)

lemma sl_self (f : E → F) (x v : E) :
    sl f (x,v,0) = fderiv ℝ f x v := ite_eq_left rfl

lemma smul_sl (f : E → F) (x v : E) (t : ℝ) :
    t • sl f (x,v,t) = f (x + t • v) - f x := by
  by_cases ht : t = 0
  · rw [ht, zero_smul, zero_smul, add_zero, sub_self]
  simp only [sl, ite_eq_right ht, smul_inv_smul₀ ht]

variable [CompleteSpace F] {f : E → F} {x v : E} {t : ℝ}

lemma sl_integral (h : ∀ u ∈ uIcc (0 : ℝ) 1, ContDiffAt ℝ 1 f (x + u • t • v)) :
    sl f (x,v,t) = ∫ u in (0 : ℝ)..1, fderiv ℝ f (x + u • t • v) v := by
  by_cases ht : t = 0
  · simp [ht, sl_self]
  apply smul_right_injective F ht
  dsimp only
  rw [smul_sl, ← intervalIntegral.integral_smul]
  let p (u : ℝ) := x + u • t • v
  let g (u : ℝ) := t • fderiv ℝ f (p u) v
  have hp (u : ℝ) : HasDerivAt p (t • v) u :=
    one_smul ℝ (t • v) ▸ ((hasDerivAt_id u).smul_const (t • v)).const_add x
  have hd u (hu : u ∈ uIcc (0 : ℝ) 1) : HasDerivAt (f ∘ p) (g u) u := by
    unfold g
    rw [← map_smul]
    exact (h _ hu).differentiableAt_one.hasFDerivAt.comp_hasDerivAt u (hp u)
  have hc : ContinuousOn g (uIcc 0 1) := fun u hu =>
    (continuousAt_const.smul
      ((((h _ hu).continuousAt_fderiv one_ne_zero).comp (f := p) (hp u).continuousAt).clm_apply
        continuousAt_const)).continuousWithinAt
  change _ = ∫ u in (0 : ℝ)..1, g u
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]
  simp only [Function.comp_apply, p, zero_smul, one_smul, add_zero]

lemma cd_sl (hk : k ≠ ω) (h : ContDiffAt ℝ (k+1) f x) (v : E) :
    ContDiffAt ℝ k (sl f) (x,v,0) := by
  let p₀ := (x,v,(0 : ℝ))
  let q (z : (E × E × ℝ) × ℝ) := z.1.1 + z.2 • z.1.2.2 • z.1.2.1
  have hq (u) : ContDiffAt ℝ k q (p₀,u) := contDiffAt_fst.fst.add
    (contDiffAt_snd.smul (contDiffAt_fst.snd.snd.smul contDiffAt_fst.snd.fst))
  have hf (u) : ContDiffAt ℝ (k+1) f (q (p₀,u)) := by simpa [q, p₀] using h
  let g := fun z => fderiv ℝ f (q z) z.1.2.1
  have hg (u) : ContDiffAt ℝ k g (p₀,u) :=
    (((hf u).fderiv_right le_rfl).comp _ (hq u)).clm_apply contDiffAt_fst.snd.fst
  refine (cd_integral hk (contDiffAt_const (c := 0)) (contDiffAt_const (c := 1))
    (fun u _ => hg u)).congr_of_eventuallyEq ?_
  have hc : ∀ᶠ p in 𝓝 p₀, ∀ u ∈ uIcc (0 : ℝ) 1, ContDiffAt ℝ 1 f (q (p,u)) :=
    isCompact_uIcc.eventually_all fun u _ => by
      rw [← nhds_prod_eq]
      exact (hq u).continuousAt.eventually (((hf u).of_le le_add_self).eventually (by simp))
  exact hc.mono fun p hp => sl_integral (x := p.1) (v := p.2.1) (t := p.2.2) hp

end

/-! ## Field as a smooth function of the metric jet -/

abbrev Data := Mat 4 4 × ((ℝ × V 4) →L[ℝ] Mat 4 4)

def data (g : Metric) (x : ℝ × V 4) : Data :=
  (lift g x, fderiv ℝ (lift g) x)

def fieldOp (s : Sense) (z : Space × Data) : Space :=
  let v := space (rootRay z.2.1 s z.1.2)
  let u : V 3 := fun i => -readReal z.2.1 s z.1.2
    (z.2.2 (0,frame z.1.1 (Pi.single i 1)))
  (frame z.1.1 v, (2 : ℝ) • cross3 v z.1.2 - u)

lemma Good.field_fieldOp {g : Metric} (h : Good g) (s : Sense) (t : ℝ)
    {x : Space} (hx : x ∈ valid) :
    field g s t x = fieldOp s (x,data g (t,x.1)) := by
  rw [field_eq, vector, h.velocity s t hx, h.gradQ_symbol s t hx]
  rfl

lemma cd_fieldOp (s : Sense) {z : Space × Data} (hg : RootOpen z.2.1) (hx : z.1.2 ≠ 0) :
    ContDiffAt ℝ k (fieldOp s) z := by
  have hv : ContDiffAt ℝ k (fun y => space (rootRay y.2.1 s y.1.2)) z :=
    cd_space (RootOpen.cd_rootRay (x := z) hg s contDiffAt_snd.fst contDiffAt_fst.snd hx)
  have hu : ContDiffAt ℝ k (fun y i => -readReal y.2.1 s y.1.2
      (y.2.2 (0,frame y.1.1 (Pi.single i 1)))) z :=
    contDiffAt_pi.mpr fun _ =>
      (RootOpen.cd_readReal (x := z) hg s contDiffAt_snd.fst contDiffAt_fst.snd hx
        (contDiffAt_snd.snd.clm_apply (contDiffAt_const.prodMk
          (frame_bilin.contDiffAt_comp contDiffAt_fst.fst contDiffAt_const)))).neg
  exact (frame_bilin.contDiffAt_comp contDiffAt_fst.fst hv).prodMk
    (((contDiffAt_const (c := (2 : ℝ))).smul
      (cross_bilin.contDiffAt_comp hv contDiffAt_fst.snd)).sub hu)

lemma data_empty (x : ℝ × V 4) : data empty x = (ESU.eta,0) :=
  Prod.ext rfl (hasFDerivAt_const _ _).fderiv

lemma cd_field_empty (s : Sense) {x : Space} (hx : x ∈ valid) :
    ContDiffAt ℝ k (field empty s 0) x := by
  refine ((cd_fieldOp s (z := (x,ESU.eta,0)) eta_reg.base hx.2).comp
    (f := fun y => (y,ESU.eta,0)) x (contDiffAt_id.prodMk contDiffAt_const)).congr_of_eventuallyEq ?_
  exact (eventually_of_mem (valid_open.mem_nhds hx) (fun _ hy => by
    rw [empty_good.field_fieldOp s 0 hy, data_empty]; rfl))

/-- The basic perturbation, allowing also `f` depending on the parameter. -/
def tint (f : Metric) (ε : ℝ) : Metric := empty + ε • f

lemma tint_zero (f : Metric) : tint f 0 = empty := by rw [tint, zero_smul, add_zero]

lemma tint_pencil (f h : Metric) (ε : ℝ) :
    tint (f + ε • h) ε = pencil f h ε := by
  rw [tint, smul_add, smul_smul, ← sq, ← add_assoc]
  rfl

lemma data_tint (f : Metric) (ε : ℝ) (x : ℝ × V 4) :
    data (tint f ε) x = (ESU.eta,0) + ε • data f x := by
  refine Prod.ext rfl ?_
  change fderiv ℝ (fun y => ESU.eta + (ε • lift f) y) x = 0 + ε • fderiv ℝ (lift f) x
  rw [zero_add, fderiv_const_add, fderiv_const_smul_field, Pi.smul_apply]

/-- Pointwise algebraic part of the divided difference of the field. -/
def kickOf (s : Sense) (p : Space × Data × ℝ) : Space :=
  sl (fieldOp s) ((p.1,ESU.eta,0),(0,p.2.1),p.2.2)

/-- Divided difference of the field. -/
def kick (s : Sense) (f : Metric) (ε t : ℝ) (x : Space) : Space :=
  kickOf s (x,data f (t,x.1),ε)

lemma cd_kickOf (s : Sense) (hk : k ≠ ω) {x : Space} (hx : x.2 ≠ 0) (d : Data) :
    ContDiffAt ℝ k (kickOf s) (x,d,0) :=
  let h := cd_sl hk (cd_fieldOp s (z := (x,ESU.eta,0)) eta_reg.base hx) (0,d)
  h.comp (f := fun p => ((p.1,ESU.eta,0),(0,p.2.1),p.2.2)) (x,d,(0:ℝ))
    ((contDiffAt_fst.prodMk contDiffAt_const).prodMk
      ((contDiffAt_const.prodMk contDiffAt_snd.fst).prodMk contDiffAt_snd.snd))

lemma smul_kick {f : Metric} {ε : ℝ} (hg : Good (tint f ε)) (s : Sense) (t : ℝ)
    {x : Space} (hx : x ∈ valid) :
    ε • kick s f ε t x = field (tint f ε) s t x - field empty s t x := by
  rw [hg.field_fieldOp s t hx, empty_good.field_fieldOp s t hx, data_tint, data_empty,
    kick, kickOf]
  dsimp only
  rw [smul_sl]
  congr 2
  exact Prod.ext (show x + ε • 0 = x by rw [smul_zero, add_zero]) rfl

/-! ## Duhamel -/

/-- Transport a perturbation along an interval. -/
def port (g : Metric) (s : Sense) (x : Args) : Space →L[ℝ] Space :=
  fderiv ℝ (liftFlow g s x.1 x.2.1) x.2.2

lemma cd_port {g : Metric} {s : Sense} {x : Args}
    (h : ContDiffAt ℝ (k+1) (joint g s) x) :
    ContDiffAt ℝ k (port g s) x := by
  have hm : ContDiffAt ℝ (k+1)
      (Function.uncurry (fun y : Args => liftFlow g s y.1 y.2.1)) (x,x.2.2) :=
    h.comp (f := fun z => (z.1.1,z.1.2.1,z.2)) (x,x.2.2)
      (contDiffAt_fst.fst.prodMk (contDiffAt_fst.snd.fst.prodMk contDiffAt_snd))
  exact hm.fderiv contDiffAt_snd.snd le_rfl

namespace Good

variable [FlowTheory] {g h : Metric}

lemma continuousAt_port (hg : Good g) (s : Sense) {x : Args} (hx : x.2.2 ∈ valid) :
    ContinuousAt (port g s) x :=
  (cd_port (k := 0) (by rw [zero_add]; exact hg.cd_joint s _ _ hx)).continuousAt

lemma joint_vertical (hg : Good g) (s : Sense) (a b : ℝ)
    {x : Space} (hx : x ∈ valid) (v : Space) :
    fderiv ℝ (joint g s) (a,b,x) (0,0,v) = port g s (a,b,x) v := by
  have hj := (hg.cd_joint s a b hx).differentiableAt_one
  have hd := hj.hasFDerivAt.comp (f := fun y => (a,b,y)) x
    ((hasFDerivAt_const _ _).prodMk ((hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)))
  exact DFunLike.congr_fun hd.fderiv.symm v

lemma joint_characteristic (hg : Good g) (s : Sense) (a b : ℝ)
    {p : Point} (hp : p.2 ≠ 0) :
    fderiv ℝ (joint g s) (a,b,pack p) (1,0,field g s a (pack p)) = 0 := by
  let c (t : ℝ) := (t,b,pack (flow g s a t p))
  have hd := hg.flow_deriv s a a hp
  rw [hg.flow_self s a hp] at hd
  have hc : HasDerivAt c (1,0,field g s a (pack p)) a :=
    (hasDerivAt_id a).prodMk ((hasDerivAt_const _ _).prodMk hd)
  have he : joint g s ∘ c = fun _ => pack (flow g s a b p) := by
    funext t
    exact (liftFlow_pack ..).trans (congrArg pack (hg.flow_comp s a t b hp))
  have hj := (hg.cd_joint s a b (pack_valid hp)).differentiableAt_one.hasFDerivAt
  have ha : c a = (a,b,pack p) := by unfold c; rw [hg.flow_self s a hp]
  rw [← ha] at hj ⊢
  have ht := hj.comp_hasDerivAt a hc
  rw [he] at ht
  exact ht.unique (hasDerivAt_const _ _)

lemma port_deriv (hg : Good g) (s : Sense) (b : ℝ)
    {t : ℝ} {r : ℝ → ℝ} {p : ℝ → Point} {d : ℝ} {v : Space}
    (hr : HasDerivAt r d t) (hp : HasDerivAt (fun u => pack (p u)) v t)
    (hn : (p t).2 ≠ 0) :
    HasDerivAt (fun u => pack (flow g s (r u) b (p u)))
      (port g s (r t,b,pack (p t)) (v - d • field g s (r t) (pack (p t)))) t := by
  have hx := pack_valid hn
  have hj := (hg.cd_joint s (r t) b hx).differentiableAt_one
  have hd := hj.hasFDerivAt.comp_hasDerivAt (f := fun u => (r u,b,pack (p u))) t
    (hr.prodMk ((hasDerivAt_const _ _).prodMk hp))
  have e (w : Space) : ((d,0,v) : Args) = (0,0,v - d • w) + d • (1,0,w) :=
    Prod.ext (by simp) (Prod.ext (by simp) (sub_add_cancel _ _).symm)
  rw [e (field g s (r t) (pack (p t))), map_add, map_smul, hg.joint_characteristic s _ _ hn,
    smul_zero, add_zero, hg.joint_vertical s _ _ hx] at hd
  simpa only [Function.comp_def, joint, liftFlow_pack] using hd

lemma duhamel (hg : Good g) (hh : Good h) (s : Sense) (a b : ℝ)
    {x : Space} (hn : x.2 ≠ 0) :
    (∫ t in a..b, let y := liftFlow g s a t x
                 port h s (t,b,y) (field g s t y - field h s t y)) =
      liftFlow g s a b x - liftFlow h s a b x := by
  let y (t : ℝ) := liftFlow g s a t x
  let v (t : ℝ) := port h s (t,b,y t) (field g s t (y t) - field h s t (y t))
  have hy t : y t ∈ valid := hg.liftFlow_valid s a t hn
  have hc : Continuous v := continuous_iff_continuousAt.mpr fun t => by
    have cy := (hg.liftFlow_deriv s a t hn).continuousAt
    have cp : ContinuousAt (fun u => port h s (u,b,y u)) t :=
      (hh.continuousAt_port s (x := (t,b,y t)) (hy t)).comp (f := fun u => (u,b,y u))
        (continuousAt_id.prodMk (continuousAt_const.prodMk cy))
    exact cp.clm_apply
      (((hg.cd_field s t (hy t)).continuousAt.comp (f := fun u => (u,y u))
        (continuousAt_id.prodMk cy)).sub
        ((hh.cd_field s t (hy t)).continuousAt.comp (f := fun u => (u,y u))
          (continuousAt_id.prodMk cy)))
  let p t := flow g s a t (unpack x)
  have hp t : (p t).2 ≠ 0 := (hy t).2
  have hd t : HasDerivAt (fun u => pack (flow h s u b (p u))) (v t) t := by
    have hr := hh.port_deriv s b (p := p) (hasDerivAt_id t)
      (hg.flow_deriv s a t hn) (hp t)
    rw [one_smul] at hr
    exact hr
  change (∫ t in a..b, v t) = _
  have ea : p a = unpack x := hg.flow_self s a hn
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    (hc.intervalIntegrable a b), hh.flow_self s b (hp b), ea]
  rfl

end Good

/-- Integrand resolving the divided difference of the flow. -/
def source (s : Sense) (f : Metric) (ε : ℝ) (x : Args) (t : ℝ) : Space :=
  let y := joint (tint f ε) s (x.1,t,x.2.2)
  port empty s (t,x.2.1,y) (kick s f ε t y)

/-- Divided difference of the flow. -/
def changeFlow (s : Sense) (f : Metric) (ε : ℝ) (x : Args) : Space :=
  ∫ t in x.1..x.2.1, source s f ε x t

/-- Divided difference of the velocity. -/
def changeSpeed (s : Sense) (f : Metric) (ε : ℝ) (x : Args) : Space :=
  kick s f ε x.2.1 (joint (tint f ε) s x) +
    sl (field empty s 0) (joint empty s x, changeFlow s f ε x, ε)

section

variable [FlowTheory] {f : Metric} {ε : ℝ} (hg : Good (tint f ε))
  (s : Sense) {x : Args} (hx : x.2.2.2 ≠ 0)
include hg hx

lemma smul_changeFlow :
    ε • changeFlow s f ε x = joint (tint f ε) s x - joint empty s x := by
  rw [changeFlow, ← intervalIntegral.integral_smul]
  refine Eq.trans ?_ (hg.duhamel empty_good s _ _ hx)
  refine intervalIntegral.integral_congr fun t _ => ?_
  dsimp only [source, joint]
  rw [← map_smul, smul_kick hg s t (hg.liftFlow_valid s _ t hx)]

lemma smul_changeSpeed :
    ε • changeSpeed s f ε x = field (tint f ε) s x.2.1 (joint (tint f ε) s x)
      - field empty s x.2.1 (joint empty s x) := by
  have hy : joint (tint f ε) s x ∈ valid := hg.liftFlow_valid s _ _ hx
  rw [changeSpeed, smul_add, smul_kick hg s _ hy, smul_sl, smul_changeFlow hg s hx,
    add_sub_cancel, show field empty s 0 = field empty s x.2.1 by rfl, sub_add_sub_cancel]

end

/-! ## Smooth convergence of Duhamel

Package the small perturbation of the metric as a pair (direction, step).
We'll let the direction and step depend on both an external parameter
and a convergence index. (Typical examples: a pencil, step ε; or
a sequence with step going to zero, no dependence on external parameter.)
-/

section
variable [FlowTheory]

lemma cd_joint_empty (s : Sense) (hk : k ≠ ω) {x : Args} (hx : x.2.2 ∈ valid) :
    ContDiffAt ℝ k (joint empty s) x := by
  have h : k ≤ ∞ := by
    obtain ⟨_,rfl⟩ := WithTop.ne_top_iff_exists.mp hk
    exact WithTop.coe_le_coe.mpr le_top
  exact (empty_good.cd_joint_of s x.1 x.2.1 (WithTop.coe_le_coe.mpr le_top)
    (by simp) (fun _ _ => contDiffAt_const) hx).of_le h

lemma cd_port_empty (s : Sense) (hk : k ≠ ω) {x : Args} (hx : x.2.2 ∈ valid) :
    ContDiffAt ℝ k (port empty s) x :=
  cd_port (cd_joint_empty s (by simpa using hk) hx)

end

lemma rad_joint (g : Metric) (s : Sense) (x : Args) : rad (joint g s x).1 = 1 :=
  rad_eq_one.mpr (flow g s x.1 x.2.1 (unpack x.2.2)).1.2

structure Dye where
  dir : Metric
  step : ℝ

namespace Dye

abbrev metric (d : Dye) := tint d.dir d.step
abbrev sectionMap (d : Dye) (s : Sense) := joint d.metric s
abbrev change (d : Dye) (s : Sense) := changeFlow s d.dir d.step
abbrev changeV (d : Dye) (s : Sense) := changeSpeed s d.dir d.step

structure Tends (k : ℕ∞ω) (l : Filter ι) (d : ι → E → Dye)
    (d₀ : E → Dye) (a : E) : Prop where
  pos : 1 ≤ k
  order : k ≠ ω
  small : (d₀ a).step = 0
  step : TendsCAt (k+1) l (fun i b => (d i b).step) (fun b => (d₀ b).step) a
  dir (x : ℝ × V 4) : rad x.2 = 1 →
    TendsCAt (k+1) l (fun i p => lift (d i p.1).dir p.2)
      (fun p => lift (d₀ p.1).dir p.2) (a,x)
  good : ∀ᶠ z in l ×ˢ 𝓝 a, Good (d z.1 z.2).metric
  good₀ : ∀ᶠ b in 𝓝 a, Good (d₀ b).metric

namespace Tends

variable {d : ι → E → Dye} {d₀ : E → Dye} {a : E}
  (h : Tends k l d d₀ a) (s : Sense)
include h

lemma tends_data {x : ℝ × V 4} (hx : rad x.2 = 1) :
    TendsCAt k l (fun i p => data (d i p.1).dir p.2) (fun p => data (d₀ p.1).dir p.2) (a,x) :=
  ((h.dir x hx).of_le le_self_add).prodMk ((h.dir x hx).fderiv2 le_rfl)

lemma tends_kick {x : Space} (hx : rad x.1 = 1) (hn : x.2 ≠ 0) (t : ℝ) :
    TendsCAt k l (fun i p => kick s (d i p.1).dir (d i p.1).step p.2.1 p.2.2)
      (fun p => kick s (d₀ p.1).dir (d₀ p.1).step p.2.1 p.2.2) (a,t,x) := by
  have hi := tendsCAt_id (l := l) (x := (a,t,x)) (n := k)
  have hd := (hi.fst.prodMk (hi.snd.fst.prodMk hi.snd.snd.fst)).andThen
    (h.tends_data (x := (t,x.1)) hx)
  have hv := hi.snd.snd.prodMk (hd.prodMk (hi.fst.andThen (h.step.of_le le_self_add)))
  have hc : ContDiffAt ℝ k (kickOf s) (x,data (d₀ a).dir (t,x.1),(d₀ a).step) := by
    rw [h.small]
    exact cd_kickOf s h.order hn _
  exact hv.andThen hc.tendsCAt

lemma tends_metric {x : ℝ × V 4} (hx : rad x.2 = 1) :
    TendsCAt (k+1) l (fun i p => lift (d i p.1).metric p.2)
      (fun p => lift (d₀ p.1).metric p.2) (a,x) := by
  have ht := (tendsCAt_id (x := (a,x))).fst.andThen h.step
  have hg := (tendsCAt_fixed (c := ESU.eta)).add (ht.smul (h.dir x hx))
  exact hg

variable [CompleteSpace E] {x : Args}

lemma tends_section (hx : x.2.2 ∈ valid) :
    TendsCAt k l (fun i p => (d i p.1).sectionMap s p.2)
      (fun p => (d₀ p.1).sectionMap s p.2) (a,x) :=
  without_expected_type tends_joint_param
    (g := fun b => (d₀ b).metric) (m := fun i b => (d i b).metric)
    s h.pos h.order h.good₀ h.good (fun _ hy => h.tends_metric hy)
    x.1 x.2.1 hx

variable [FlowTheory]

lemma tends_source (hx : x.2.2 ∈ valid) (t : ℝ) :
    TendsCAt k l (fun i p => source s (d i p.1.1).dir (d i p.1.1).step p.1.2 p.2)
      (fun p => source s (d₀ p.1.1).dir (d₀ p.1.1).step p.1.2 p.2) ((a,x),t) := by
  let y := (d₀ a).sectionMap s (x.1,t,x.2.2)
  have hy : y ∈ valid := h.good₀.self_of_nhds.liftFlow_valid s _ _ hx.2
  have hi := tendsCAt_id (l := l) (x := ((a,x),t)) (n := k)
  have hj := hi.fst.snd
  have hf := (hi.fst.fst.prodMk (hj.fst.prodMk (hi.snd.prodMk hj.snd.snd))).andThen
    (h.tends_section s (x := (x.1,t,x.2.2)) hx)
  have hv := (hi.fst.fst.prodMk (hi.snd.prodMk hf)).andThen
    (h.tends_kick s (x := y) (rad_joint ..) hy.2 t)
  have hp := (hi.snd.prodMk (hj.snd.fst.prodMk hf)).andThen
    (cd_port_empty s h.order (x := (t,x.2.1,y)) hy).tendsCAt
  have hg := hp.clm_apply hv
  exact hg

lemma tends_change (hx : x.2.2 ∈ valid) :
    TendsCAt k l (fun i p => (d i p.1).change s p.2)
      (fun p => (d₀ p.1).change s p.2) (a,x) :=
  without_expected_type tends_integral h.order contDiffAt_snd.fst contDiffAt_snd.snd.fst
    (fun t _ => h.tends_source s hx t)

lemma tends_changeV (hx : x.2.2 ∈ valid) :
    TendsCAt k l (fun i p => (d i p.1).changeV s p.2)
      (fun p => (d₀ p.1).changeV s p.2) (a,x) := by
  let y := (d₀ a).sectionMap s x
  have hy : y ∈ valid := h.good₀.self_of_nhds.liftFlow_valid s _ _ hx.2
  have hz : joint empty s x ∈ valid := empty_good.liftFlow_valid s _ _ hx.2
  have hi := tendsCAt_id (l := l) (x := (a,x)) (n := k)
  have hv := (hi.fst.prodMk (hi.snd.snd.fst.prodMk (h.tends_section s hx))).andThen
    (h.tends_kick s (x := y) (rad_joint ..) hy.2 x.2.1)
  have hf := hi.snd.andThen (cd_joint_empty s h.order hx).tendsCAt
  have hp := hf.prodMk ((h.tends_change s hx).prodMk (hi.fst.andThen (h.step.of_le le_self_add)))
  have hc : ContDiffAt ℝ k (sl (field empty s 0))
      (joint empty s x, (d₀ a).change s x, (d₀ a).step) := by
    rw [h.small]
    exact cd_sl h.order (cd_field_empty s hz) _
  have hg := hv.add (hp.andThen hc.tendsCAt)
  exact hg

end Tends
end Dye

end

/-!
# Proof of short-leg estimates

To obtain linear bounds through the top order, we use the Duhamel
comparison: integrate the defect in the equation along the perturbed
flow but push the defect with the **empty** linearized map. Thus
we can afford to take derivatives even of this last factor. The
`TendsCAt` argument is just above; we specialize here and extract the
quantitative estimates on compacta. For legs centered on an arbitrary
section apply this argument to time-translates of the metric (always
scaling the perturbation by a multiple of `ε`).
-/

/-! ## Pointwise jet bounds and filters -/

variable {ι E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {l : Filter ι} {k : ℕ}

/-- Filter from a decreasing (as radius decreases) family of predicates. -/
@[expose] public def fine {X : Type*} (p : ℝ → X → Prop) (hp : Monotone p) : Filter X where
  sets := {s | ∃ δ : ℝ, 0 < δ ∧ ∀ x, p δ x → x ∈ s}
  univ_sets := ⟨1, zero_lt_one, fun _ _ => trivial⟩
  sets_of_superset := fun ⟨δ,h,he⟩ hs => ⟨δ,h,fun x hx => hs (he x hx)⟩
  inter_sets := fun ⟨_,ha,h⟩ ⟨_,hb,h'⟩ =>
    ⟨_, lt_min ha hb, fun x hx => ⟨h x (hp (min_le_left ..) x hx),
      h' x (hp (min_le_right ..) x hx)⟩⟩

public section

lemma fine_eventually {p : ℝ → ι → Prop} (hp : Monotone p) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ i in fine p hp, p δ i :=
  ⟨δ,hδ,fun _ hi => hi⟩

structure JetOK (k : ℕ) (f : E → F) (x : E) (C : ℝ) : Prop where
  cd : ContDiffAt ℝ k f x
  le : jnorm k f x ≤ C

namespace JetOK

variable {f g : E → F} {x : E} {C D : ℝ}

lemma norm (h : JetOK k f x C) : ‖f x‖ ≤ C :=
  (norm_le_jnorm ..).trans h.le

lemma mono (h : JetOK k f x C) (hle : C ≤ D) : JetOK k f x D :=
  ⟨h.cd,h.le.trans hle⟩

lemma congr (h : JetOK k f x C) (he : g =ᶠ[𝓝 x] f) : JetOK k g x C :=
  ⟨h.cd.congr_of_eventuallyEq he, le_of_eq_of_le (jnorm_congr he) h.le⟩

lemma add (hf : JetOK k f x C) (hg : JetOK k g x D) : JetOK k (f + g) x (C + D) :=
  ⟨hf.cd.add hg.cd, (jnorm_add hf.cd hg.cd).trans (add_le_add hf.le hg.le)⟩

lemma smul (h : JetOK k f x C) (a : ℝ) : JetOK k (a • f) x (|a| * C) :=
  ⟨(contDiffAt_const (c := a)).smul h.cd, le_of_eq_of_le (jnorm_const_smul a h.cd)
    (mul_le_mul_of_nonneg_left h.le (abs_nonneg _))⟩

lemma shift {a : E} (h : JetOK k f (x+a) C) : JetOK k (fun y => f (y+a)) x C :=
  ⟨h.cd.comp (f := (· + a)) x (contDiffAt_id.add contDiffAt_const),
    le_of_eq_of_le (jnorm_comp_add_right ..) h.le⟩

lemma eventual {u : ι → E → F} (h : TendsCAt k l u f x) (hc : jnorm k f x < C) :
    ∀ᶠ z in l ×ˢ 𝓝 x, JetOK k (u z.1) z.2 C := by
  have he : ∀ᶠ z in l ×ˢ 𝓝 x, ∀ m ∈ Iic k, ‖iteratedFDeriv ℝ m (u z.1) z.2‖ ≤ C :=
    (finite_Iic k).eventually_all.mpr fun m hm =>
      (h.tendsto_jet m (Nat.cast_le.mpr hm)).norm.eventually
        (ge_mem_nhds ((iteratedFDeriv_le_jnorm hm).trans_lt hc))
  exact ((h.eventually_contDiffAt le_rfl (by simp)).and he).mono
    fun _ hz => ⟨hz.1,jnorm_le_iff.mpr hz.2⟩

lemma tends_zero {u : ι → E → F}
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ z in l ×ˢ 𝓝 x, JetOK k (u z.1) z.2 ε) :
    TendsCAt k l u 0 x where
  contDiffAt := contDiffAt_const
  eventually_contDiffAt hk _ := (h 1 zero_lt_one).mono fun _ hz => hz.cd.of_le hk
  tendsto_jet m hm := Metric.tendsto_nhds.mpr fun ε hε =>
    (h _ (half_pos hε)).mono fun z hz => by
      rw [iteratedFDeriv_zero, Pi.zero_apply, dist_zero_right]
      exact (jnorm_le_iff.mp hz.le m (Nat.cast_le.mp hm)).trans_lt (half_lt_self hε)

end JetOK

/-- Uniform lifted jet bound through order `k` on the standard annulus. -/
@[expose] def Thin (k : ℕ) (f : Metric) (C : ℝ) : Prop :=
  ∀ x : ℝ × V 4, 1/2 ≤ rad x.2 → rad x.2 ≤ 2 → JetOK k (lift f) x C

namespace Thin

variable {f : Metric} {A B : ℝ}

lemma mono (h : Thin k f A) (hle : A ≤ B) : Thin k f B :=
  fun x hx hx' => (h x hx hx').mono hle

lemma norm (h : Thin k f A) (x : ESU) : ‖f x‖ ≤ A := by
  rw [← lift_incl f x]
  have he : rad (incl x).2 = 1 := rad_eq_one.mpr x.2.2
  exact (h _ (by rw [he]; norm_num) (by rw [he]; norm_num)).norm

lemma smul (h : Thin k f A) (a : ℝ) : Thin k (a • f) (|a| * A) :=
  fun x hx hx' => (h x hx hx').smul a

lemma of_small (hr : f.Regular k) (hs : Small f k A) : Thin k (f - empty) A :=
  fun x hx hx' =>
    let hn : x.2 ≠ 0 := rad_pos_iff.mp (lt_of_lt_of_le (by norm_num) hx)
    ⟨(hr.cd x hn).sub (contDiffAt_const (c := ESU.eta)), hs x hx hx'⟩

lemma tends {u : ι → Metric}
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, Thin k (u i) ε) {x : ℝ × V 4} (hx : rad x.2 = 1) :
    TendsCAt k l (fun i => lift (u i)) 0 x := by
  refine JetOK.tends_zero fun ε hε => ?_
  have he : ∀ᶠ y in 𝓝 x, rad y.2 ∈ Icc (1/2) 2 :=
    (continuous_rad.comp continuous_snd).continuousAt.eventually
      (Icc_mem_nhds (show 1/2 < rad x.2 by rw [hx]; norm_num)
        (show rad x.2 < 2 by rw [hx]; norm_num))
  exact ((tendsto_fst.eventually (h ε hε)).and (tendsto_snd.eventually he)).mono
    fun z hz => hz.1 z.2 hz.2.1 hz.2.2

end Thin

/-! ## Time translation -/

/-- Read `g` with a new time origin. -/
@[expose] def later (g : Metric) (c : ℝ) (x : ESU) : Mat 4 4 := g (x.1+c,x.2)

lemma lift_later (g : Metric) (c : ℝ) :
    lift (later g c) = fun y => lift g (y + (c,0)) := by
  funext y
  simp only [lift, later, Prod.snd_add, Prod.fst_add, add_zero]

lemma Thin.later {g : Metric} {A : ℝ} (h : Thin k g A) (c : ℝ) :
    Thin k (later g c) A := by
  intro x hx hx'
  rw [lift_later]
  refine JetOK.shift (h _ ?_ ?_)
  · rwa [Prod.snd_add, add_zero]
  · rwa [Prod.snd_add, add_zero]

lemma Metric.Regular.later {g : Metric} {n : ℕ∞ω} (h : g.Regular n) (c : ℝ) :
    Metric.Regular (later g c) n where
  symm _ := h.symm _
  cd x hx := by
    rw [lift_later]
    exact (h.cd (x+(c,0)) (by rwa [Prod.snd_add, add_zero])).comp (f := (· + (c,0))) x
      (contDiffAt_id.add contDiffAt_const)

namespace Good

variable {g : Metric} (hg : Good g)
include hg

lemma good_later (c : ℝ) : Good (later g c) where
  reg _ := hg.reg _
  cd := (hg.regular.later c).cd

variable [FlowTheory]

lemma flow_later (c : ℝ) (s : Sense) (a b : ℝ) {p : Point} (hp : p.2 ≠ 0) :
    flow (later g c) s a b p = flow g s (a+c) (b+c) p :=
  (hg.good_later c).flow_shift hg s _ _ c hp fun _ _ _ => rfl

lemma joint_later (c : ℝ) (s : Sense) {x : Args} (hx : x.2.2.2 ≠ 0) :
    joint g s x = joint (later g c) s (x + (-c,-c,0)) := by
  simp only [joint, Prod.fst_add, Prod.snd_add, add_zero, liftFlow_eq]
  rw [hg.flow_later c s _ _ hx, neg_add_cancel_right, neg_add_cancel_right]

lemma speed_later (c : ℝ) (s : Sense) {x : Args} (hx : x.2.2.2 ≠ 0) :
    speed g s x = speed (later g c) s (x + (-c,-c,0)) := by
  have he : field g s x.2.1 = field (later g c) s (x.2.1 + -c) :=
    field_congr s fun q => by simp only [later, neg_add_cancel_right]
  rw [speed, speed, hg.joint_later c s hx, he]
  rfl

end Good

lemma compact_uniform_bound {X : Type*} [PseudoMetricSpace X] {K : Set X} (hk : IsCompact K)
    {p : ℝ → ι → X → Prop}
    (h : ∀ x ∈ K, ∀ᶠ z in atTop ×ˢ l ×ˢ 𝓝 x, p z.1 z.2.1 z.2.2) :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∀ᶠ i in l,
      ∀ x ∈ K, ∀ y, dist y x ≤ δ → p C i y := by
  have he : ∀ᶠ z in (atTop ×ˢ l) ×ˢ 𝓝ˢ K, p z.1.1 z.1.2 z.2 :=
    hk.mem_prod_nhdsSet_of_forall (fun x hx => tendsto_prodAssoc.eventually (h x hx))
  obtain ⟨C,hc,hC⟩ :=
    ((eventually_gt_atTop (0:ℝ)).and (tendsto_prodAssoc_symm.eventually he).curry).exists
  obtain ⟨_,ha,_,hb,hab⟩ := mem_prod_iff.mp hC
  obtain ⟨δ,hδ,hd⟩ := (Metric.hasBasis_nhdsSet_cthickening hk).mem_iff.mp hb
  exact ⟨C,δ,hc,hδ,eventually_of_mem ha fun i hi x hx y hy =>
    @hab (i,y) ⟨hi,hd (Metric.mem_cthickening_of_dist_le _ _ _ _ hx hy)⟩⟩

lemma JetOK.top {u : ι → E → F} {f : E → F} {x : E} (h : TendsCAt k l u f x) :
    ∀ᶠ z in atTop ×ˢ l ×ˢ 𝓝 x, JetOK k (u z.2.1) z.2.2 z.1 := by
  obtain ⟨C,hc⟩ := exists_gt (jnorm k f x)
  filter_upwards [tendsto_fst.eventually (eventually_ge_atTop C),
    tendsto_snd.eventually (JetOK.eventual h hc)] with z hle hz using hz.mono hle

lemma band_compact (r R : ℝ) : IsCompact {x | band r R x} := by
  have h {n : ℕ} : IsCompact {q : V n | rad q ∈ Icc r R} :=
    (isCompact_rad_le R).of_isClosed_subset (isClosed_Icc.preimage continuous_rad)
      (fun _ h => h.2)
  have he : {x | band r R x} =
      {q | rad q ∈ Icc r R} ×ˢ {p | rad p ∈ Icc r R} :=
    Set.ext fun _ => ⟨fun h => ⟨h.1,h.2⟩,fun h => ⟨h.1,h.2⟩⟩
  exact he.symm ▸ (h.prod h)

end

/-! ## Centered estimates -/

namespace Short

def Tiny (k : ℕ) (δ : ℝ) (d : Dye) : Prop :=
  Thin (k+1) d.dir δ ∧ |d.step| ≤ δ ∧ Good d.metric

lemma tiny_mono (k) : Monotone (Tiny k) :=
  fun _ _ h _ hd => ⟨hd.1.mono h,hd.2.1.trans h,hd.2.2⟩

def tiny (k : ℕ) : Filter Dye := fine _ (tiny_mono k)

lemma tiny_eventually (k : ℕ) {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ d in tiny k, Tiny k δ d :=
  fine_eventually _ hδ

lemma tends (hk : 1 ≤ k) :
    Dye.Tends k (tiny k) (fun d _ => d) (fun _ => ⟨0,0⟩) (0 : ℝ) where
  pos := by exact_mod_cast hk
  order := by simp
  small := rfl
  step := tendsCAt_const (Metric.tendsto_nhds.mpr fun ε hε =>
    (tiny_eventually k (half_pos hε)).mono fun d hd => by
      rw [dist_zero_right]
      exact hd.2.1.trans_lt (half_lt_self hε))
  dir x hx := by
    rw [← Nat.cast_add_one]
    have h := Thin.tends (fun _ hε => (tiny_eventually k hε).mono fun _ hd => hd.1) hx
    exact (tendsCAt_id (x := ((0:ℝ),x))).snd.andThen h
  good := tendsto_fst.eventually ((tiny_eventually k zero_lt_one).mono fun _ hd => hd.2.2)
  good₀ := Eventually.of_forall fun _ => by
    change Good (tint _ 0)
    rw [tint_zero]
    exact empty_good

structure Four (k : ℕ) (C : ℝ) (d : Dye) (x : Args) (s : Sense) : Prop where
  valid : x.2.2 ∈ valid
  flow : JetOK k (joint empty s) x C
  speed : JetOK k (speed empty s) x C
  change : JetOK k (d.change s) x C
  changeV : JetOK k (d.changeV s) x C

variable [FlowTheory]

lemma four (hk : 1 ≤ k) {x : Args} (hx : x.2.2 ∈ valid) :
    ∀ᶠ z in atTop ×ˢ tiny k ×ˢ 𝓝 x, ∀ s, Four k z.1 z.2.1 z.2.2 s := by
  refine eventually_all.mpr fun s => ?_
  have hv : ∀ᶠ y in 𝓝 x, y.2.2 ∈ Ray.valid := continuousAt_snd.snd.eventually (valid_open.mem_nhds hx)
  have hj := cd_joint_empty (k := k) s (by simp) hx
  have hy : joint empty s x ∈ valid := empty_good.liftFlow_valid s _ _ hx.2
  have hs : ContDiffAt ℝ k (speed empty s) x :=
    without_expected_type (cd_field_empty s hy).comp (f := joint empty s) x hj
  have hi := ((contDiffAt_const (c := (0 : ℝ))).prodMk contDiffAt_id).tendsCAt
    (l := tiny k) (n := k) (x := x)
  have hd := tends hk
  filter_upwards [tendsto_snd.eventually (tendsto_snd.eventually hv),
    JetOK.top hj.tendsCAt, JetOK.top hs.tendsCAt,
    JetOK.top (hi.andThen (hd.tends_change s hx)), JetOK.top (hi.andThen (hd.tends_changeV s hx))]
    with z hz fj fs fc fv using ⟨hz,fj,fs,fc,fv⟩

structure Local (k : ℕ) (C D : ℝ) (g : Metric) (x : Args) (s : Sense) : Prop where
  valid : x.2.2 ∈ valid
  flow₀ : JetOK k (joint empty s) x C
  speed₀ : JetOK k (speed empty s) x C
  flow : JetOK k (joint g s - joint empty s) x D
  speed : JetOK k (speed g s - speed empty s) x D

variable {C D : ℝ} {x : Args} {s : Sense}

lemma Four.local_estimate {d : Dye} (hg : Good d.metric) (h : Four k C d x s) :
    Local k C (|d.step| * C) d.metric x s := by
  have hv : ∀ᶠ y in 𝓝 x, y.2.2 ∈ Ray.valid :=
    continuousAt_snd.snd.eventually (valid_open.mem_nhds h.valid)
  exact ⟨h.valid,h.flow,h.speed,
    (h.change.smul _).congr (hv.mono fun _ hy => (smul_changeFlow hg s hy.2).symm),
    (h.changeV.smul _).congr (hv.mono fun _ hy => (smul_changeSpeed hg s hy.2).symm)⟩

lemma Local.pull {g : Metric} (hg : Good g) (c : ℝ)
    (h : Local k C D (later g c) (x + (-c,-c,0)) s) :
    Local k C D g x s := by
  have hx := h.valid
  simp only [Prod.snd_add, add_zero] at hx
  have hv : ∀ᶠ y in 𝓝 x, y.2.2 ∈ Ray.valid :=
    continuousAt_snd.snd.eventually (valid_open.mem_nhds hx)
  exact ⟨hx,
    h.flow₀.shift.congr (hv.mono fun _ hy => empty_good.joint_later c s hy.2),
    h.speed₀.shift.congr (hv.mono fun _ hy => empty_good.speed_later c s hy.2),
    h.flow.shift.congr (hv.mono fun _ hy => congrArg₂ (· - ·)
      (hg.joint_later c s hy.2) (empty_good.joint_later c s hy.2)),
    h.speed.shift.congr (hv.mono fun _ hy => congrArg₂ (· - ·)
      (hg.speed_later c s hy.2) (empty_good.speed_later c s hy.2))⟩

variable {T r R : ℝ}

/-- Uniform local estimate on a whole neighborhood of the short legs. -/
lemma uniform_local (hk : 1 ≤ k) (T r R : ℝ) (hr : 0 < r) :
    ∃ C δ η : ℝ, 0 < C ∧ 0 < δ ∧ 0 < η ∧ η ≤ 1 ∧ ∀ d, Tiny k η d →
      ∀ x ∈ legs T r R, ∀ y, dist y x ≤ δ → ∀ s, Local k C (|d.step| * C) d.metric y s := by
  let K : Set Args := {0} ×ˢ (Icc (-T) T ×ˢ {z | band r R z})
  have hK : IsCompact K :=
    isCompact_singleton.prod (isCompact_Icc.prod (band_compact r R))
  have hv : ∀ x ∈ K, x.2.2 ∈ valid := fun x hx => band.valid hx.2.2 hr
  obtain ⟨C,δ,hC,hδ,ε,hε,he⟩ := compact_uniform_bound hK
    (p := fun C d x => ∀ s, Four k C d x s) (fun x hx => four hk (hv x hx))
  refine ⟨C,δ,min ε 1,hC,hδ,lt_min hε zero_lt_one,min_le_right .., ?_⟩
  intro d hd x hx y hy s
  have hd' := tiny_mono k (min_le_left _ _) d hd
  let d' : Dye := ⟨later d.dir x.1,d.step⟩
  have hg : Good d'.metric := hd'.2.2.good_later _
  have hw : Tiny k ε d' := ⟨hd'.1.later _,hd'.2.1,hg⟩
  let v : Args := (-x.1,-x.1,0)
  have hmem : x + v ∈ K := by
    simp only [K, v, mem_prod, Prod.fst_add, mem_singleton_iff, Prod.snd_add, add_zero]
    exact ⟨add_neg_cancel _, abs_le.mp hx.1, hx.2⟩
  have hm := he d' hw _ hmem (y+v) (by rwa [dist_add_right]) s
  exact Local.pull hd.2.2 x.1 (hm.local_estimate hg)

omit [FlowTheory] in
lemma toBounds {f : Args → Space} {δ : ℝ} (hk : 1 ≤ k) (hδ : 0 < δ) (hc : 0 ≤ C)
    (h : ∀ x ∈ legs T r R, ∀ y, dist y x ≤ δ → JetOK k f y C) :
    Bounds f k T r R (max 1 (2/δ) * C) := by
  let L := max 1 (2/δ)
  have hle : C ≤ L * C := le_mul_of_one_le_left hc (le_max_left ..)
  have hj x hx := h x hx x (by rw [dist_self]; exact hδ.le)
  refine ⟨fun hx => (hj _ hx).cd, fun hx => (hj _ hx).le.trans hle, ?_⟩
  intro x y hx hy
  by_cases he : dist x y ≤ δ
  · have hk' : (k : ℕ∞ω) ≠ 0 := by exact_mod_cast (Nat.ne_zero_of_lt hk)
    exact (convex_closedBall y δ).norm_image_sub_le_of_norm_fderiv_le
      (fun z hz => (h y hy z hz).cd.differentiableAt hk')
      (fun z hz => (fderiv_le_jnorm hk).trans ((h y hy z hz).le.trans hle))
      (Metric.mem_closedBall_self hδ.le) he
  · have hh : 2 ≤ L * ‖x-y‖ := by
      rw [← dist_eq_norm]
      exact ((div_le_iff₀ hδ).mp (le_max_right ..)).trans (mul_le_mul_of_nonneg_left
        (le_of_not_ge he) (zero_le_one.trans (le_max_left ..)))
    refine (norm_sub_le ..).trans ((add_le_add (hj _ hx).norm (hj _ hy).norm).trans ?_)
    rw [← two_mul, mul_right_comm]
    exact mul_le_mul_of_nonneg_right hh hc

lemma quantitative (hk : 1 ≤ k) (T r R : ℝ) (hr : 0 < r) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ (g : Metric), Good g → g.Regular ((k:ℕ∞ω) + 1) →
      ∀ ε : ℝ, 0 < ε → ε < B → Small g (k+1) ε → Estimates g k T r R A (A*ε) := by
  obtain ⟨C,δ,η,hC,hδ,hη,hη',hu⟩ := uniform_local hk T r R hr
  let L := max 1 (2/δ)
  have hL : 0 < L := zero_lt_one.trans_le (le_max_left ..)
  let A := max (L * (C + C)) (L*C/η)
  have hA : L * (C + C) ≤ A := le_max_left ..
  refine ⟨A, η * η, (mul_pos hL (add_pos hC hC)).trans_le hA, mul_pos hη hη, ?_⟩
  intro g hg hr' ε hε hε' hs
  let a := ε / η
  have ha : 0 < a := div_pos hε hη
  have ha' : a ≤ η := (div_le_iff₀ hη).mpr hε'.le
  have he : η * a = ε := mul_div_cancel₀ _ hη.ne'
  let d : Dye := ⟨a⁻¹ • (g-empty), a⟩
  have hd : d.metric = g := by
    change empty + a • a⁻¹ • _ = _
    rw [smul_inv_smul₀ ha.ne', add_sub_cancel]
  have hf : Tiny k η d := by
    rw [← Nat.cast_add_one] at hr'
    refine ⟨((Thin.of_small hr' hs).smul a⁻¹).mono ?_,
      (abs_of_pos ha).le.trans ha', hd.symm ▸ hg⟩
    rw [abs_of_pos (inv_pos.mpr ha), ← he, mul_comm η, inv_mul_cancel_left₀ ha.ne']
  have hj := hu d hf
  rw [hd, show |d.step| = a from abs_of_pos ha] at hj
  have hC' := mul_nonneg ha.le hC.le
  have hi : L * (a*C + C) ≤ A :=
    le_trans (mul_le_mul_of_nonneg_left (add_le_add_left
      (mul_le_of_le_one_left hC.le (ha'.trans hη')) _) hL.le) hA
  have hi' : L * (a*C) ≤ A*ε := by
    rw [show L * (a*C) = L*C/η * ε by dsimp [a]; ring]
    exact mul_le_mul_of_nonneg_right (le_max_right ..) hε.le
  refine ⟨fun s => (toBounds hk hδ (add_nonneg hC' hC.le) ?_).mono hi,
    fun s => (toBounds hk hδ (add_nonneg hC' hC.le) ?_).mono hi,
    fun s => (toBounds hk hδ hC' (fun _ hx _ hy => (hj _ hx _ hy s).flow)).mono hi',
    fun s => (toBounds hk hδ hC' (fun _ hx _ hy => (hj _ hx _ hy s).speed)).mono hi'⟩
  · intro x hx y hy
    simpa only [sub_add_cancel] using (hj x hx y hy s).flow.add (hj x hx y hy s).flow₀
  · intro x hx y hy
    simpa only [sub_add_cancel] using (hj x hx y hy s).speed.add (hj x hx y hy s).speed₀

end Short

/-! ## Thin bounds from either piece -/

section

variable {f g h : E → F} {x : E}

public lemma frequently_choice
    (hf : ContDiffAt ℝ k f x) (hg : ContDiffAt ℝ k g x)
    (he : ∀ᶠ y in 𝓝 x, f y = g y ∨ f y = h y) :
    (∃ᶠ y in 𝓝 x, f =ᶠ[𝓝 y] g) ∨ (∃ᶠ y in 𝓝 x, f =ᶠ[𝓝 y] h) := by
  by_cases hfg : f =ᶠ[𝓝 x] g
  · exact .inl (eventually_eventually_nhds.mpr hfg).frequently
  right
  have hcd := (hf.eventually (by simp)).and (hg.eventually (by simp))
  refine ((not_eventually.mp hfg).and_eventually
    (hcd.and (eventually_eventually_nhds.mpr he))).mono ?_
  rintro y ⟨hne,⟨h₁,h₂⟩,hy⟩
  have ha := (h₁.continuousAt.sub h₂.continuousAt).eventually_ne
    (sub_ne_zero.mpr hne)
  exact (hy.and ha).mono fun _ hz => hz.1.resolve_left (sub_ne_zero.mp hz.2)

public lemma JetOK.choice {C : ℝ} (hf : ContDiffAt ℝ k f x)
    (hg : JetOK k g x C) (hh : JetOK k h x C)
    (he : ∀ᶠ y in 𝓝 x, f y = g y ∨ f y = h y) :
    JetOK k f x C := by
  refine ⟨hf, jnorm_le_iff.mpr fun m hm => ?_⟩
  have claim {j : E → F} (hj : JetOK k j x C) (hq : ∃ᶠ y in 𝓝 x, f =ᶠ[𝓝 y] j) :
      ‖iteratedFDeriv ℝ m f x‖ ≤ C := by
    have hk : (m : ℕ∞ω) ≤ k := Nat.cast_le.mpr hm
    rw [tendsto_nhds_unique_of_frequently_eq (hf.continuousAt_iteratedFDeriv hk)
      (hj.cd.continuousAt_iteratedFDeriv hk)
      (hq.mono fun _ hy => (hy.iteratedFDeriv ℝ m).eq_of_nhds)]
    exact (jnorm_le_iff.mp hj.le) m hm
  exact (frequently_choice hf hg.cd he).elim (claim hg) (claim hh)

end

open Ultra

lemma close_jet {g : Hy Metric} (h : CloseSmooth g) (k : ℕ) (ε : ℝ) (hε : 0 < ε) :
    Ev (Thin k (g - empty) ε) := by
  have hu := (finite_Iic k).eventually_all.mpr fun m _ => h.small m ε hε
  filter_upwards [h.smooth, hu] with i hs hb
  intro x hx hx'
  have hn : x.2 ≠ 0 := rad_pos_iff.mp (lt_of_lt_of_le (by norm_num) hx)
  have hk : (k : ℕ∞ω) ≤ ∞ := by rw [← WithTop.coe_natCast]; exact WithTop.coe_le_coe.mpr le_top
  exact ⟨((hs x hn).of_le hk).sub (contDiffAt_const (c := ESU.eta)),
    jnorm_le_iff.mpr fun m hm => (hb m hm x hx hx').le⟩

public theorem makeShortTheory [FlowTheory] : ShortTheory where
  quantitative _ hk := Short.quantitative hk
  small {g} h ε hε := by
    obtain ⟨f,hf,hn⟩ := h.north
    obtain ⟨j,hj,hs⟩ := h.south
    filter_upwards [h.good, close_jet hf 2 ε hε, close_jet hj 2 ε hε, hn, hs]
      with i hg hb hb' hn' hs'
    intro x hx hx'
    refine (JetOK.choice ?_ (hb x hx hx') (hb' x hx hx') ?_).le
    · exact (hg.cd x (rad_pos_iff.mp (lt_of_lt_of_le (by norm_num) hx))).sub contDiffAt_const
    · apply Eventually.of_forall
      intro y
      rcases le_total 0 (ESU.z (project y)) with hy | hy
      · exact .inl (congrArg (· - ESU.eta) (hn' _ hy))
      · exact .inr (congrArg (· - ESU.eta) (hs' _ hy))

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.WGeo.Ray.makeShortTheory

end

/-!
# Gauge equivariance through the doubled cylinder

Here we prove `GaugeTheory`. We use the characteristic description of ray
trajectories on **extended** phase space. The lift of a gauge to this space
preserves the extended tautological form; since we only require `C²`
regularity of the gauge, this lift need only be `C¹`. The low-regularity
naturality lemma `pull_alt` lets us conclude that we preserve the exterior
derivative nonetheless.
-/

open _root_.Set _root_.Filter Matrix
open scoped Real _root_.ContDiff Topology Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

namespace Cylinder

/-! ## Frame conversion -/

variable {ψ : ESU → ESU} {x : ESU}

lemma incl_frame (x : ESU) (v : V 4) :
    mderiv ESU incl x (ESU.frame x *ᵥ v) = boxFrame x v :=
  ESU.mderiv_incl_fr ..

lemma push_aux (h : CdAt ESU ESU 1 ψ x) (v : V 4) :
    fderiv ℝ (liftMap ψ) (incl x) (boxFrame x v) =
      boxFrame (ψ x) (frJac ESU ESU ESU.frame ESU.coframe ψ x *ᵥ v) := by
  have hd := (cd_liftMap h).differentiableAt_one
  rw [← incl_frame, liftMap, mderiv_lift_aux hd]
  exact ESU.frJac_incl h ESU.frame v

lemma frameJac_eq (h : CdAt ESU ESU 1 ψ x) :
    frameJac ψ x = frJac ESU ESU ESU.frame ESU.coframe ψ x := by
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [frameJac_mulVec, push_aux h, boxCo_boxFrame]

public lemma push_frame (h : CdAt ESU ESU 1 ψ x) (v : V 4) :
    fderiv ℝ (liftMap ψ) (incl x) (boxFrame x v) =
      boxFrame (ψ x) (frameJac ψ x *ᵥ v) := by
  rw [frameJac_eq h, push_aux h]

public lemma cd_of_liftMap {k : ℕ∞ω} (h : ContDiffAt ℝ k (liftMap ψ) (incl x)) :
    CdAt ESU ESU k ψ x :=
  ESU.cdAt_iff_cm_incl.mpr
    (((cm_incl x).postcomp h).congr_of_eventuallyEq
      (Eventually.of_forall fun y => (lift_incl (incl ∘ ψ) y).symm))

lemma cm_frameJac (h : CdAt ESU ESU 2 ψ x) :
    CmAt ESU 1 (frameJac ψ) x := by
  refine (h.frJac ESU.isDFrame ESU.isDFrame le_rfl).congr_of_eventuallyEq ?_
  exact (h.eventually ESU.reg ESU.reg (by decide)).mono fun _ hy =>
    frameJac_eq (hy.of_le (by decide))

lemma mirrorSym : SpatialSym ESU.mirror ESU.mirrorRot mirror where
  cd x := cd_liftMap (ESU.cd_mirror _)
  jac x := by
    rw [frameJac_eq (ESU.cd_mirror _), frJac, Matrix.mul_assoc, ESU.jac_mirror,
      ← Matrix.mul_assoc, ESU.coframe_mul_frame, Matrix.one_mul]
  orth := ESU.mirrorRot_transpose_mul
  time _ := rfl
  dt x v := by rw [ESU.mirrorRot_eq, ESU.spatialBlock_mulVec, vecT_zero]
  action x v := by rw [ESU.mirrorRot_eq, ESU.spatialBlock_mulVec, space_vecT]; rfl

lemma inversionSym : SpatialSym ESU.inversion ESU.mirrorRot inversion where
  cd x := cd_liftMap (ESU.cd_inversion _)
  jac x := by
    rw [frameJac_eq (ESU.cd_inversion _), frJac, Matrix.mul_assoc, ESU.jac_inversion,
      ← Matrix.mul_assoc, ESU.coframe_mul_frame, Matrix.one_mul]
  orth := mirrorSym.orth
  time _ := rfl
  dt := mirrorSym.dt
  action x v := by rw [ESU.mirrorRot_eq, ESU.spatialBlock_mulVec, space_vecT]; rfl

lemma oppositeSym : SpatialSym ESU.opposite (fun _ => 1) opposite where
  cd x := cd_liftMap (ESU.cd_opposite _)
  jac x := by
    rw [frameJac_eq (ESU.cd_opposite _), frJac, Matrix.mul_assoc, ESU.jac_opposite,
      ESU.coframe_mul_frame]
  orth _ := by rw [transpose_one, Matrix.one_mul]
  time _ := rfl
  dt _ _ := by rw [one_mulVec]
  action _ _ := by rw [one_mulVec]; rfl

end Cylinder

@[expose] public section
namespace Extended

/-! ## Extended phase space -/

abbrev Total := ℝ × Space

def event (y : Total) : ESU := (y.1,unit y.2.1)

def view (y v : Total) : V 4 := vecT v.1 (coframe y.2.1 v.2.1)

/-- Extended tautological form. -/
def alpha (g : Metric) (s : Sense) (y : Total) : Total →L[ℝ] ℝ :=
  (tautL y.2).comp (ContinuousLinearMap.snd ℝ _ _) -
    symbol g s y.1 y.2 • ContinuousLinearMap.fst ℝ _ _

def ray (g : Metric) (s : Sense) (y : Total) : Total := (1,field g s y.1 y.2)

def seat (x : ESU) (ξ : V 3) : Total := (x.1,x.2.1,ξ)

variable {y : Total}

lemma event_seat (x : ESU) (ξ : V 3) : event (seat x ξ) = x := project_incl x

lemma valid_seat (x : ESU) {ξ : V 3} (hξ : ξ ≠ 0) : (seat x ξ).2 ∈ valid :=
  ⟨incl_ne x,hξ⟩

lemma fderiv_dir_frame {q : V 4} (hq : q ≠ 0) (v : V 4) :
    fderiv ℝ dir q v = frame (unit q).1 (coframe q v) := by
  rw [← coframe_dir hq, unit_val hq]
  apply Eq.symm
  have hd := rad_eq_one.mp (rad_dir hq)
  apply frame_coframe (rad_pos_iff.mp (by rw [rad_dir hq]; exact zero_lt_one))
  rw [fderiv_dir hq, smul_dotProduct, sub_dotProduct, smul_dotProduct, hd, smul_eq_mul,
    smul_eq_mul, mul_one, dotProduct_comm, sub_self, mul_zero]

lemma tan_event (hy : y.2.1 ≠ 0) (v : Total) :
    HasTan y v (incl ∘ event) (boxFrame (event y) (view y v)) := by
  rw [boxFrame, view, vecT_zero, space_vecT]
  have h := tan_normalize hy v.2
  rw [fderiv_dir_frame hy] at h
  exact (HasTan.id y v).fst.prod ((HasTan.id y v).snd.comp h.fst)

lemma continuousAt_event (hy : y.2.1 ≠ 0) : ContinuousAt event y :=
  (cd_project (k := 1) (y := (y.1,y.2.1)) hy).continuousAt.comp (f := fun z : Total => (z.1,z.2.1))
    (continuousAt_fst.prodMk continuousAt_snd.fst)

lemma alpha_apply (g : Metric) (s : Sense) (y v : Total) :
    alpha g s y v = taut y.2 v.2 - symbol g s y.1 y.2 * v.1 := rfl

lemma alpha_view (g : Metric) (s : Sense) (y v : Total) :
    alpha g s y v = rootCov (g (event y)) s y.2.2 ⬝ᵥ view y v := by
  rw [rootCov, dot_vecT, view, vecT_zero, space_vecT, neg_mul, add_comm, ← sub_eq_add_neg]
  rfl

lemma alpha_seat (g : Metric) (s : Sense) (x : ESU) (ξ : V 3) (v : Total) :
    alpha g s (seat x ξ) v =
      rootCov (g x) s ξ ⬝ᵥ boxCo x (v.1,v.2.1) := by
  rw [alpha_view, event_seat]; rfl

section

variable {g : Metric} (hg : Good g) (s : Sense) (hy : y.2 ∈ valid)
include hg hy

lemma view_ray : view y (ray g s y) = rootRay (g (event y)) s y.2.2 := by
  simp only [view, ray]
  rw [hg.field_velocity s _ hy, coframe_frame hy.1, ← (hg.reg _).base.time_rootRay s hy.2]
  exact vecT_space _

lemma diff_ham :
    DifferentiableAt ℝ (Function.uncurry (symbol g s)) y :=
  (hg.cd_symbol_at s contDiffAt_fst contDiffAt_snd hy).differentiableAt (by decide)

lemma diff_alpha : DifferentiableAt ℝ (alpha g s) y :=
  (((diff_taut hy.1).comp y differentiableAt_snd).clm_comp (differentiableAt_const _)).sub
    ((diff_ham hg s hy).smul (differentiableAt_const _))

local notation "dH" => fderiv ℝ (Function.uncurry (symbol g s)) y

lemma fderiv_alpha (v w : Total) :
    fderiv ℝ (alpha g s) y v w = fderiv ℝ tautL y.2 v.2 w.2 - dH v * w.1 := by
  have ha := (HasTan.of_diff (diff_alpha hg s hy)).clm_apply (.const y v w)
  have ht := ((HasTan.id y v).snd.comp (.of_diff (diff_taut hy.1))).clm_apply (.const y v w.2)
  have hb := (HasTan.of_diff (diff_ham hg s hy)).mul (.const y v w.1)
  have hc := tan_eq ha (ht.sub hb) (Eventually.of_forall fun z => alpha_apply g s z w)
  simpa only [map_zero, mul_zero, zero_add, add_zero] using hc

lemma alt_alpha (v w : Total) :
    alt (alpha g s) y v w = dtaut y.2 v.2 w.2 - dH v * w.1 + dH w * v.1 := by
  rw [alt_apply, fderiv_alpha hg s hy, fderiv_alpha hg s hy,
    ← alt_taut hy.1, alt_apply]
  abel

lemma char_space (v : Space) : alt (alpha g s) y (0,v) (ray g s y) = 0 := by
  have he : dH (0,v) = fderiv ℝ (symbol g s y.1) y.2 v :=
    (((HasTan.const y.2 v y.1).prod (.id _ _)).comp (.of_diff (diff_ham hg s hy))).eq.symm
  rw [alt_alpha hg s hy, he, ray]
  dsimp only
  rw [hg.dtaut_field s _ hy, mul_one, sub_self, mul_zero, add_zero]

lemma char (v : Total) : alt (alpha g s) y v (ray g s y) = 0 := by
  have e : v = ((0,v.2 - v.1 • (ray g s y).2) : Total) + v.1 • ray g s y :=
    Prod.ext ((zero_add (_ * 1)).trans (mul_one _)).symm (sub_add_cancel ..).symm
  rw [e, map_add, map_smul, _root_.add_apply, _root_.smul_apply,
    char_space hg s hy, alt_apply, sub_self, smul_zero, add_zero]

/-- Nondegeneracy testing the momentum slot. -/
lemma vertical_unique {v : Total} (ht : v.1 = 0) (hx : v.2.1 = 0)
    (he : ∀ z : V 3, ∃ w, view y w = vecT 0 z ∧ alt (alpha g s) y w v = 0) :
    v = 0 := by
  refine Prod.ext ht (Prod.ext hx (eq_of_dot (b := 0) ?_))
  intro z
  obtain ⟨w,hv,hd⟩ := he z
  have hw : w.1 = 0 := congrFun hv 0
  have hz := congrArg space hv
  rw [view, space_vecT, space_vecT] at hz
  rw [alt_alpha hg s hy, ht, hw, mul_zero, mul_zero, sub_zero, add_zero, dtaut_swap,
    neg_eq_zero, show v.2 = (0,v.2.2) from Prod.ext hx rfl, dtaut_vertical, hz] at hd
  rw [zero_dotProduct, hd]

end

lemma base_ray_seat {g : Metric} (hg : Good g) (s : Sense)
    (x : ESU) {ξ : V 3} (hξ : ξ ≠ 0) :
    let v := ray g s (seat x ξ)
    (v.1,v.2.1) = boxFrame x (rootRay (g x) s ξ) := by
  simp only [ray]
  rw [hg.field_velocity s _ (valid_seat x hξ), boxFrame,
    (hg.reg _).base.time_rootRay s hξ]
  change (1, frame x.2.1 (space (rootRay (lift g (incl x)) s ξ))) = _
  rw [lift_incl]

lemma view_surj (hy : y.2.1 ≠ 0) : Function.Surjective (view y) :=
  fun z => ⟨(z 0,frame y.2.1 (space z),0),
    by simp only [view, coframe_frame hy, vecT_space]⟩

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {k : ℕ∞ω} {x : E} {G A : E → Mat 4 4} {ξ : E → V 3}
  (s : Sense) (hg : ContDiffAt ℝ k G x) (ha : ContDiffAt ℝ k A x)
  (hp : ContDiffAt ℝ k ξ x) (hr : RootOpen (G x)) (hn : ξ x ≠ 0)
include hg ha hp hr hn

lemma cd_cot (hu : (A x).det ≠ 0) :
    ContDiffAt ℝ k (fun y => cot (G y) (A y) s (ξ y)) x :=
  cd_space ((ha.matrix_inv hu).matrix_transpose.matrix_mulVec (hr.cd_rootCov s hg hp hn))

lemma cd_rate : ContDiffAt ℝ k (fun y => rate (G y) (A y) s (ξ y)) x :=
  contDiffAt_pi.mp (ha.matrix_mulVec (hr.cd_rootRay s hg hp hn)) 0

end

end Extended
end

namespace Extended

/-! ## Lift of a gauge -/

def jet (g : Metric) (s : Sense) (ψ : ESU → ESU) (y : Total) : Total :=
  seat (ψ (event y)) (cot (g (event y)) (frameJac ψ (event y)) s y.2.2)

def speed (g : Metric) (s : Sense) (ψ : ESU → ESU) (y : Total) : ℝ :=
  rate (g (event y)) (frameJac ψ (event y)) s y.2.2

structure Sheet (g h : Metric) (s s' : Sense) (ψ : ESU → ESU) (y : Total) : Prop where
  src : Good g
  tgt : Good h
  ok : y.2 ∈ valid
  gauge : GaugeAt g h ψ (event y)
  sign : 0 < s.val * s'.val * speed g s ψ y

namespace Sheet

variable {g h : Metric} {s s' : Sense} {ψ : ESU → ESU} {y : Total}
  (hy : Sheet g h s s' ψ y)
include hy

local notation "F" => jet g s ψ
local notation "J" => fderiv ℝ F y
local notation "A" => frameJac ψ (event y)

lemma change : ∃ r, Change (g (event y)) (h (ψ (event y))) A r :=
  hy.gauge.change hy.src hy.tgt

lemma cot_ne : cot (g (event y)) A s y.2.2 ≠ 0 :=
  hy.change.elim fun _ hc => hc.cot_ne s hy.ok.2

lemma target : (F y).2 ∈ valid := valid_seat _ hy.cot_ne

lemma cd : CdAt ESU ESU 2 ψ (event y) := Cylinder.cd_of_liftMap hy.gauge.cd

omit hy in
lemma cdEvent {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ESU → E}
    (hn : y.2.1 ≠ 0) (hm : CmAt ESU 1 m (event y)) :
    ContDiffAt ℝ 1 (m ∘ event) y :=
  (cd_lift (y := (y.1,y.2.1)) hm hn).comp (f := fun z : Total => (z.1,z.2.1)) y
    (contDiffAt_fst.prodMk contDiffAt_snd.fst)

lemma cdA : ContDiffAt ℝ 1 (frameJac ψ ∘ event) y :=
  cdEvent hy.ok.1 (Cylinder.cm_frameJac hy.cd)

lemma cdG : ContDiffAt ℝ 1 (g ∘ event) y :=
  ((hy.src.cd (y.1,y.2.1) hy.ok.1).of_le (by decide : (1:ℕ∞ω) ≤ 2)).comp
    (f := fun z : Total => (z.1,z.2.1)) y (contDiffAt_fst.prodMk contDiffAt_snd.fst)

lemma cdF : ContDiffAt ℝ 1 F y := by
  have hb := cdEvent hy.ok.1 ((cm_incl _).comp _ (hy.cd.of_le (by decide)))
  have hξ := cd_cot s hy.cdG hy.cdA contDiffAt_snd.snd (hy.src.reg _).base
    hy.ok.2 (hy.change.elim fun _ hc => hc.det_ne)
  exact hb.fst.prodMk (hb.snd.prodMk hξ)

lemma eventually : ∀ᶠ z in 𝓝 y, Sheet g h s s' ψ z := by
  have hs : ContDiffAt ℝ 1 (speed g s ψ) y :=
    cd_rate s hy.cdG hy.cdA contDiffAt_snd.snd (hy.src.reg _).base hy.ok.2
  have hc := continuousAt_event hy.ok.1
  filter_upwards [hc.eventually (hy.cd.eventually ESU.reg ESU.reg (by decide)),
    hc.eventually hy.gauge.pull.eventually_nhds,
    (continuousAt_const.mul hs.continuousAt).eventually (lt_mem_nhds hy.sign),
    continuousAt_snd.eventually (valid_open.mem_nhds hy.ok)] with z hd hg hpos hok
  exact ⟨hy.src, hy.tgt, hok, ⟨cd_liftMap hd, hg⟩, hpos⟩

lemma base (v : Total) :
    ((J v).1,(J v).2.1) = boxFrame (ψ (event y)) (A *ᵥ view y v) := by
  have h := HasTan.of_diff (v := v) hy.cdF.differentiableAt_one
  have hd := (tan_event hy.ok.1 v).comp
    (.of_diff (hy.gauge.cd.differentiableAt (by decide)))
  have e : ((J v).1,(J v).2.1) =
      fderiv ℝ (liftMap ψ) (incl (event y)) (boxFrame (event y) (view y v)) :=
    tan_eq (h.fst.prod h.snd.fst) hd
      (Eventually.of_forall fun z => (lift_incl (incl ∘ ψ) (event z)).symm)
  rw [e, Cylinder.push_frame (hy.cd.of_le (by decide))]

lemma view_map (v : Total) :
    view (F y) (J v) = A *ᵥ view y v := by
  change boxCo (ψ (event y)) ((J v).1,(J v).2.1) = _
  rw [hy.base, boxCo_boxFrame]

lemma pull (v : Total) :
    alpha h s' (F y) (J v) = alpha g s y v := by
  obtain ⟨r,hc⟩ := hy.change
  rw [alpha_view, hy.view_map, alpha_view]
  conv_lhs =>
    lhs; unfold jet; rw [event_seat]
  dsimp only [seat]
  rw [hc.cov hy.ok.2 hy.sign, hc.cot_pair]

lemma pull_d (v w : Total) :
    alt (alpha h s') (F y) (J v) (J w) = alt (alpha g s) y v w :=
  pull_alt hy.cdF (diff_alpha hy.tgt s' hy.target) (diff_alpha hy.src s hy.ok)
    (hy.eventually.mono fun _ hz => hz.pull) v w

local notation "X" => ray g s y
local notation "X'" => ray h s' (F y)
local notation "ρ" => speed g s ψ y

lemma base_ray_map :
    ((J X).1,(J X).2.1) = ρ • ((X').1,(X').2.1) := by
  obtain ⟨r,hc⟩ := hy.change
  rw [hy.base, view_ray hy.src s hy.ok, hc.ray hy.ok.2 hy.sign,
    boxFrame_smul, ← base_ray_seat hy.tgt s' (ψ (event y)) hy.cot_ne]
  rfl

lemma char_map : J X = ρ • X' := by
  apply sub_eq_zero.mp
  refine vertical_unique hy.tgt s' hy.target
    (sub_eq_zero.mpr (without_expected_type congrArg Prod.fst hy.base_ray_map))
    (sub_eq_zero.mpr (without_expected_type congrArg Prod.snd hy.base_ray_map)) ?_
  intro z
  obtain ⟨v,hv⟩ := view_surj hy.ok.1 (A⁻¹ *ᵥ vecT 0 z)
  refine ⟨J v, ?_, ?_⟩
  · obtain ⟨r,hc⟩ := hy.change
    rw [hy.view_map, hv, mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hc.det_ne),
      one_mulVec]
  · rw [map_sub, map_smul, hy.pull_d, char hy.src s hy.ok,
      char hy.tgt s' hy.target, smul_zero, sub_self]

end Sheet

/-! ## Trajectories -/

variable [FlowTheory] {g h : Metric} {a b : ℝ}

/-- Identify a reparameterized trajectory (no need for monotonicity). -/
lemma of_char (hg : Good g) (s : Sense) (r ρ : ℝ → ℝ) (p : ℝ → Point)
    (hne : ∀ t ∈ uIcc a b, (p t).2 ≠ 0)
    (hd : ∀ t ∈ uIcc a b, HasDerivAt (fun u => (r u,pack (p u)))
      (ρ t • ray g s (r t,pack (p t))) t) :
    flow g s (r a) (r b) (p a) = p b := by
  let f := fun t => pack (flow g s (r t) (r b) (p t))
  have hf (t) (ht : t ∈ uIcc a b) : HasDerivAt f 0 t := by
    have hr : HasDerivAt r (ρ t) t := by
      rw [← mul_one (ρ t)]
      exact (ContinuousLinearMap.fst ℝ ℝ Space).hasFDerivAt.comp_hasDerivAt t (hd t ht)
    have hp : HasDerivAt (fun u => pack (p u)) (ρ t • field g s (r t) (pack (p t))) t :=
      (ContinuousLinearMap.snd ℝ ℝ Space).hasFDerivAt.comp_hasDerivAt t (hd t ht)
    have hh := hg.port_deriv s (r b) hr hp (hne t ht)
    rw [sub_self, map_zero] at hh
    exact hh
  have he := (convex_uIcc a b).norm_image_sub_le_of_norm_deriv_le (C := 0)
    (fun t ht => (hf t ht).differentiableAt) (fun t ht => by rw [(hf t ht).deriv,norm_zero])
    right_mem_uIcc left_mem_uIcc
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at he
  exact (pack_injective he).trans (hg.flow_self s (r b) (hne b right_mem_uIcc))

lemma flow_gauge (hg : Good g) (hh : Good h) (ψ : ESU → ESU)
    (s s' : Sense) (a b : ℝ) {p : Point} (hp : p.2 ≠ 0)
    (he : ∀ t ∈ uIcc a b, GaugeAt g h ψ (t,(flow g s a t p).1))
    (hs : ∀ t ∈ uIcc a b, 0 < s.val * s'.val * gaugeRate g s ψ t (flow g s a t p)) :
    flow h s' (gaugeTime ψ a p) (gaugeTime ψ b (flow g s a b p)) (gaugePt g s ψ a p) =
      gaugePt g s ψ b (flow g s a b p) := by
  let P := fun t => flow g s a t p
  let y : ℝ → Total := fun t => (t,pack (P t))
  let r := fun t => gaugeTime ψ t (P t)
  let q := fun t => gaugePt g s ψ t (P t)
  have eb (t) : event (y t) = (t,(P t).1) := project_incl (t,(P t).1)
  have hy (t) (ht : t ∈ uIcc a b) : Sheet g h s s' ψ (y t) :=
    ⟨hg, hh, pack_valid (hg.flow_ne s a t hp),
      by rw [eb]; exact he t ht, by rw [speed,eb]; exact hs t ht⟩
  have eq (t) : jet g s ψ (y t) = (r t,pack (q t)) := by rw [jet, eb]; rfl
  have hn (t) (ht : t ∈ uIcc a b) : (q t).2 ≠ 0 := by
    have h := (hy t ht).target
    rw [eq] at h
    exact h.2
  have ea : gaugeTime ψ a p = r a := congrArg _ (hg.flow_self s a hp).symm
  have eq' : gaugePt g s ψ a p = q a := congrArg _ (hg.flow_self s a hp).symm
  rw [ea, eq']
  refine of_char hh s' r (fun t => speed g s ψ (y t)) q hn (b := b) ?_
  intro t ht
  simp only [← eq]
  rw [← (hy t ht).char_map]
  exact (hy t ht).cdF.differentiableAt_one.hasFDerivAt.comp_hasDerivAt (f := y) t
    ((hasDerivAt_id t).prodMk (hg.flow_deriv s a t hp))

end Extended

public theorem makeGaugeTheory [FlowTheory] : GaugeTheory where
  incl_frame := Cylinder.incl_frame
  frameJac_eq := Cylinder.frameJac_eq
  mirrorSym := Cylinder.mirrorSym
  inversionSym := Cylinder.inversionSym
  oppositeSym := Cylinder.oppositeSym
  flow_gauge := Extended.flow_gauge

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.WGeo.Ray.makeGaugeTheory

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Ray
