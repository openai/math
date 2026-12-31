module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Fan.Expands
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorGlobalAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSpaceIso
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Fan.Model
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorBilinearSmooth
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Crossing a late slice
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation

set_option autoImplicit false

noncomputable section
section
namespace Physical.Fan
open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix

open Set Filter
open scoped Topology

open scoped Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed
sb_fix_matrix

open Aux

/-! ## Secant argument -/

section
open SmoothBranching.Extensions

variable {ι : Type*} {F : Filter ι}

variable {C : ℝ} {K : Set Label}

lemma slope_le (h : Compatible C K) [F.NeBot]
    {r : ι → ℝ} (hr : ∀ i, 0 ≤ r i)
    {l d} {p q : ι → Label} (hp : Tendsto p F (𝓝 l)) (hq : Tendsto q F (𝓝 l))
    (hd : Tendsto (fun i => r i • (p i - q i)) F (𝓝 d))
    (hk : ∀ᶠ i in F, p i ∈ K ∧ q i ∈ K) :
    d.1.1 ≤ l.2 ⬝ᵥ d.1.2 := by
  have hu := hd.fst_nhds.fst_nhds
  have hz := hd.fst_nhds.snd_nhds
  have ht := (tendsto_dot hq.snd_nhds hz).add
    (tendsto_const_nhds (x := C) |>.mul (tendsto_dot (hp.sub hq).fst_nhds.snd_nhds hz))
  rw [sub_self] at ht
  change Tendsto _ _ (𝓝 (_ + C * (0 ⬝ᵥ _))) at ht
  rw [zero_dotProduct, mul_zero, add_zero] at ht
  apply le_of_tendsto_of_tendsto hu ht
  filter_upwards [hk] with i hi
  refine (mul_le_mul_of_nonneg_left (h _ hi.2 _ hi.1) (hr i)).trans_eq ?_
  rw [cost, rem, mul_add, Prod.smul_fst, Prod.smul_snd, dotProduct_smul, dotProduct_smul,
    smul_eq_mul, smul_eq_mul, mul_left_comm _ C]

lemma Compatible.tangent (h : Compatible C K) [F.NeBot]
    {r : ι → ℝ} (hr : ∀ i, 0 ≤ r i)
    {l d} {p q : ι → Label} (hp : Tendsto p F (𝓝 l)) (hq : Tendsto q F (𝓝 l))
    (hd : Tendsto (fun i => r i • (p i - q i)) F (𝓝 d))
    (hk : ∀ᶠ i in F, p i ∈ K ∧ q i ∈ K) : Tangent C l d := by
  constructor
  · refine le_antisymm (slope_le h hr hp hq hd hk) ?_
    have hd' := hd.neg
    simp only [← smul_neg, neg_sub] at hd'
    have h' := slope_le h hr hq hp hd' (hk.mono fun _ => And.symm)
    change -d.1.1 ≤ l.2 ⬝ᵥ -d.1.2 at h'
    rwa [dotProduct_neg, neg_le_neg_iff] at h'
  · have hz := hd.fst_nhds.snd_nhds
    apply le_of_tendsto_of_tendsto (tendsto_dot hd.snd_nhds hz)
      (tendsto_const_nhds.mul (tendsto_const_nhds.mul (tendsto_dot hz hz)))
    filter_upwards [hk] with i hi
    have h' := h _ hi.1 _ hi.2
    rw [← neg_sub] at h'
    exact mono_smul (monotone_pair (h _ hi.2 _ hi.1) h') (r i)

/-- At a strip parameter P, write R for the rendering of the rays in a
physical chart, g for the frozen metric and A for the linear readout to
the plane. Restrict to parameters whose images lie on a slice (locally
level set of t). If the rays are transverse and we have the strict
infinitesimal estimate, we locally have a non-strict estimate on secants. -/
theorem secant {P : Strip} (h : Compatible C K)
    {R : Strip → V 4} {D : Strip →L[ℝ] V 4} (hR : HasStrictFDerivAt R D P)
    {t : V 4 → V 1} {T : V 4 →L[ℝ] V 1} (ht : HasStrictFDerivAt t T (R P))
    (transverse : T (D (1, 0)) ≠ 0)
    {g : Mat 4 4} {A : Strip →L[ℝ] Ang}
    (lower : ∀ d : Strip, Tangent C P.2 d.2 → d.2 ≠ 0 →
      A d ⬝ᵥ A d < bil g (D d) (D d)) :
    ∀ᶠ z in 𝓝 (P, P), let p := z.1; let q := z.2
      p.2 ∈ K → q.2 ∈ K → t (R p) = t (R q) →
      A (p - q) ⬝ᵥ A (p - q) ≤ bil g (R p - R q) (R p - R q) := by
  dsimp only
  apply ev_ultra
  intro u hu
  refine Ultrafilter.eventually_imp.mpr fun hpK =>
    Ultrafilter.eventually_imp.mpr fun hqK =>
    Ultrafilter.eventually_imp.mpr fun he => ?_
  by_cases hne : ∀ᶠ z in u.toFilter, z.1 ≠ z.2
  swap
  · rw [← Ultrafilter.eventually_not] at hne
    filter_upwards [hne] with z hz
    rw [not_not.mp hz, sub_self, sub_self, map_zero, bil_zero_left, zero_dotProduct]
  let r (z : Strip × Strip) := ‖z.1 - z.2‖⁻¹
  have hunit : ∀ᶠ z in u.toFilter, ‖r z • (z.1 - z.2)‖ = 1 := by
    filter_upwards [hne] with z hz
    change ‖‖z.1 - z.2‖⁻¹ • _‖ = _
    rw [norm_smul, norm_inv, norm_norm]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hz))
  obtain ⟨d, hd1, hd⟩ := unit_lim hunit
  have hp := (tendsto_id.mono_left hu).fst_nhds
  have hq := (tendsto_id.mono_left hu).snd_nhds
  have td : T (D d) = 0 := by
    apply tendsto_nhds_unique_of_eventuallyEq (sec_lim (ht.comp P hR) hp hq hd) tendsto_const_nhds
    filter_upwards [he] with z hz
    change _ • (t (R z.1) - t (R z.2)) = _
    rw [hz, sub_self, smul_zero]
  have dn : d.2 ≠ 0 := by
    intro e
    have ep : d = d.1 • ((1, 0) : Strip) :=
      Prod.ext (mul_one _).symm (e.trans (smul_zero _).symm)
    rw [ep, map_smul, map_smul] at td
    have ed : d = 0 := Prod.ext ((smul_eq_zero.mp td).resolve_right transverse) e
    rw [ed, norm_zero] at hd1
    exact zero_ne_one hd1
  have tan := h.tangent (r := r) (fun _ => inv_nonneg.mpr (norm_nonneg _))
    hp.snd_nhds hq.snd_nhds hd.snd_nhds (hpK.and hqK)
  have hdR := sec_lim hR hp hq hd
  have hdA := (A.continuous.tendsto d).comp hd
  filter_upwards [(tendsto_dot hdA hdA).eventually_lt
    (tendsto_const_nhds.bil hdR hdR) (lower d tan dn)] with z hz
  change A (r z • _) ⬝ᵥ A (r z • _) < bil g (r z • _) (r z • _) at hz
  rw [map_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    bil_smul_left, bil_smul_right, ← mul_assoc, ← mul_assoc, ← sq] at hz
  exact (lt_of_mul_lt_mul_left hz (sq_nonneg _)).le

open Area

variable {N : Mfd 4} {g : Lor N} {R : Strip → N} {A : Strip →L[ℝ] Ang}

variable {S U : Set N}

lemma slice_secant (h : Compatible C K)
    {p} (hp : Steep g R C A p) (slice : Slice g U S) (hS : R p ∈ S) :
    ∀ᶠ z in 𝓝 (p, p), z.1.2 ∈ K → z.2.2 ∈ K → R z.1 ∈ S → R z.2 ∈ S →
      let v := N.chart (R p) (R z.1) - N.chart (R p) (R z.2)
      A (z.1 - z.2) ⬝ᵥ A (z.1 - z.2) ≤ bil (g.mat (R p)) v v := by
  obtain ⟨f, _, tf, ef⟩ := slice.regular _ hS
  obtain ⟨cr, D, dr, hcausal, hd, lower⟩ := hp
  let T := matCL 1 4 (jac N line f (R p))
  have transverse : T (D (1, 0)) ≠ 0 := by
    intro e
    have he : 0 < T (-D (1, 0)) 0 := tf.pos _ hcausal (neg_ne_zero.mpr hd)
    rw [map_neg, e, neg_zero] at he
    exact he.ne rfl
  have near : ∀ᶠ q in 𝓝 p, R q ∈ S →
      inCharts N line f (R p) (f (R p)) (N.chart (R p) (R q)) = line.chart (f (R p)) 0 := by
    filter_upwards [cr.tendsto.eventually ef,
      cr.tendsto.eventually_mem ((N.chart (R p)).open_source.mem_nhds (N.mem _))]
      with y hy hsrc hmem
    rw [inCharts, Function.comp_apply, Function.comp_apply,
      (N.chart _).left_inv hsrc, hy.mp hmem]
  filter_upwards [secant h dr (strict_chart tf.cdAt) transverse lower,
    tendsto_id.fst_nhds.eventually near, tendsto_id.snd_nhds.eventually near]
    with z hz h₁ h₂ k₁ k₂ s₁ s₂
  exact hz k₁ k₂ ((h₁ s₁).trans (h₂ s₂).symm)

open MeasureTheory

/-- An injective compact patch with the infinitesimal certificate gives
a lower bound on slice area. -/
theorem large_of_steep (h : Compatible C K) (slice : Slice g U S)
    {B : Set Strip} (compact : IsCompact B)
    (labels : MapsTo Prod.snd B K)
    (steep : ∀ p ∈ B, Steep g R C A p) (inj : InjOn R B)
    {EH} (maps : MapsTo R B EH)
    {n} (vol : ENNReal.ofReal n ≤ volume (A '' (B ∩ R ⁻¹' S))) :
    Large g n (S ∩ EH) := by
  let D := S ∩ R '' B
  let inv := Function.invFunOn R B
  have ei : LeftInvOn inv R B := inj.leftInvOn_invFunOn
  have lift {x} (hx : x ∈ D) : inv x ∈ B ∧ R (inv x) = x := by
    obtain ⟨p, hp, rfl⟩ := hx.2
    rw [ei hp]
    exact ⟨hp, rfl⟩
  refine ⟨D, ?_, A ∘ inv, ?_, ?_⟩
  · rintro _ ⟨hx, p, hp, rfl⟩
    exact ⟨hx, maps hp⟩
  · apply vol.trans
    apply measure_mono
    rintro _ ⟨p, ⟨hp, hs⟩, rfl⟩
    exact ⟨R p, ⟨hs, p, hp, rfl⟩, congrArg A (ei hp)⟩
  rintro _ ⟨hs, p, hp, rfl⟩
  refine ev_ultra fun u hu => Ultrafilter.eventually_imp.mpr fun h₁ =>
    Ultrafilter.eventually_imp.mpr fun h₂ => ?_
  have back {x : N × N → N} (tx : Tendsto x u (𝓝 (R p))) (hx : ∀ᶠ z in u, x z ∈ D) :
      Tendsto (fun z => inv (x z)) u (𝓝 p) := by
    obtain ⟨q, hq, tq⟩ := compact_lim compact (hx.mono fun _ hz => (lift hz).1)
    have e := tendsto_nhds_unique_of_eventuallyEq ((steep q hq).1.tendsto.comp tq) tx
      (hx.mono fun _ hz => (lift hz).2)
    exact inj hq hp e ▸ tq
  have tp := tendsto_id.mono_left hu
  filter_upwards [((back tp.fst_nhds h₁).prodMk_nhds (back tp.snd_nhds h₂)).eventually
    (slice_secant h (steep p hp) slice hs), h₁, h₂] with z hz hz₁ hz₂
  specialize hz (labels (lift hz₁).1) (labels (lift hz₂).1)
  dsimp only [id_eq] at hz
  rw [(lift hz₁).2, (lift hz₂).2, map_sub] at hz
  exact hz hz₁.1 hz₂.1

end

/-! ## Causal slicing and transfer -/

open SmoothBranching.Lor Area MeasureTheory

variable {N : Mfd 4} {g : Lor N} {EH U S : Set N}
  {R : Strip → N} {A : Strip →L[ℝ] Ang} {b r C : ℝ} {K : Set Label}

lemma test (hr : 0 < r)
    {l : Label} {t : ℝ} (s : Steep (g.scale (r ^ 2)) R C A (-t, l))
    {f : N → ℝ} (w : g.WTimeAt f (R (-t, l))) :
    ∃ d ≥ 0, HasDerivAt (fun y => f (R (-y, l))) d t := by
  obtain ⟨h, D, hd, hc, -⟩ := s
  have hder := hd.hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id t).neg.prodMk (hasDerivAt_const t l))
  rw [show ((-1:ℝ), (0:Label)) = -((1:ℝ), (0:Label)) from Prod.ext rfl (neg_zero.symm),
    map_neg] at hder
  have he := ((strict_chart w.cdAt).hasFDerivAt.comp_hasDerivAt t hder)
  refine ⟨_, w.nonneg _ ((Cone.scale_causal _ (pow_pos hr 2)).mp hc), ?_⟩
  refine ((hasDerivAt_pi.mp he) 0).congr_of_eventuallyEq ?_
  have hm := h.tendsto.comp ((continuous_neg.prodMk continuous_const).tendsto t)
  filter_upwards [hm.eventually_mem ((N.chart (R (-t, l))).open_source.mem_nhds (N.mem _))]
    with y hy
  exact congrArg f ((N.chart _).left_inv hy).symm

section
variable (steep : ∀ p ∈ Ioc 0 b ×ˢ K, Steep (g.scale (r ^ 2)) R C A p)
         (maps : MapsTo R (Ioc 0 b ×ˢ K) (U ∩ EH))

include steep in
lemma cont {l} (hl : l ∈ K) {y} (hy : y ∈ Ioc 0 b) :
    ContinuousAt (fun z => R (z, l)) y :=
  (steep _ ⟨hy, hl⟩).1.comp (continuousAt_id.prodMk_nhds continuousAt_const)

include steep maps

lemma causal [PathCalc] (hr : 0 < r)
    {l} (hl : l ∈ K) {a} (ha : a ∈ Ioc 0 b) : g.Causal U (R (b, l)) (R (a, l)) := by
  have mem : MapsTo (fun t => (-t, l)) (Icc (-b) (-a)) (Ioc 0 b ×ˢ K) :=
    fun _ h => ⟨⟨ha.1.trans_le (le_neg.mpr h.2), neg_le.mpr h.1⟩, hl⟩
  have ca : g.CausalOn (fun t => R (-t, l)) (Icc (-b) (-a)) := by
    refine ⟨fun t ht => ((cont steep hl (mem ht).1).comp (f := Neg.neg) (x := t)
      continuous_neg.continuousAt).continuousWithinAt, ?_⟩
    intro f x y hxy sub w
    choose d hd hder using fun t ht => test hr (steep _ (mem (sub ht))) (w t ht)
    apply monotoneOn_of_deriv_nonneg (convex_Icc x y) (f := fun t => f (R (-t, l))) _ _ _
      (left_mem_Icc.mpr hxy) (right_mem_Icc.mpr hxy) hxy
    · exact fun t ht => (hder t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hder t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · exact fun t ht => (hder t (interior_subset ht)).deriv.symm ▸ hd t _
  simpa only [neg_neg] using ca.causal (neg_le_neg ha.2) (fun _ h => (maps (mem h)).1)

lemma compact (hK : IsCompact K) (hb : 0 < b) :
    let E := (fun l => R (b, l)) '' K
    E ⊆ U ∧ IsCompact E :=
  ⟨image_subset_iff.mpr fun _ hl => (maps ⟨⟨hb, le_rfl⟩, hl⟩).1,
    hK.image_of_continuousOn fun _ hl =>
      ((steep _ ⟨⟨hb, le_rfl⟩, hl⟩).1.comp
        (continuousAt_const.prodMk_nhds continuousAt_id)).continuousWithinAt⟩

lemma late [PathTheory] [LimitAPI]
    (escape : ∀ W ⊆ U, IsCompact W → ∀ᶠ y in 𝓝[>] (0 : ℝ), ∀ l ∈ K, R (y, l) ∉ W)
    (hr : 0 < r) (hK : IsCompact K) (hb : 0 < b)
    (hg : g.GoodOn U) (ho : IsOpen U) (h : g.Cauchy U S) :
    ∃ a ∈ Ioc 0 b, MapsTo R (Ioc 0 a ×ˢ K) (g.chronFuture U S ∩ EH) := by
  obtain ⟨eu, cmp⟩ := compact steep maps hK hb
  have hc := h.isCompact_future_inter_past hg ho cmp eu
  have esc := escape _ (fun _ hp => hp.1.choose_spec.2.right_mem) hc
  obtain ⟨a, ha, sub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
    ((eventually_mem_set.mpr (Ioc_mem_nhdsGT hb)).and esc)
  refine ⟨a, (sub (right_mem_Ioc.mpr ha)).1, ?_⟩
  rintro ⟨y, l⟩ ⟨hy, hl⟩
  obtain ⟨hy, no⟩ := sub hy
  have hyu := maps (x := (y, l)) ⟨hy, hl⟩
  have np : R (y, l) ∉ g.past U S :=
    fun hp => no l hl ⟨⟨_, ⟨l, hl, rfl⟩, causal steep maps hr hl hy⟩, hp⟩
  rw [h.past_eq_union hg ho] at np
  exact And.intro ((or_assoc.symm.mp (h.trichotomy hg ho hyu.1)).resolve_left np) hyu.2

end

theorem Expands.scale (exp : Expands g U EH) (hr : 0 < r) :
    Expands (g.scale (r ^ 2)) U EH := by
  intro t ht n
  simpa only [Lor.scale_scale, mul_pow] using exp _ (mul_pos ht hr) n

variable [PathTheory] [LimitAPI]

lemma cross (hg : g.GoodOn U) (ho : IsOpen U) (h : g.Cauchy U S)
    {a b : ℝ} (hab : a ≤ b) {r : ℝ → N} (maps : MapsTo r (Icc a b) U)
    (hr : ContinuousOn r (Icc a b))
    (hb : r b ∈ g.chronPast U S) (ha : r a ∈ g.chronFuture U S) :
    ∃ y ∈ Icc a b, r y ∈ S := by
  by_contra! hn
  have subset : r '' Icc a b ⊆ g.chronPast U S ∪ g.chronFuture U S := by
    rintro _ ⟨y, hy, rfl⟩
    exact (h.trichotomy hg ho (maps hy)).resolve_left (hn y hy)
  obtain ⟨p, _, hp, hf⟩ := (isPreconnected_Icc.image r hr) _ _
    (hg.isOpen_chronPast ho) (hg.isOpen_chronFuture ho) subset
    ⟨_, ⟨b, right_mem_Icc.mpr hab, rfl⟩, hb⟩ ⟨_, ⟨a, left_mem_Icc.mpr hab, rfl⟩, ha⟩
  exact h.acausal.not_mem_chronFuture hg ((h.past_eq_union hg ho).symm ▸ Or.inr hp) hf

theorem Expands.large (exp : Expands g U EH) (hg : g.GoodOn U) (ho : IsOpen U) :
    MiddleLower g U EH := by
  intro n
  obtain ⟨b, hb, K, hK, C, compat, A, out, output, vol, R, steep, inj, maps, escape⟩ :=
    exp 1 one_pos n
  obtain ⟨hu, cmp⟩ := compact steep maps hK hb
  refine ⟨_, hu, cmp, fun S slice after => ?_⟩
  obtain ⟨a, ha, reach⟩ := late steep maps escape one_pos hK hb hg ho slice.cauchy
  have sub : Icc a b ×ˢ K ⊆ Ioc 0 b ×ˢ K :=
    fun _ h => ⟨⟨ha.1.trans_le h.1.1, h.1.2⟩, h.2⟩
  refine large_of_steep compat slice (isCompact_Icc.prod hK)
    (fun _ h => h.2) (fun p h => ?_) (inj.mono sub) (fun _ h => (maps (sub h)).2)
    (A := A) (vol.trans (measure_mono ?_))
  · simpa only [one_pow, Lor.scale_one] using steep p (sub h)
  rintro _ ⟨l, hl, rfl⟩
  obtain ⟨y, hy, hs⟩ := cross hg ho slice.cauchy ha.2 (r := fun y => R (y, l))
    (fun _ hy => (maps (sub ⟨hy, hl⟩)).1)
    (fun _ hy => (cont steep hl (sub (show (_, l) ∈ _ from ⟨hy, hl⟩)).1).continuousWithinAt)
    (after ⟨l, hl, rfl⟩) (reach ⟨⟨ha.1, le_rfl⟩, hl⟩).1
  exact ⟨(y, l), ⟨⟨hy, hl⟩, hs⟩, output _⟩

public theorem expands_provider : ExpandsAPI where
  scale := Expands.scale
  large := Expands.large
  transfer := by
    intro N M g g' U EH S T U' EH' e k exp hg ho slice iso D sub ei em retrieve r hr n
    obtain ⟨b, hb, K, hK, C, compat, A, out, output, vol, R, steep, inj, maps, escape⟩ := exp _ hr n
    obtain ⟨a, ha, md⟩ := late steep maps escape hr hK hb hg ho slice
    have trim : Ioc 0 a ×ˢ K ⊆ Ioc 0 b ×ˢ K :=
      fun _ h => ⟨⟨h.1.1, h.1.2.trans ha.2⟩, h.2⟩
    refine ⟨a, ha.1, K, hK, C, compat, A, out, output, vol, e ∘ R, ?_, ei.comp (inj.mono trim) md,
      fun _ h => ⟨iso.mapsTo (sub (md h)), em (md h)⟩, ?_⟩
    · intro p hp
      have hm := sub (md hp)
      refine (steep _ (trim hp)).map (iso.cdAt_one hm) ?_ (iso.det _ hm)
      exact (Cone.pull_scale _ _ _).trans (congrArg (·.scale (r ^ 2)) (iso.cone _ hm))
    intro W ws cmp
    obtain ⟨L, ls, lc, incl⟩ := retrieve _ ws cmp
    filter_upwards [Ioc_mem_nhdsGT ha.1, escape _ ls lc] with y hy esc l hl h
    exact esc l hl (incl ⟨md ⟨hy, hl⟩, h⟩)

end Physical.Fan
end

public section
namespace Assembly.Main
attribute [scoped instance] BlackHoleFormation.Physical.Fan.expands_provider
end Assembly.Main

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation
