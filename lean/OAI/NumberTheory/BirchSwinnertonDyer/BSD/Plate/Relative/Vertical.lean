module
public import Mathlib.Analysis.Complex.Schwarz
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Topology.MetricSpace.Contracting

/-!
# Vertically C¹ families
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

set_option autoImplicit false

open Filter Topology Metric
open scoped NNReal

namespace Relative

variable {B : Type} [TopologicalSpace B]
  {E F G : Type} [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G]
  {f f' : B × E → F} {z : B × E}

section
variable [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℝ G]

/-- Locally continuous and vertically differentiable, vertical derivative
continuous at the point. -/
def Vert (f : B × E → F) (z : B × E) : Prop :=
  ∃ d : B × E → E →L[ℝ] F, ContinuousAt d z ∧ ∀ᶠ w in 𝓝 z,
    ContinuousAt f w ∧ HasFDerivAt (fun v => f (w.1,v)) (d w) w.2

namespace Vert

lemma cont (h : Vert f z) : ∀ᶠ w in 𝓝 z, ContinuousAt f w := by
  obtain ⟨_,_,hd⟩ := h
  exact hd.mono fun _ w => w.1

lemma continuousAt (h : Vert f z) : ContinuousAt f z :=
  h.cont.self_of_nhds

lemma comp {C : Type} [TopologicalSpace C] (g : C → B) (hg : Continuous g)
    {u : C × E → F} {v : B × F → G} {x : C × E}
    (hu : Vert u x) (hv : Vert v (g x.1, u x)) :
    Vert (fun y => v (g y.1, u y)) x := by
  let h y := (g y.1, u y)
  have hc : ContinuousAt h x :=
    (hg.continuousAt.comp continuousAt_fst).prodMk_nhds hu.continuousAt
  obtain ⟨du,hdu,hu⟩ := hu
  obtain ⟨dv,hdv,hv⟩ := hv
  refine ⟨_, (hdv.comp (f := h) hc).clm_comp hdu, ?_⟩
  filter_upwards [hu, hc.eventually hv] with y hy h'
  exact ⟨h'.1.comp ((hg.continuousAt.comp continuousAt_fst).prodMk_nhds hy.1),
    h'.2.comp (f := fun t => u (y.1,t)) y.2 hy.2⟩

lemma trans {g : B × F → G} (hf : Vert f z) (hg : Vert g (z.1, f z)) :
    Vert (fun y => g (y.1, f y)) z :=
  comp _ continuous_id hf hg

lemma fixed {u : E → F} (h : ContDiff ℝ 1 u) : Vert (fun y => u y.2) z :=
  ⟨_, ((h.continuous_fderiv one_ne_zero).comp continuous_snd).continuousAt,
    .of_forall fun _ => ⟨(h.continuous.comp continuous_snd).continuousAt,
      (h.differentiable one_ne_zero _).hasFDerivAt⟩⟩

lemma id : Vert (fun y => y.2) z := fixed contDiff_id

lemma freeze {b : B} (hf : Vert f (b,z.2)) :
    Vert (fun y => f (b,y.2)) z :=
  comp _ continuous_const id hf

lemma prod {g : B × E → G} (hf : Vert f z) (hg : Vert g z) :
    Vert (fun y => (f y, g y)) z := by
  obtain ⟨_,df,hf⟩ := hf
  obtain ⟨_,dg,hg⟩ := hg
  exact ⟨_, (ContinuousLinearMap.prodL ℝ).continuous.continuousAt.comp
    (df.prodMk dg), (hf.and hg).mono fun _ h =>
      ⟨h.1.1.prodMk h.2.1, h.1.2.prodMk h.2.2⟩⟩

lemma adjust {g : E × F → G} (hf : Vert f z) (hg : ContDiff ℝ 1 g) :
    Vert (fun y => g (y.2, f y)) z :=
  (id.prod hf).trans (fixed hg)


variable {f : B × E → E} {b : B} {x : E}

lemma small (hf : Vert f (b,x)) (hi : ∀ᶠ t in 𝓝 x, f (b,t) = t)
    {P : B × E → Prop} (h : ∀ᶠ z in 𝓝 (b,x), P z) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ c in 𝓝 b, (∀ y ∈ closedBall x r, P (c,y)) ∧
      LipschitzOnWith (1 / 2) (fun t => t - f (c,t)) (closedBall x r) := by
  obtain ⟨d,hd,hf⟩ := hf
  have eqn : d (b,x) = ContinuousLinearMap.id ℝ E :=
    hf.self_of_nhds.2.unique ((hasFDerivAt_id _).congr_of_eventuallyEq hi)
  have hb := hd.eventually (Metric.closedBall_mem_nhds _ (show 0 < (1/2:ℝ) by norm_num))
  rw [eqn] at hb
  have ev := h.and (hf.and hb)
  rw [nhds_prod_eq] at ev
  obtain ⟨s,hs,t,ht,h⟩ := mem_prod_iff.mp ev
  obtain ⟨r,hr,hr'⟩ := nhds_basis_closedBall.mem_iff.mp ht
  refine ⟨r,hr, Filter.eventually_of_mem hs fun c hc => ?_⟩
  have hv (y) (hy : y ∈ closedBall x r) := h (show (c,y) ∈ s ×ˢ t from ⟨hc,hr' hy⟩)
  refine ⟨fun y hy => (hv y hy).1,
    (convex_closedBall x r).lipschitzOnWith_of_nnnorm_hasFDerivWithin_le
      (fun y hy => ((hasFDerivAt_id _).sub (hv y hy).2.1.2).hasFDerivWithinAt)
      (fun y hy => ?_)⟩
  rw [← NNReal.coe_le_coe, coe_nnnorm, ← dist_eq_norm_sub, dist_comm]
  push_cast
  exact (hv y hy).2.2

lemma local_injective (hf : Vert f (b,x)) (hi : ∀ᶠ t in 𝓝 x, f (b,t) = t) :
    ∀ᶠ z : B × E × E in 𝓝 (b,x,x),
      f (z.1,z.2.1) = f (z.1,z.2.2) → z.2.1 = z.2.2 := by
  obtain ⟨r,hr,h⟩ := hf.small hi (Eventually.of_forall (fun _ => trivial))
  have hn := closedBall_mem_nhds x hr
  filter_upwards [continuousAt_fst.eventually h,
    continuousAt_snd.fst.eventually hn, continuousAt_snd.snd.eventually hn]
    with z h hy hz he
  have hp := h.2.dist_le_mul _ hy _ hz
  rw [he, dist_sub_right] at hp
  push_cast at hp
  exact dist_le_zero.mp (by linarith)

lemma image [CompleteSpace E]
    (hf : Vert f (b,x)) (hi : ∀ᶠ t in 𝓝 x, f (b,t) = t)
    {P : B × E → Prop} (h : ∀ᶠ z in 𝓝 (b,x), P z) :
    ∀ᶠ z in 𝓝 (b,x), ∃ v, f (z.1,v) = z.2 ∧ P (z.1,v) ∧
      ∀ s : Set E, IsClosed s → x ∈ s →
        (∀ t ∈ s, P (z.1,t) → t - f (z.1,t) + z.2 ∈ s) → v ∈ s := by
  obtain ⟨r,hr,hr'⟩ := hf.small hi h
  have ev : ∀ᶠ z in 𝓝 (b,x), dist (x - f (z.1,x) + z.2) x < r / 2 := by
    have hc : ContinuousAt (fun z : B × E => x - f (z.1,x) + z.2) (b,x) :=
      (continuousAt_const.sub (hf.continuousAt.comp (f := fun z : B × E => (z.1,x))
        (continuousAt_fst.prodMk continuousAt_const))).add continuousAt_snd
    refine hc.eventually (show ∀ᶠ w in 𝓝 _, dist w x < r / 2 from ?_)
    simp only [hi.self_of_nhds, sub_self, zero_add]
    exact ball_mem_nhds x (half_pos hr)
  filter_upwards [ev, continuousAt_fst.eventually hr'] with z hx hh
  let g := fun t => t - f (z.1,t) + z.2
  have hLip : LipschitzOnWith (1/2) g (closedBall x r) := by
    intro y hy t ht
    unfold g
    rw [edist_add_right]
    exact hh.2 hy ht
  have hmem : x ∈ closedBall x r := mem_closedBall_self hr.le
  have hmap : Set.MapsTo g (closedBall x r) (closedBall x r) := by
    intro y hy
    have hl := hLip.dist_le_mul y hy x hmem
    push_cast at hl
    change dist (g x) x < _ at hx
    change dist y x ≤ r at hy
    exact (dist_triangle _ (g x) _).trans (by linarith)
  obtain ⟨v,hv,he,ht,-⟩ := ContractingWith.exists_fixedPoint' isClosed_closedBall.isComplete
    hmap (K := 1/2) ⟨by norm_num, fun u w => hLip u.property w.property⟩ hmem (edist_ne_top _ _)
  change v - f (z.1,v) + z.2 = v at he
  refine ⟨v, by linear_combination (norm := abel) -he, hh.1 v hv, fun s hs hx h => ?_⟩
  have hs' : Set.MapsTo g (s ∩ closedBall x r) (s ∩ closedBall x r) :=
    fun t ht => ⟨h t ht.1 (hh.1 _ ht.2), hmap ht.2⟩
  exact hs.mem_of_tendsto ht (.of_forall fun n => (hs'.iterate n ⟨hx,hmem⟩).1)

end Vert
end

section

variable [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℂ E] [NormedSpace ℂ F]
  [ProperSpace E]

lemma Vert.of_hol
    (h : ∀ᶠ w in 𝓝 z, ContinuousAt f w ∧ DifferentiableAt ℂ (fun v => f (w.1,v)) w.2) :
    Vert f z := by
  let d := fun (w : B × E) => fderiv ℂ (fun v => f (w.1,v)) w.2
  have hc : ContinuousAt d z := by
    let φ := fun (w : B × E) (t : E) => (w.1, t + w.2)
    have hφ : Continuous (Function.uncurry φ) := by unfold Function.uncurry φ; fun_prop
    have hz (w) : φ w 0 = w := by simp [φ]
    have he : Tendsto (Function.uncurry φ) (𝓝 (z,0)) (𝓝 z) :=
      by simpa only [ContinuousAt, Function.uncurry, hz] using hφ.continuousAt (x := (z,0))
    let P := fun (w : B × E) t => ContinuousAt f (φ w t) ∧
      HasFDerivAt (fun u => f (φ w u)) (d (φ w t)) t
    have hp : ∀ᶠ y in 𝓝 (z,0), P y.1 y.2 := by
      filter_upwards [he.eventually h] with y hy
      exact ⟨hy.1, hy.2.hasFDerivAt.comp (f := fun u => u + y.1.2) y.2 ((hasFDerivAt_id _).add_const _)⟩
    obtain ⟨r,hr,ev⟩ : ∃ r : ℝ, 0 < r ∧ ∀ᶠ w in 𝓝 z, ∀ t ∈ closedBall 0 r, P w t := by
      rw [nhds_prod_eq] at hp
      obtain ⟨_,hs,_,ht,h⟩ := mem_prod_iff.mp hp
      obtain ⟨r,hr,hr'⟩ := nhds_basis_closedBall.mem_iff.mp ht
      exact ⟨r, hr, Filter.eventually_of_mem hs fun w hw t ht => @h (w,t) ⟨hw, hr' ht⟩⟩
    rw [ContinuousAt, Metric.tendsto_nhds]
    intro ε hε
    let g (w : B × E) (t : E) := f (φ w t) - f (φ z t)
    have hb : ∀ᶠ w in 𝓝 z, ∀ t ∈ closedBall 0 r, dist (g w t) (g w 0) ≤ (ε/2)*r := by
      refine (isCompact_closedBall _ _).eventually_forall_of_forall_eventually fun t ht => ?_
      have hc (v) (hv : v ∈ closedBall 0 r) :
          ContinuousAt (Function.uncurry g) (z,v) := by
        have a : ContinuousAt (f ∘ Function.uncurry φ) (z,v) :=
          (ev.self_of_nhds v hv).1.comp (x := (z,v)) (f := Function.uncurry φ) hφ.continuousAt
        exact a.sub (a.comp (x := (z,v)) (f := fun y : (B × E) × E => (z, y.2)) (continuousAt_const.prodMk continuousAt_snd))
      exact ((hc t ht).dist ((hc 0 (mem_closedBall_self hr.le)).comp (f := fun y : (B × E) × E => (y.1,0))
        (continuousAt_fst.prodMk continuousAt_const))).eventually (ge_mem_nhds (show _ < (ε/2)*r from by
          simp [Function.uncurry, g]; positivity))
    filter_upwards [ev,hb] with w hw hb
    have hd (v) (hv : v ∈ closedBall 0 r) :
        HasFDerivAt (g w) (d (φ w v) - d (φ z v)) v :=
      (hw v hv).2.sub (ev.self_of_nhds v hv).2
    have hbound : ‖fderiv ℂ (g w) 0‖ ≤ ((ε/2)*r)/r :=
      Complex.norm_fderiv_le_div_of_mapsTo_ball
        (fun t ht => (hd t (ball_subset_closedBall ht)).differentiableAt.differentiableWithinAt)
        (fun t ht => hb t (ball_subset_closedBall ht)) hr
    rw [(hd 0 (mem_closedBall_self hr.le)).fderiv, hz, hz,
      mul_div_cancel_right₀ _ hr.ne', ← dist_eq_norm_sub] at hbound
    exact hbound.trans_lt (half_lt_self hε)
  exact ⟨_, (ContinuousLinearMap.restrictScalarsL ℂ E F ℝ ℝ).continuous.continuousAt.comp hc,
    h.mono fun _ h => ⟨h.1, h.2.hasFDerivAt.restrictScalars ℝ⟩⟩

end

end Relative
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
