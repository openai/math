module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.Config.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.Pair

/-! # Flux proof via collar test functions
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open Set _root_.Filter Filter Topology Metric
open MeasureTheory
open scoped NNReal ENNReal Real


namespace Flux

section Rect

def rect (a b : ℝ) := Complex.reProdIm (Ioc a b) (Ioc (-π) π)


def box (a b : ℝ) := Complex.reProdIm (Icc a b) (Icc (-π) π)

variable {a b : ℝ} {f g : ℂ → ℝ}

lemma rect_m : MeasurableSet (rect a b) :=
  (measurableSet_Ioc.preimage Complex.measurable_re).inter
    (measurableSet_Ioc.preimage Complex.measurable_im)
lemma box_k : IsCompact (box a b) :=
  isCompact_Icc.reProdIm isCompact_Icc
lemma rect_sub : rect a b ⊆ box a b := fun _ h ↦ ⟨Ioc_subset_Icc_self h.1,Ioc_subset_Icc_self h.2⟩

lemma fundamental (hab : a ≤ b)
    (hf : ∀ z ∈ box a b, ContDiffAt ℝ 1 f z) :
    (∫ z in rect a b, Dv 1 f z) = (∫ y in -π..π, f ⟨b, y⟩) - ∫ y in -π..π, f ⟨a,y⟩ := by
  have hd (z) (hz : z ∈ box a b) := (Dv_contDiffAt (hf z hz) 1 (m:=0)
    (by norm_num)).continuousAt
  let g (p : ℝ × ℝ) := Dv 1 f ⟨p.1,p.2⟩
  have cm : Continuous (fun p : ℝ × ℝ ↦ (⟨p.1,p.2⟩:ℂ)) :=
    Complex.equivRealProdCLM.symm.continuous
  have cg : ContinuousOn g (Icc a b ×ˢ Icc (-π) π) :=
    fun _ hp ↦ ((hd _ hp).comp cm.continuousAt).continuousWithinAt
  refine (Complex.volume_preserving_equiv_real_prod.setIntegral_preimage_emb
    Complex.measurableEquivRealProd.measurableEmbedding g
    (Ioc a b ×ˢ Ioc (-π) π)).trans ?_
  rw [Measure.volume_eq_prod,← Measure.prod_restrict,integral_prod_symm]
  · have hp : -π ≤ π := by linarith [Real.pi_pos]
    have hi x (hx : x ∈ Icc a b) : IntervalIntegrable (fun y ↦ f ⟨x,y⟩) volume (-π) π := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hp]
      intro y hy
      exact ((hf _ ⟨hx,hy⟩).continuousAt.comp
        (cm.comp (continuous_const.prodMk continuous_id)).continuousAt).continuousWithinAt
    rw [← intervalIntegral.integral_sub (hi b (right_mem_Icc.mpr hab))
      (hi a (left_mem_Icc.mpr hab)), intervalIntegral.integral_of_le hp]
    refine setIntegral_congr_fun measurableSet_Ioc (fun y hy ↦ ?_)
    have hy := Ioc_subset_Icc_self hy
    rw [← intervalIntegral.integral_of_le hab]
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=fun x ↦ f ⟨x,y⟩) ?_ ?_
    · rw [uIcc_of_le hab]
      intro x hx
      have hd : HasDerivAt (fun t ↦ (⟨t,y⟩:ℂ)) 1 x := by
        rw [show (fun t ↦ (⟨t,y⟩:ℂ)) = fun t : ℝ ↦ (t:ℂ) + y*Complex.I by
          funext; apply Complex.ext <;> simp]
        apply HasDerivAt.add_const
        simpa using! Complex.ofRealCLM.hasFDerivAt (x:=x) |>.hasDerivAt
      exact Dv_hasDeriv ((hf _ ⟨hx,hy⟩).differentiableAt one_ne_zero) hd
    · apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hab]
      exact cg.comp (continuousOn_id.prodMk continuousOn_const) fun _ hx ↦ ⟨hx,hy⟩
  · rw [Measure.prod_restrict]
    exact (cg.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)

lemma pair_rect (hab : a ≤ b) (hf : ∀ z ∈ box a b, LipAt f z)
    (hg : ∀ z ∈ box a b, LipAt g z)
    (hc : ∀ z ∈ box a b, ContDiffAt ℝ 1 f z)
    {k : ℝ} (he : ∀ z ∈ rect a b, g z = k*(z.re - b)) :
    dirPair f g (rect a b) = k * ((∫ y in -π..π, f ⟨b, y⟩) - ∫ y in -π..π, f ⟨a,y⟩) := by
  let u z := k*(Complex.reCLM z - b)
  have hu z : LipAt u z := (show ContDiffAt ℝ 1 u z by unfold u; fun_prop).lipAt
  rw [dirPair_congr rect_m (fun _ hz ↦ (hf _ (rect_sub hz)).niceAt)
    (fun _ hz ↦ (hg _ (rect_sub hz)).niceAt) (fun z _ ↦ (hu z).niceAt) (fun z ↦ he z),
    dirPair_plane box_k hf (fun z _ ↦ hu z) rect_m rect_sub,
    ← fundamental hab hc, ← integral_const_mul]
  congr 1
  funext z
  have hd := ((Complex.reCLM.hasFDerivAt (x:=z)).sub_const b).const_mul k
  unfold gradDot Dv u
  rw [hd.fderiv]
  simp [mul_comm]

lemma exp_rect :
    Complex.exp '' rect a b =
      closedBall 0 (Real.exp b) \ closedBall 0 (Real.exp a) := by
  refine subset_antisymm (image_subset_iff.mpr fun z hz ↦ ?_) ?_
  · rw [mem_preimage]
    simp [Complex.norm_exp,hz.1.1,hz.1.2]
  · intro z hz
    simp only [Set.mem_sdiff,mem_closedBall_zero_iff,not_le] at hz
    have hp := (Real.exp_pos _).trans hz.2
    refine ⟨Complex.log z, ⟨?_,?_⟩,Complex.exp_log (norm_pos_iff.mp hp)⟩
    · rw [mem_preimage,Complex.log_re]
      exact ⟨(Real.lt_log_iff_exp_lt hp).mpr hz.2,(Real.log_le_iff_le_exp hp).mpr hz.1⟩
    · rw [mem_preimage,Complex.log_im]
      exact ⟨Complex.neg_pi_lt_arg _, Complex.arg_le_pi _⟩

lemma exp_rect_inj : InjOn Complex.exp (rect a b) :=
  fun _ hz _ hw ↦ Complex.exp_inj_of_neg_pi_lt_of_le_pi hz.2.1 hz.2.2 hw.2.1 hw.2.2

end Rect

lemma circle_exp (f : ℂ → ℝ) (t : ℝ) :
    (∫ y in -π..π, f (Complex.exp ⟨t,y⟩)) = 2*π * Real.circleAverage f 0 (Real.exp t) := by
  have he y : Complex.exp ⟨t,y⟩ = circleMap 0 (Real.exp t) y := by
    rw [show (⟨t,y⟩:ℂ) = t + y*Complex.I by apply Complex.ext <;> simp]
    simp [circleMap,Complex.exp_add]
  simp_rw [he]
  rw [Real.circleAverage_eq_integral_add (-π),smul_eq_mul,
    mul_inv_cancel_left₀ (by positivity),
    intervalIntegral.integral_comp_add_right (fun y ↦ f (circleMap 0 (Real.exp t) y))]
  norm_num
  ring_nf

lemma bump {a b : ℝ} (hab : a < b) (d : ℝ) :
    ∃ g : ℂ → ℝ, (∀ z, LipAt g z) ∧
      (∀ z ∈ closedBall 0 (Real.exp a), g z = d) ∧
      (∀ z ∉ closedBall 0 (Real.exp b), g z = 0) ∧
      (∀ z ∈ rect a b, g (Complex.exp z) = d/(a-b) * (z.re - b)) := by
  let r z := max (Real.exp a) ‖(z:ℂ)‖
  let g z := d/(a-b) * (min b (Real.log (r z)) - b)
  have hp z : 0 < r z := (Real.exp_pos _).trans_le (le_max_left ..)
  refine ⟨g, ?_, ?_, ?_, ?_⟩
  · intro z
    have hr : LipAt r z := ((LipschitzWith.const _).max lipschitzWith_one_norm).lipAt
    have hl : LipAt Real.log (r z) :=
      (show ContDiffAt ℝ 1 Real.log (r z) from Real.contDiffAt_log.mpr (hp z).ne').lipAt
    exact lipAt_const.mul ((((LipschitzWith.const b).min LipschitzWith.id).lipAt.comp
      (hl.comp hr)).sub lipAt_const)
  · intro z hz
    unfold g r
    rw [max_eq_left (mem_closedBall_zero_iff.mp hz),Real.log_exp,min_eq_right hab.le,
      div_mul_cancel₀ _ (sub_ne_zero.mpr hab.ne)]
  · intro z hz
    have h : b ≤ Real.log (r z) := (Real.le_log_iff_exp_le (hp z)).mpr <|
      le_trans (le_of_not_ge (fun he ↦ hz (mem_closedBall_zero_iff.mpr he))) (le_max_right ..)
    simp [g,h]
  · intro z hz
    unfold g r
    rw [Complex.norm_exp,max_eq_right (Real.exp_le_exp.mpr hz.1.1.le),
      Real.log_exp,min_eq_right hz.1.2]

end Flux
open Flux
namespace Config

variable {X : Type} [MetricSpace X] [Surface X]
    [CompactSpace X] [ConnectedSpace X]
    {ι : Type} [Finite ι] [Nonempty ι]
    (H : Config X ι) (d e : ι → ℝ)

variable [MeasurableSpace X] [BorelSpace X]

omit [MeasurableSpace X] [BorelSpace X] in
private lemma rect_flux (i : ι) {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hr : H.Room (Real.exp b))
    (r : ℝ) (g : ℂ → ℝ)
    (hg : ∀ z ∈ closedBall 0 (Real.exp b), LipAt g z)
    (ha' : ∀ z ∈ closedBall 0 (Real.exp a), g z = r)
    (he : ∀ z ∈ rect a b, g (Complex.exp z) = r/(a-b) * (z.re - b)) :
    dirPair (H.paint d ∘ (H.hole i).map) g (closedBall 0 (Real.exp b)) =
      -(2*π) * (r * H.slope d i) := by
  let f := H.paint d ∘ (H.hole i).map
  have hf z (hz : z ∈ closedBall 0 (Real.exp b)) : NiceAt f z :=
    (H.paint_nice d _).comp ((H.hole i).map.holAt (hr.domain i hz))
  have hle := Real.exp_le_exp.mpr hab.le
  have hs := closedBall_subset_closedBall (x:=(0:ℂ)) hle
  rw [dirPair_split (isCompact_closedBall ..) hf (fun z hz ↦ (hg z hz).niceAt)
      measurableSet_closedBall hs, dirPair_of_const measurableSet_closedBall
      (fun z hz ↦ hf z (hs hz)) (fun z hz ↦ (hg z (hs hz)).niceAt) ha',add_zero,
    ← exp_rect]
  have het z : ÉtAt Complex.exp z :=
    étAt_complex.mpr ⟨by fun_prop, by simp⟩
  have hm : MapsTo Complex.exp (box a b) (closedBall 0 (Real.exp b)) :=
    fun _ hz ↦ by simpa [Complex.norm_exp] using hz.1.2
  have hh z (hz : z ∈ box a b) : HarmAt (f ∘ Complex.exp) z :=
    ((H.paint_harm d _ (hr.free (mem_closedBall_zero_iff.mp (hm hz))
      (by simpa [Complex.norm_exp] using ha.trans_le hz.1.1) i)).comp
        ((H.hole i).map.holAt (hr.domain i (hm hz)))).comp (het z).holAt
  rw [dirPair_ét (fun z _ ↦ het z) exp_rect_inj _ _ rect_m,
    pair_rect hab.le (fun z hz ↦ (hh z hz).niceAt.lipAt)
      (fun z hz ↦ (hg _ (hm hz)).comp (het z).holAt.lipAt)
      (fun z hz ↦ (hh z hz).contDiffAt.of_le (by decide)) he]
  change _ * ((∫ y in -π..π, f (Complex.exp ⟨b,y⟩)) -
    ∫ y in -π..π, f (Complex.exp ⟨a,y⟩)) = _
  rw [circle_exp,circle_exp,H.average_paint d (ha.trans hab).le hr,
    H.average_paint d ha.le (hr.mono hle)]
  have : a-b ≠ 0 := sub_ne_zero.mpr hab.ne
  field_simp
  ring

private lemma bump_flux (i : ι) (r : ℝ) :
    ∃ v, (∀ x, NiceAt v x) ∧
      (∀ x ∈ (H.hole i).disk, v x = r) ∧
      (∀ j, j ≠ i → ∀ x ∈ (H.hole j).disk, v x = 0) ∧
      dirPair (H.paint d) v univ = -(2*π) * (r * H.slope d i) := by
  obtain ⟨b,hb,hr⟩ := H.exists_room_exp
  obtain ⟨a,ha,hab⟩ := exists_between hb
  let p := (H.hole i).map
  obtain ⟨g,hg,ha',hout,he⟩ := bump hab r
  let K := closedBall (0:ℂ) (Real.exp b)
  have hc : p.Confined g (fun _ ↦ 0) K :=
    ⟨hr.domain i,isCompact_closedBall .., fun z hz ↦ hout z hz.2⟩
  let v := p.paste g (fun _ ↦ 0)
  have hv := hc.nice (fun z _ ↦ (hg z).niceAt) (fun _ ↦ niceAt_const)
  refine ⟨v,hv,?_,?_,?_⟩
  · rintro _ ⟨z,hz,rfl⟩
    exact (p.paste_apply g _ ((H.hole i).domain hz)).trans
      (ha' z (closedBall_subset_closedBall (Real.one_le_exp ha.le) hz))
  · intro j hj x hx
    apply hc.eq
    rintro ⟨z,hz,rfl⟩
    exact hr.ne_other (Real.one_le_exp hb.le) (mem_closedBall_zero_iff.mp hz) hj.symm hx
  · have hp : ÉtOn p K := fun _ hz ↦ p.étAt (hc.source hz)
    have hf := H.paint_nice d
    have hm := hc.image.measurableSet
    rw [dirPair_split isCompact_univ (fun x _ ↦ hf x) (fun x _ ↦ hv x) hm (subset_univ _),
      dirPair_of_const (MeasurableSet.univ.diff hm) (fun x _ ↦ hf x)
        (fun x _ ↦ hv x) (fun _ hx ↦ hc.eq hx.2), zero_add,
      dirPair_ét hp (p.injOn.mono hc.source) _ _ hc.compact.measurableSet,
      dirPair_congr hc.compact.measurableSet
        (fun z hz ↦ (hf _).comp (hp z hz).holAt)
        (fun z hz ↦ (hv _).comp (hp z hz).holAt) (fun z _ ↦ (hg z).niceAt)
        (fun _ hz ↦ p.paste_apply _ _ (hc.source hz))]
    exact H.rect_flux d i ha hab hr r g (fun z _ ↦ hg z) ha' he

lemma flux_proof [GoodMetric X] {v : X → ℝ} (hv : ∀ x, NiceAt v x)
    (he : ∀ i, ∀ x ∈ (H.hole i).disk, v x = e i) :
    dirPair (H.paint d) v univ = -(2*π) * ∑ᶠ i, e i * H.slope d i := by
  classical
  let := Fintype.ofFinite ι
  rw [finsum_eq_sum_of_fintype]
  have hf := H.paint_nice d
  suffices h : ∀ s : Finset ι, ∀ v : X → ℝ, (∀ x, NiceAt v x) →
      (∀ i, ∀ x ∈ (H.hole i).disk, v x = if i ∈ s then e i else 0) →
      dirPair (H.paint d) v univ = -(2*π) * ∑ i ∈ s, e i * H.slope d i by
    exact h _ v hv (by simpa)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro v hv he
    rw [Finset.sum_empty,mul_zero]
    refine dirPair_zero hf hv ?_
    intro x
    obtain ⟨_,u,hu,hn⟩ := H.paint_seam d x
    refine ⟨u,hu,?_⟩
    filter_upwards [hn] with y hy hv
    apply hy
    rw [H.mem_outside]
    intro i hi
    apply hv
    simpa using he i y ((H.hole i).inside_subset hi)
  | @insert i s hi ih =>
    intro v hv he
    obtain ⟨u,hu,he',hz,h⟩ := H.bump_flux d i (e i)
    have hw (x) : NiceAt (v-u) x := (hv x).sub (hu x)
    rw [show v = u + (v-u) by abel, dirPair_add isCompact_univ MeasurableSet.univ
      (fun x _ ↦ hf x) (fun x _ ↦ hu x) (fun x _ ↦ hw x), h, ih _ hw,
      Finset.sum_insert hi,mul_add]
    intro j x hx
    rw [Pi.sub_apply,he j x hx]
    by_cases hj : j=i
    · subst j
      simp [he' _ hx,hi]
    · simp [hj,hz j hj _ hx]

end Config
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS
