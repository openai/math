module
public import OAI.NumberTheory.BirchSwinnertonDyer.Speed
public import OAI.NumberTheory.BirchSwinnertonDyer.Lip
public import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Covering.DensityTheorem

/-! # Almost everywhere metric differentiability

Use Rademacher on scalar probes. Upper bound by averaging over a moving ball.
-/



noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS
open Set Filter Topology Metric
open MeasureTheory
open scoped NNReal ENNReal Real

namespace MetricDifferentiability


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure]
  {L : ℝ≥0}

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
lemma average_translate (g : E → ℝ) (x d : E) (r : ℝ) :
    (⨍ y in closedBall (x+d) r, g y ∂μ) = ⨍ y in closedBall x r, g (y+d) ∂μ := by
  have he : closedBall x r = (· + d) ⁻¹' closedBall (x+d) r := by ext; simp
  rw [setAverage_eq,setAverage_eq,he,
    (measurePreserving_add_right μ d).setIntegral_preimage_emb (MeasurableEquiv.addRight d).measurableEmbedding]
  simp only [measureReal_def, measure_preimage_add_right]

omit [FiniteDimensional ℝ E] in
lemma D_meas (g : E → ℝ) (v : E) : Measurable (fun x ↦ fderiv ℝ g x v) :=
  (continuous_id.clm_apply continuous_const).measurable.comp (measurable_fderiv ℝ g)

lemma mean_deriv {g : E → ℝ} (hg : LipschitzWith L g) (x v : E) (r t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ ⨍ y in closedBall (x+s • v) r, g y ∂μ)
      (⨍ y in closedBall (x+t • v) r, fderiv ℝ g y v ∂μ) t := by
  have he (s : ℝ) : x+s • v = (x+t • v) + (s-t) • v := by rw [sub_smul]; abel
  suffices h : HasDerivAt (fun s : ℝ ↦ ∫ y in closedBall (x+t • v) r, g (y+(s-t) • v) ∂μ)
      (∫ y in closedBall (x+t • v) r, fderiv ℝ g y v ∂μ) t by
    conv => arg 1; ext s; rw [he, average_translate, setAverage_eq]
    rw [setAverage_eq]
    exact h.const_mul _

  refine (hasDerivAt_integral_of_dominated_loc_of_lip
    (bound:=fun _ ↦ L * ‖v‖) univ_mem ?_ ?_ ((D_meas g v).aestronglyMeasurable)
    ?_ (integrableOn_const (isCompact_closedBall ..).measure_ne_top) ?_).2
  · exact .of_forall fun _ ↦ (hg.continuous.comp (continuous_id.add continuous_const)).aestronglyMeasurable
  · simp only [sub_self,zero_smul,add_zero]
    exact hg.continuous.continuousOn.integrableOn_compact (isCompact_closedBall ..)
  · refine .of_forall fun y ↦ LipschitzOnWith.of_dist_le_mul fun s _ u _ ↦ (hg.dist_le_mul _ _).trans ?_
    rw [Real.coe_nnabs,abs_of_nonneg (by positivity),dist_add_left,dist_eq_norm,← sub_smul,sub_sub_sub_cancel_right,
      norm_smul,← dist_eq_norm]
    exact le_of_eq (by ring)
  · filter_upwards [ae_restrict_of_ae (hg.ae_differentiableAt (μ:=μ))] with y hy
    have h : HasDerivAt (fun s ↦ y+(s-t) • v) v t := by
      simpa using (((hasDerivAt_id' t).sub_const t).smul_const v).const_add y
    exact (show HasFDerivAt g (fderiv ℝ g y) (y+(t-t) • v) by simpa using hy.hasFDerivAt).comp_hasDerivAt _ h

lemma mean_error {g : E → ℝ} (hg : LipschitzWith L g) (x : E) {r : ℝ} (hr : 0 < r) :
    |(⨍ y in closedBall x r, g y ∂μ) - g x| ≤ L*r := by
  obtain ⟨y,hy,he⟩ := exists_eq_setAverage (μ:=μ)
    ((convex_closedBall x r).isConnected ⟨x,mem_closedBall_self hr.le⟩) hg.continuous.continuousOn
    (hg.continuous.continuousOn.integrableOn_compact (isCompact_closedBall ..))
    (isCompact_closedBall ..).measure_ne_top (measure_closedBall_pos μ x hr).ne'
  rw [← he, ← Real.dist_eq]
  exact (hg.dist_le_mul ..).trans (mul_le_mul_of_nonneg_left hy (by positivity))

def S (g : ℕ → E → ℝ) (x v : E) : ℝ := ⨆ n, fderiv ℝ (g n) x v

variable {g : ℕ → E → ℝ} (hg : ∀ n, LipschitzWith L (g n))
include hg

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma Db (n : ℕ) (x v : E) : |fderiv ℝ (g n) x v| ≤ L*‖v‖ :=
  (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
    (norm_fderiv_le_of_lipschitz ℝ (hg n)) (norm_nonneg _))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma D_le (n : ℕ) (x v : E) : fderiv ℝ (g n) x v ≤ S g x v :=
  le_ciSup (f:=fun n ↦ fderiv ℝ (g n) x v)
    ⟨_,by rintro _ ⟨i,rfl⟩; exact (le_abs_self _).trans (Db hg i x v)⟩ n

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma S_le (x v w : E) : S g x w ≤ S g x v + L * ‖w-v‖ := by
  refine ciSup_le fun n ↦ ?_
  have h := le_of_abs_le (Db hg n x (w-v))
  rw [map_sub] at h
  linarith [D_le hg n x v]

lemma Di (n : ℕ) (v : E) : LocallyIntegrable (fun x ↦ fderiv ℝ (g n) x v) μ :=
  (continuous_const.locallyIntegrable (f:=fun _ ↦ (L:ℝ)*‖v‖)).mono (D_meas _ _).aestronglyMeasurable
    (.of_forall fun x ↦ (Db hg n x v).trans (le_abs_self _))


lemma Si (v : E) : LocallyIntegrable (fun x ↦ S g x v) μ := by
  have hm : Measurable (fun x ↦ S g x v) := Measurable.iSup (fun n ↦ D_meas _ _)
  refine (continuous_const.locallyIntegrable (f:=fun _ ↦ (L:ℝ)*‖v‖)).mono hm.aestronglyMeasurable
    (.of_forall fun x ↦ ?_)
  refine (abs_le.mpr ?_).trans (le_abs_self _)
  exact ⟨(abs_le.mp (Db hg 0 x v)).1.trans (D_le hg 0 x v),
    ciSup_le (fun n ↦ le_of_abs_le (Db hg n x v))⟩

lemma estimate (n : ℕ) (p w : E) {r t : ℝ} (hr : 0 < r) (ht : 0 < t) :
    ∃ s ∈ Ioo 0 t, g n (p+t • w) - g n p ≤
      (⨍ y in closedBall (p+s • w) r, S g y w ∂μ)*t + 2*(L*r) := by
  have h := mean_deriv μ (hg n) p w r
  obtain ⟨s,hs,hm⟩ := exists_hasDerivAt_eq_slope _ _ ht
    (fun y _ ↦ (h y).continuousAt.continuousWithinAt) (fun y _ ↦ h y)
  simp only [sub_zero,zero_smul,add_zero,eq_div_iff ht.ne'] at hm
  refine ⟨s,hs, le_trans (b:=(⨍ y in closedBall (p+s • w) r, fderiv ℝ (g n) y w ∂μ)*t + 2*(L*r)) ?_ ?_⟩
  · rw [hm]

    linarith [(abs_le.mp (mean_error μ (hg n) (p+t • w) hr)).1,
      (abs_le.mp (mean_error μ (hg n) p hr)).2]
  · refine add_le_add_left (mul_le_mul_of_nonneg_right ?_ ht.le) _
    rw [setAverage_eq,setAverage_eq]
    exact mul_le_mul_of_nonneg_left (integral_mono
      ((Di μ hg n w).integrableOn_isCompact (isCompact_closedBall ..))
      ((Si μ hg w).integrableOn_isCompact (isCompact_closedBall ..))
      (fun _ ↦ D_le hg n _ w)) (by positivity)

omit hg
def Good (μ : Measure E) (g : ℕ → E → ℝ) (x w : E) : Prop :=
  ∀ B ε : ℝ, 0 < ε → ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ y, dist x y ≤ B*r →
    (⨍ z in closedBall y r, S g z w ∂μ) < S g x w + ε

include hg
lemma good_ae (w : E) : ∀ᵐ x ∂μ, Good μ g x w := by
  filter_upwards [ae_all_iff.mpr (fun n : ℕ ↦
    IsUnifLocDoublingMeasure.ae_tendsto_average.{_,_,0} μ (Si μ hg w) n)] with x hx
  intro B ε hε
  obtain ⟨n,hn⟩ := exists_nat_gt B
  classical
  let P (r : ℝ) (y : E) := (⨍ z in closedBall y r, S g z w ∂μ) < S g x w + ε
  have H (r : ℝ) : ∃ y, (0 ≤ r → dist x y ≤ n*r) ∧ (P r y → ∀ z, dist x z ≤ n*r → P r z) := by
    by_cases h : ∀ z, dist x z ≤ n*r → P r z
    · exact ⟨x,fun hr ↦ by rw [dist_self]; positivity,fun _ ↦ h⟩
    push Not at h
    obtain ⟨y,h1,h2⟩ := h
    exact ⟨y,fun _ ↦ h1, fun hy ↦ (h2 hy).elim⟩
  choose y hy hp using H
  have ht := hx n y id tendsto_id
    (eventually_mem_nhdsWithin.mono (fun r (hr : 0 < r) ↦ hy r hr.le))

  filter_upwards [ht.eventually (gt_mem_nhds (lt_add_of_pos_right _ hε)),self_mem_nhdsWithin]
    with r hr (hr' : 0 < r) z hz
  exact hp r hr z (hz.trans (mul_le_mul_of_nonneg_right hn.le hr'.le))

lemma strong {x w : E} (hx : Good μ g x w) (B : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ V, ‖V‖ ≤ B → ∀ n,
      g n (x+t • V+t • w) - g n (x+t • V) ≤ (S g x w + (1+2*L)*ε)*t := by
  have ht : Tendsto (fun t ↦ ε*t) (𝓝[>] (0:ℝ)) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,eventually_mem_nhdsWithin.mono (fun _ ↦ mul_pos hε)⟩
    rw [show (𝓝 (0:ℝ)) = 𝓝 (ε*0) from by simp]
    exact tendsto_const_nhds.mul (tendsto_id.mono_right nhdsWithin_le_nhds)
  filter_upwards [ht.eventually (hx ((B+‖w‖)/ε) ε hε),self_mem_nhdsWithin] with t ht (ht' : 0 < t) V hV n
  obtain ⟨s,hs,he⟩ := estimate μ hg n (x+t • V) w (mul_pos hε ht') ht'
  have hd : dist x (x+t • V+s • w) ≤ (B+‖w‖)/ε * (ε*t) := by
    refine (dist_triangle _ (x+t • V) _).trans ?_
    simp [dist_eq_norm,norm_smul,abs_of_pos ht',abs_of_pos hs.1]

    rw [← mul_assoc,div_mul_cancel₀ _ hε.ne',add_mul,mul_comm B,mul_comm ‖w‖]
    exact add_le_add (mul_le_mul_of_nonneg_left hV ht'.le) (mul_le_mul_of_nonneg_right hs.2.le (by positivity))
  exact he.trans ((add_le_add_left (mul_le_mul_of_nonneg_right (ht _ hd).le ht'.le) _).trans_eq (by ring))

lemma upper {x : E} (hx : Dense {w | Good μ g x w})
    {ι : Type*} {l : Filter ι} {t : ι → ℝ} {U V : ι → E} {u v : E}
    (ht : Tendsto t l (𝓝[>] 0)) (hu : Tendsto U l (𝓝 u)) (hv : Tendsto V l (𝓝 v))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ∀ n,
      g n (x+t i • U i) - g n (x+t i • V i) ≤ (S g x (u-v) + ε)*t i := by
  let δ : ℝ := ε/(1+4*L)
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨w,hw,h⟩ := Metric.mem_closure_iff.mp (hx (u-v)) δ hd
  have hw' : ‖w-(u-v)‖ ≤ δ := by rw [← dist_eq_norm,dist_comm]; exact h.le
  filter_upwards [ht.eventually eventually_mem_nhdsWithin,
    ht.eventually (strong μ hg hw (‖v‖+1) hd),
    (hu.sub hv).eventually (isOpen_ball.mem_nhds (show u-v ∈ ball w δ from h)),
    hv.norm.eventually (ge_mem_nhds (lt_add_one _))]
    with i (hi : 0 < t i) hi' (hd' : dist (U i - V i) w < δ) hv' n
  have hs : g n (x+t i • U i) - g n (x+t i • V i+t i • w) ≤ L * (t i * δ) := by
    refine (le_abs_self _).trans ((hg n).norm_sub_le _ _ |>.trans ?_)
    rw [show x+t i • U i - (x+t i • V i+t i • w) = t i • (U i - V i - w) by simp only [smul_sub]; abel,
      norm_smul,Real.norm_of_nonneg hi.le,← dist_eq_norm]
    gcongr
  have hs' := (S_le hg x (u-v) w).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hw' (by positivity)))
  have he : δ*(1+4*L) = ε := div_mul_cancel₀ ε (by positivity)
  rw [← he]
  linarith only [hs, mul_le_mul_of_nonneg_right hs' hi.le, hi' _ hv' n]

variable {M : Type*} [MetricSpace M] {f : E → M} {s : Set E}

lemma via_probes
    (hp : ∀ x ∈ s, ∀ y ∈ s, ∀ a : ℝ,
      (∀ n, g n x - g n y ≤ a) ↔ dist (f x) (f y) ≤ a) :
    ∀ᵐ x ∂μ, s ∈ 𝓝 x → HasSpeed f x := by
  obtain ⟨d,hc,hd⟩ := TopologicalSpace.exists_countable_dense E
  filter_upwards [(ae_ball_iff hc).mpr (fun w _ ↦ good_ae μ hg w),
    ae_all_iff.mpr (fun n ↦ (hg n).ae_differentiableAt)] with x hx hD hs
  refine (hasSpeed_of (s:=S g x) (fun u v ↦ ?_)).1
  generalize hl : (𝓝[>] (0:ℝ)) ×ˢ (𝓝 u ×ˢ 𝓝 v) = l
  have ht : Tendsto Prod.fst l (𝓝[>] 0) := hl ▸ tendsto_fst
  have hu : Tendsto (fun p ↦ p.2.1) l (𝓝 u) := hl ▸ tendsto_snd.fst
  have hv : Tendsto (fun p ↦ p.2.2) l (𝓝 v) := hl ▸ tendsto_snd.snd
  refine tendsto_order.2 ⟨fun a ha ↦ ?_,fun b hb ↦ ?_⟩
  · have : ∃ n, a < fderiv ℝ (g n) x (u-v) := by
      by_contra! h; exact ha.not_ge (ciSup_le h)
    obtain ⟨n,hn⟩ := this
    rw [map_sub] at hn
    have H := (tangent_fderiv (hD n).hasFDerivAt ht hu).sub (tangent_fderiv (hD n).hasFDerivAt ht hv)
    filter_upwards [H.eventually (lt_mem_nhds hn),ht.eventually eventually_mem_nhdsWithin,
      (tendsto_add_tangent x ht hu).eventually (eventually_mem_set.mpr hs),
      (tendsto_add_tangent x ht hv).eventually (eventually_mem_set.mpr hs)]
      with p hp' (ht' : 0 < p.1) hu' hv'
    refine (show _ < _ from hp').trans_le ?_
    rw [← smul_sub, sub_sub_sub_cancel_right, smul_eq_mul,← div_eq_inv_mul]
    exact div_le_div_of_nonneg_right ((hp _ hu' _ hv' _).mpr le_rfl n) ht'.le
  · obtain ⟨ε,hε,hε'⟩ := show ∃ ε, 0 < ε ∧ S g x (u-v) + ε < b from
      ⟨(b-S g x (u-v))/2,by linarith,by linarith⟩
    filter_upwards [upper μ hg (hd.mono (fun w hw ↦ hx w hw)) ht hu hv hε,
      ht.eventually eventually_mem_nhdsWithin,
      (tendsto_add_tangent x ht hu).eventually (eventually_mem_set.mpr hs),
      (tendsto_add_tangent x ht hv).eventually (eventually_mem_set.mpr hs)]
      with p hp' (ht' : 0 < p.1) hu' hv'
    exact lt_of_le_of_lt ((div_le_iff₀ ht').mpr ((hp _ hu' _ hv' _).mp hp')) hε'


omit hg

lemma of_lip (hf : LipschitzOnWith L f s) :
    ∀ᵐ x ∂μ, s ∈ 𝓝 x → HasSpeed f x := by
  rcases s.eq_empty_or_nonempty with rfl|hs
  · simp
  have := hs.coe_sort
  let d := TopologicalSpace.denseSeq s
  have hd : DenseRange d := TopologicalSpace.denseRange_denseSeq s
  have h n : LipschitzOnWith L (fun x ↦ dist (f x) (f (d n))) s :=
    .of_dist_le_mul fun x hx y hy ↦ (abs_dist_sub_le _ _ _).trans (hf.dist_le_mul x hx y hy)
  choose g hg he using (fun n ↦ (h n).extend_real)
  refine via_probes μ hg fun x hx y hy a ↦ ⟨fun h' ↦ ?_,fun ha n ↦ ?_⟩
  · have hc := hf.continuousOn.domRestrict
    have H (z : s) : dist (f x) (f z) - dist (f y) (f z) ≤ a := by
      refine hd.induction_on z
        (isClosed_le ((continuous_const.dist hc).sub (continuous_const.dist hc)) continuous_const)
        (fun n ↦ ?_)
      have := h' n
      rwa [← he n hx, ← he n hy] at this
    simpa using H ⟨y,hy⟩
  · rw [← he n hx, ← he n hy]
    exact (le_abs_self _).trans ((abs_dist_sub_le _ _ _).trans ha)


public theorem main (f : E → M) : ∀ᵐ x ∂μ, LipAt f x → HasSpeed f x := by
  let t : Set E := {x | LipAt f x}
  choose L s hs hf using (fun x : t ↦ show LipAt f x from x.property)
  obtain ⟨I,hI,he⟩ := TopologicalSpace.isOpen_iUnion_countable (fun x ↦ interior (s x))
    (fun _ ↦ isOpen_interior)
  filter_upwards [(ae_ball_iff hI).mpr (fun x _ ↦ of_lip μ (hf x))] with x H hx
  obtain ⟨y,hy,hy'⟩ := mem_iUnion₂.mp (he.symm.subset
    (mem_iUnion.mpr ⟨⟨x,hx⟩,mem_interior_iff_mem_nhds.mpr (hs ⟨x,hx⟩)⟩))
  exact H y hy (mem_interior_iff_mem_nhds.mp hy')

end MetricDifferentiability
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS
