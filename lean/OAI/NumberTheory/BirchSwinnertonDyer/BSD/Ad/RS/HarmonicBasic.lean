module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.HarmonicCore
public import Mathlib.Analysis.Complex.MeanValue

/-! # Subharmonic operations and maximum principle
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS
open Set Filter Topology Metric
open MeasureTheory
open scoped NNReal ENNReal Real

open Real (circleAverage)

section
variable {f g : ℂ → ℝ} {z : ℂ}

lemma eventually_sphere {P : ℂ → Prop} (h : ∀ᶠ w in 𝓝 z, P w) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ w ∈ sphere z |r|, P w := by
  obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.mp h
  filter_upwards [Ioo_mem_nhdsGT hε] with r hr w hw
  exact h (by rw [mem_sphere.mp hw,abs_of_pos hr.1]; exact hr.2)

lemma eventually_circle (h : ∀ᶠ w in 𝓝 z, ContinuousAt f w) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), CircleIntegrable f z r := by
  filter_upwards [eventually_sphere h] with r hr
  exact ContinuousOn.circleIntegrable' (fun w hw ↦ (hr w hw).continuousWithinAt)

end

variable {X : Type} [TopologicalSpace X] [Surface X]
  {f g : X → ℝ} {x : X} {s : Set X}

lemma SubAt.continuous_eventually (h : SubAt f x) : ∀ᶠ y in 𝓝 x, ContinuousAt f y :=
  h.eventually.mono fun _ h ↦ h.continuousAt

lemma SubAt.add (hf : SubAt f x) (hg : SubAt g x) : SubAt (f+g) x := by
  filter_upwards [hf.eventually,hg.eventually] with y hf hg
  refine ⟨hf.continuousAt.add hg.continuousAt,?_⟩
  rintro p z hp rfl
  filter_upwards [hf.testAt.test hp rfl,hg.testAt.test hp rfl,
    eventually_circle (hf.comp hp).continuous_eventually,
    eventually_circle (hg.comp hp).continuous_eventually] with r hf hg hi hj
  exact (add_le_add hf hg).trans (Real.circleAverage_add hi hj).ge

lemma SubAt.fun_add (hf : SubAt f x) (hg : SubAt g x) :
    SubAt (fun y ↦ f y + g y) x := hf.add hg

lemma SubAt.smul (hf : SubAt f x) {r : ℝ} (hr : 0 ≤ r) : SubAt (r • f) x := by
  filter_upwards [hf.eventually] with y hf
  refine ⟨hf.continuousAt.const_smul _,?_⟩
  rintro p z hp rfl
  filter_upwards [hf.testAt.test hp rfl] with R h
  exact (smul_le_smul_of_nonneg_left h hr).trans Real.circleAverage_smul.ge

lemma SubAt.mul (hf : SubAt f x) {r : ℝ} (hr : 0 ≤ r) : SubAt (fun y ↦ r * f y) x :=
  hf.smul hr

/-- If at a point f agrees with a subharmonic lower support and is
continuous, then it passes the mean test there. -/
lemma SubAt.touch (hf : SubAt f x) (hg : ∀ᶠ y in 𝓝 x, ContinuousAt g y)
    (he : f x = g x) (hle : f ≤ᶠ[𝓝 x] g) : TestAt g x := by
  refine ⟨hg.self_of_nhds,?_⟩
  rintro p z hp rfl
  have hg' : ∀ᶠ z' in 𝓝 z, ContinuousAt (g ∘ p) z' := by
    filter_upwards [hp.eventually,hp.continuousAt.eventually hg] with _ hp hg
    exact hg.comp hp.continuousAt
  filter_upwards [hf.testAt.test hp rfl,
    eventually_circle (hf.comp hp).continuous_eventually,eventually_circle hg',
    eventually_sphere (hp.continuousAt.eventually hle)] with r hf hi hj hle
  exact he.ge.trans (hf.trans (Real.circleAverage_mono hi hj hle))

lemma SubAt.max (hf : SubAt f x) (hg : SubAt g x) :
    SubAt (fun y ↦ max (f y) (g y)) x := by
  have hc := (hf.continuous_eventually.and hg.continuous_eventually).mono
    fun _ ⟨h,k⟩ ↦ h.max k
  filter_upwards [hf.eventually,hg.eventually,hc.eventually_nhds] with y hf hg hc
  rcases le_total (f y) (g y) with h|h
  · exact hg.touch hc (max_eq_right h).symm (.of_forall fun _ ↦ le_max_right ..)
  · exact hf.touch hc (max_eq_left h).symm (.of_forall fun _ ↦ le_max_left ..)

lemma SubAt.sub (hf : SubAt f x) (hg : HarmAt g x) : SubAt (f-g) x := by
  rw [sub_eq_add_neg]
  exact hf.add hg.2

lemma SubAt.fun_sub (hf : SubAt f x) (hg : HarmAt g x) : SubAt (fun y ↦ f y - g y) x :=
  hf.sub hg

namespace HarmAt

lemma neg (hf : HarmAt f x) : HarmAt (-f) x := ⟨hf.2, by rw [neg_neg]; exact hf.1⟩

lemma fun_neg (hf : HarmAt f x) : HarmAt (fun y ↦ -f y) x := hf.neg

lemma add (hf : HarmAt f x) (hg : HarmAt g x) : HarmAt (f+g) x :=
  ⟨hf.1.add hg.1, by rw [neg_add]; exact hf.2.add hg.2⟩

lemma fun_add (hf : HarmAt f x) (hg : HarmAt g x) :
    HarmAt (fun y ↦ f y + g y) x := hf.add hg

lemma sub (hf : HarmAt f x) (hg : HarmAt g x) : HarmAt (f-g) x := by
  rw [sub_eq_add_neg]; exact hf.add hg.neg

lemma fun_sub (hf : HarmAt f x) (hg : HarmAt g x) :
    HarmAt (fun y ↦ f y - g y) x := hf.sub hg

lemma smul (hf : HarmAt f x) (r : ℝ) : HarmAt (r • f) x := by
  have h (r : ℝ) (hr : 0 ≤ r) : HarmAt (r • f) x :=
    ⟨hf.1.smul hr, by rw [← smul_neg]; exact hf.2.smul hr⟩
  rcases le_total 0 r with hr|hr
  · exact h r hr
  · simpa using (h (-r) (neg_nonneg.mpr hr)).neg

lemma mul (hf : HarmAt f x) (r : ℝ) : HarmAt (fun y ↦ r * f y) x := hf.smul r

end HarmAt

private lemma HolAt.subAt_CLM {f : X → ℂ} (hf : HolAt f x) (L : ℂ →L[ℝ] ℝ) :
    SubAt (fun y ↦ L (f y)) x := by
  filter_upwards [hf.eventually] with y hy
  refine ⟨L.continuous.continuousAt.comp hy.continuousAt,?_⟩
  rintro p z hp rfl
  obtain ⟨δ,hδ,h⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hy.comp hp).eventually
  filter_upwards [Ioo_mem_nhdsGT hδ] with r hr
  have hd : DifferentiableOn ℂ (f ∘ p) (closedBall z |r|) :=
    fun _ hw ↦ (holAt_complex.mp (h (closedBall_subset_closedBall
      (by rw [abs_of_pos hr.1]; exact hr.2.le) hw))).differentiableAt.differentiableWithinAt
  have hf : DiffContOnCl ℂ (f ∘ p) (ball z |r|) :=
    ⟨hd.mono ball_subset_closedBall, hd.continuousOn.mono closure_ball_subset_closedBall⟩
  have hi : CircleIntegrable (f ∘ p) z r :=
    (hd.continuousOn.mono sphere_subset_closedBall).circleIntegrable'
  change _ ≤ circleAverage (L ∘ (f ∘ p)) _ _
  rw [L.circleAverage_comp_comm hi, hf.circleAverage]
  exact le_rfl

lemma HolAt.re {f : X → ℂ} (hf : HolAt f x) : HarmAt (fun y ↦ (f y).re) x :=
  ⟨hf.subAt_CLM Complex.reCLM, hf.subAt_CLM (-Complex.reCLM)⟩

lemma HolAt.im {f : X → ℂ} (hf : HolAt f x) : HarmAt (fun y ↦ (f y).im) x :=
  ⟨hf.subAt_CLM Complex.imCLM, hf.subAt_CLM (-Complex.imCLM)⟩

lemma circleAverage_lt {f g : ℂ → ℝ} {z : ℂ} {R : ℝ}
    (hf : ContinuousOn f (sphere z |R|)) (hg : ContinuousOn g (sphere z |R|))
    (hle : ∀ w ∈ sphere z |R|, f w ≤ g w)
    (hlt : ∃ w ∈ sphere z |R|, f w < g w) :
    circleAverage f z R < circleAverage g z R := by
  rw [← range_circleMap] at hf hg hle hlt
  obtain ⟨_,⟨η,rfl⟩,h⟩ := hlt
  rw [Real.circleAverage_eq_integral_add η, Real.circleAverage_eq_integral_add η]
  apply mul_lt_mul_of_pos_left _ (by positivity)
  have hc := ((continuous_circleMap z R).comp (continuous_id.add continuous_const (g:=fun _ ↦ η))).continuousOn
    (s:=Icc 0 (2*π))
  exact intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt (by positivity)
    (hf.comp hc (fun _ _ ↦ mem_range_self _))
    (hg.comp hc (fun _ _ ↦ mem_range_self _))
    (fun _ _ ↦ hle _ (mem_range_self _)) ⟨0,⟨le_rfl,by positivity⟩, by simpa using h⟩

lemma eq_of_mean_max {f : ℂ → ℝ} {z : ℂ} (hf : ∀ᶠ w in 𝓝 z, ContinuousAt f w)
    (hm : ∀ᶠ r in 𝓝[>] (0 : ℝ), f z ≤ circleAverage f z r)
    (h : IsLocalMax f z) :
    ∀ᶠ w in 𝓝 z, f w = f z := by
  obtain ⟨δ,hδ,h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp <|
    hm.and ((eventually_sphere hf).and (eventually_sphere (show ∀ᶠ w in 𝓝 z, f w ≤ f z from h)))
  filter_upwards [ball_mem_nhds z hδ] with w hw
  rcases eq_or_ne w z with rfl|hne
  · rfl
  obtain ⟨hm,hf,h⟩ := h (show dist w z ∈ Ioo 0 δ from ⟨dist_pos.mpr hne,hw⟩)
  have hw : w ∈ sphere z |dist w z| := by rw [abs_of_nonneg dist_nonneg, mem_sphere]
  refine (h w hw).eq_of_not_lt fun hlt ↦ ?_
  have := circleAverage_lt (fun t ht ↦ (hf t ht).continuousWithinAt)
    continuousOn_const h ⟨w,hw,hlt⟩
  rw [Real.circleAverage_const] at this
  exact this.not_ge hm

lemma SubAt.eq_of_max (hf : SubAt f x) (h : IsLocalMax f x) :
    ∀ᶠ y in 𝓝 x, f y = f x := by
  obtain ⟨c,hx⟩ := exists_chart x
  rw [← c.right_inv hx] at hf h ⊢
  rw [← c.map_nhds_eq (c.map_target hx), eventually_map]
  exact eq_of_mean_max (hf.comp (c.holAt (c.map_target hx))).continuous_eventually
    (hf.testAt.test (c.holAt (c.map_target hx)) rfl)
    ((c.continuousAt (c.map_target hx)).eventually h)

lemma SubOn.add (hf : SubOn f s) (hg : SubOn g s) : SubOn (f+g) s :=
  fun x hx ↦ (hf x hx).add (hg x hx)

lemma SubOn.smul (hf : SubOn f s) {r : ℝ} (hr : 0 ≤ r) : SubOn (r • f) s :=
  fun x hx ↦ (hf x hx).smul hr

lemma SubOn.mul (hf : SubOn f s) {r : ℝ} (hr : 0 ≤ r) : SubOn (fun y ↦ r * f y) s :=
  fun x hx ↦ (hf x hx).mul hr

lemma SubOn.max (hf : SubOn f s) (hg : SubOn g s) : SubOn (fun y ↦ max (f y) (g y)) s :=
  fun x hx ↦ (hf x hx).max (hg x hx)

lemma SubOn.sub (hf : SubOn f s) (hg : HarmOn g s) : SubOn (f-g) s :=
  fun x hx ↦ (hf x hx).sub (hg x hx)

lemma HarmOn.neg (hf : HarmOn f s) : HarmOn (-f) s :=
  fun x hx ↦ (hf x hx).neg

lemma HarmOn.add (hf : HarmOn f s) (hg : HarmOn g s) : HarmOn (f+g) s :=
  fun x hx ↦ (hf x hx).add (hg x hx)

lemma HarmOn.sub (hf : HarmOn f s) (hg : HarmOn g s) : HarmOn (f-g) s :=
  fun x hx ↦ (hf x hx).sub (hg x hx)

lemma HarmOn.smul (hf : HarmOn f s) (r : ℝ) : HarmOn (r • f) s :=
  fun x hx ↦ (hf x hx).smul r

lemma HarmOn.mul (hf : HarmOn f s) (r : ℝ) : HarmOn (fun y ↦ r * f y) s :=
  fun x hx ↦ (hf x hx).mul r

variable [PreconnectedSpace X]

omit [Surface X] in
lemma compact_max [T2Space X] (hs : IsCompact s) (hn : s ≠ univ)
    (hf : ContinuousOn f s) {M : ℝ}
    (h : ∀ x ∈ s, M < f x → s ∈ 𝓝 x ∧
      (IsLocalMax f x → ∀ᶠ y in 𝓝 x, f y = f x)) :
    ∀ x ∈ s, f x ≤ M := by
  intro x hx
  by_contra! hlt
  obtain ⟨z,hz,hm⟩ := hs.exists_isMaxOn ⟨x,hx⟩ hf
  have hc : IsClopen (s ∩ f ⁻¹' {f z}) := by
    refine ⟨hf.preimage_isClosed_of_isClosed hs.isClosed isClosed_singleton,isOpen_iff_mem_nhds.mpr ?_⟩
    rintro y ⟨hy,he : f y = f z⟩
    obtain ⟨hs',h⟩ := h y hy (hlt.trans_le ((hm hx).trans he.ge))
    exact inter_mem hs' ((h ((eventually_mem_set.mpr hs').mono fun _ hw ↦
      (hm hw).trans he.ge)).mono fun _ he' ↦ he'.trans he)
  exact hn (eq_univ_of_univ_subset (hc.eq_univ ⟨z,hz,rfl⟩ ▸ inter_subset_left))

lemma SubOn.le_of_frontier [T2Space X] (hf : SubOn f (interior s))
    (hc : ContinuousOn f s) (hs : IsCompact s) (hn : s ≠ univ)
    {M : ℝ} (h : ∀ x ∈ frontier s, f x ≤ M) :
    ∀ x ∈ s, f x ≤ M := by
  refine compact_max hs hn hc fun x hx hlt ↦ ?_
  have hx : x ∈ interior s := by
    by_contra h'
    exact hlt.not_ge (h x ⟨subset_closure hx,h'⟩)
  exact ⟨mem_interior_iff_mem_nhds.mp hx,(hf x hx).eq_of_max⟩

lemma SubOn.const_of_max (hf : SubOn f univ) (h : ∀ y, f y ≤ f x) :
    ∀ y, f y = f x := by
  have hc : IsClopen {y | f y = f x} :=
    ⟨isClosed_eq (continuousOn_univ.mp hf.continuousOn) continuous_const,
      isOpen_iff_mem_nhds.mpr fun y (hy : f y = f x) ↦
        ((hf y trivial).eq_of_max (.of_forall fun z ↦ (h z).trans hy.ge)).mono
          fun _ he ↦ he.trans hy⟩
  exact fun y ↦ show y ∈ _ from hc.eq_univ ⟨x,rfl⟩ ▸ mem_univ y

lemma SubOn.disk_max {f : ℂ → ℝ} {z : ℂ} {R : ℝ}
    (hf : SubOn f (ball z R)) (hc : ContinuousOn f (closedBall z R))
    {M : ℝ} (h : ∀ w ∈ sphere z R, f w ≤ M) :
    ∀ w ∈ closedBall z R, f w ≤ M := by
  rcases eq_or_ne R 0 with rfl|hR
  · simpa using h
  apply SubOn.le_of_frontier _ hc (isCompact_closedBall ..)
  · exact (isCompact_closedBall ..).ne_univ
  · rwa [frontier_closedBall _ hR]
  · rwa [interior_closedBall _ hR]

lemma SubOn.disk_compare {f g : ℂ → ℝ} {z : ℂ} {R : ℝ}
    (hf : SubOn f (ball z R)) (hc : ContinuousOn f (closedBall z R))
    (hg : HarmOn g (ball z R)) (hd : ContinuousOn g (closedBall z R))
    (h : ∀ w ∈ sphere z R, f w ≤ g w) :
    ∀ w ∈ closedBall z R, f w ≤ g w := by
  have he : SubOn (f-g) (ball z R) := fun w hw ↦ (hf w hw).sub (hg w hw)
  exact fun w hw ↦ sub_nonpos.mp (he.disk_max (hc.sub hd)
    (fun t ht ↦ sub_nonpos.mpr (h t ht)) w hw)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS
