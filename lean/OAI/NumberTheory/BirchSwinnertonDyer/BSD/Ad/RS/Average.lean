module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.Disk
public import Mathlib.MeasureTheory.Integral.Prod

/-! # Interval averages and annular mean inequalities
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS
open Set Filter Topology Metric
open MeasureTheory
open scoped NNReal ENNReal Real

open Real (circleAverage)

variable {X : Type} [TopologicalSpace X] [Surface X]

lemma continuousOn_interval {Y : Type*} [TopologicalSpace Y]
    {a b : ℝ} {f : Y → ℝ → ℝ} {s : Set Y} (hab : a ≤ b)
    (hf : ContinuousOn (Function.uncurry f) (s ×ˢ Icc a b)) :
    ContinuousOn (fun y ↦ ∫ t in a..b, f y t) s := by
  simp_rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc,
    ← integral_subtype_comap measurableSet_Icc]
  have : IsFiniteMeasure (volume.comap (Subtype.val : Icc a b → ℝ)) := by
    constructor
    rw [(MeasurableEmbedding.subtype_coe measurableSet_Icc).comap_apply]
    rw [image_univ, Subtype.range_val]
    exact (isCompact_Icc (a:=a) (b:=b)).measure_lt_top (μ:=volume)
  refine continuousOn_integral_of_compact_support isCompact_univ ?_ (by simp)
  exact hf.comp (continuousOn_fst.prodMk
    (continuous_subtype_val.comp_continuousOn continuousOn_snd))
      (fun _ hy ↦ ⟨hy.1,Subtype.property _⟩)


lemma swap_interval {a b c d : ℝ} {f : ℝ → ℝ → ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (hf : ContinuousOn (Function.uncurry f) (Icc a b ×ˢ Icc c d)) :
    ∫ t in a..b, ∫ u in c..d, f t u = ∫ u in c..d, ∫ t in a..b, f t u := by
  simp_rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hcd,
    ← integral_Icc_eq_integral_Ioc]
  apply integral_integral_swap
  rw [Measure.prod_restrict]
  exact hf.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)

lemma continuousOn_circle {Y : Type*} [TopologicalSpace Y]
    {c : ℂ} {r : ℝ} {f : Y → ℂ → ℝ} {s : Set Y}
    (hf : ContinuousOn (Function.uncurry f) (s ×ˢ sphere c |r|)) :
    ContinuousOn (fun y ↦ circleAverage (f y) c r) s := by
  simp_rw [Real.circleAverage_def]
  refine (continuousOn_const (c:=(2*π)⁻¹)).smul (continuousOn_interval (s:=s) (f:=fun y t ↦ f y (circleMap c r t)) (show 0 ≤ 2*π by positivity) ?_)
  rw [← range_circleMap] at hf
  exact hf.comp (continuousOn_fst.prodMk
    ((continuous_circleMap _ _).comp_continuousOn continuousOn_snd))
      (fun _ hy ↦ ⟨hy.1, mem_range_self _⟩)

lemma circle_interval {c : ℂ} {r a b : ℝ} {f : ℂ → ℝ → ℝ} (hab : a ≤ b)
    (hf : ContinuousOn (Function.uncurry f) (sphere c |r| ×ˢ Icc a b)) :
    circleAverage (fun z ↦ ∫ t in a..b, f z t) c r =
      ∫ t in a..b, circleAverage (fun z ↦ f z t) c r := by
  simp_rw [Real.circleAverage_def,smul_eq_mul,intervalIntegral.integral_const_mul]
  congr 1
  refine swap_interval (by positivity) hab ?_
  rw [← range_circleMap] at hf
  exact hf.comp (((continuous_circleMap _ _).comp_continuousOn continuousOn_fst).prodMk
    continuousOn_snd) (fun _ hy ↦ ⟨mem_range_self _,hy.2⟩)


lemma subOn_interval {a b : ℝ} {f : X → ℝ → ℝ} {s : Set X} (hab : a ≤ b)
    (hs : IsOpen s)
    (hc : ContinuousOn (Function.uncurry f) (s ×ˢ Icc a b))
    (h : ∀ t ∈ Icc a b, SubOn (fun x ↦ f x t) s) :
    SubOn (fun x ↦ ∫ t in a..b, f x t) s := by
  refine subOn_of_test hs fun x hx ↦ ⟨(continuousOn_interval hab hc).continuousAt
    (hs.mem_nhds hx),?_⟩
  rintro p c hp rfl
  filter_upwards [eventually_mem_nhdsWithin,
    eventually_disk hp.eventually,
    eventually_disk (hp.continuousAt.eventually (eventually_mem_set.mpr (hs.mem_nhds hx)))]
    with r hr hp hm
  have hp : HolOn p (closedBall c r) := hp
  have hm : MapsTo p (closedBall c r) s := fun z ↦ hm z
  have hr : 0 < r := hr
  have hsub (t) (ht : t ∈ Icc a b) : SubOn (fun z ↦ f (p z) t) (closedBall c r) :=
    (h t ht).comp hp hm
  have he : ContinuousOn (Function.uncurry (f ∘ p)) (sphere c |r| ×ˢ Icc a b) := by
    rw [abs_of_pos hr]
    exact hc.comp ((hp.continuousOn.comp continuousOn_fst
      (fun _ h ↦ sphere_subset_closedBall h.1)).prodMk continuousOn_snd)
        (fun _ h ↦ ⟨hm (sphere_subset_closedBall h.1), h.2⟩)
  refine le_trans ?_ (circle_interval hab he).ge
  refine intervalIntegral.integral_mono_on hab ?_ ?_ fun t ht ↦
    ((hsub t ht).mono ball_subset_closedBall).le_average (hsub t ht).continuousOn hr
  · apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hab]
    exact hc.comp (continuousOn_const.prodMk continuousOn_id) (fun _ ht ↦ ⟨hx,ht⟩)
  · apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hab]
    apply continuousOn_circle
    exact he.comp continuous_swap.continuousOn (fun _ h ↦ ⟨h.2,h.1⟩)

lemma subOn_circle {c : ℂ} {r : ℝ} {f : X → ℂ → ℝ} {s : Set X}
    (hs : IsOpen s)
    (hc : ContinuousOn (Function.uncurry f) (s ×ˢ sphere c |r|))
    (h : ∀ z ∈ sphere c |r|, SubOn (fun x ↦ f x z) s) :
    SubOn (fun x ↦ circleAverage (f x) c r) s := by
  rw [← range_circleMap] at hc h
  simp_rw [Real.circleAverage_def,smul_eq_mul]
  refine (subOn_interval (a:=0) (b:=2*π) (f:=fun x t ↦ f x (circleMap c r t))
    (by positivity) hs ?_ ?_).mul (by positivity)
  · exact hc.comp (continuousOn_fst.prodMk
      ((continuous_circleMap _ _).comp_continuousOn continuousOn_snd))
        (fun _ h ↦ ⟨h.1,mem_range_self _⟩)
  · exact fun _ _ ↦ h _ (mem_range_self _)

section
variable {f : ℂ → ℝ} {s : Set ℝ} {c : ℂ}

lemma radial_eq (f : ℂ → ℝ) (c z : ℂ) :
    circleAverage f c ‖z‖ =
      circleAverage (fun w ↦ f (c+w*z)) 0 1 := by
  have hz : z ∈ range (circleMap 0 ‖z‖) := by rw [range_circleMap]; simp
  obtain ⟨η,he⟩ := hz
  rw [Real.circleAverage_eq_integral_add η,Real.circleAverage_def]
  have he' (θ) : circleMap c ‖z‖ (θ+η) = c + circleMap 0 1 θ * z := by
    nth_rw 2 [← he]
    simp [circleMap,add_mul,Complex.exp_add]
    ring
  simp_rw [he']

private lemma joint_radial (hc : ContinuousOn f {z | dist z c ∈ s}) :
    ContinuousOn (Function.uncurry (fun z w ↦ f (c+w*z)))
      ({z : ℂ | ‖z‖ ∈ s} ×ˢ sphere 0 |1|) := by
  let p (x : ℂ × ℂ) := c + x.2 * x.1
  refine hc.comp (by unfold p; fun_prop : ContinuousOn p _) ?_
  rintro ⟨z,w⟩ ⟨hz,hw⟩
  change dist (c+w*z) c ∈ s
  rw [dist_eq_norm,add_sub_cancel_left,norm_mul,show ‖w‖=1 by simpa using hw, one_mul]
  exact hz

lemma continuousOn_radial (hc : ContinuousOn f {z | dist z c ∈ s}) :
    ContinuousOn (fun z : ℂ ↦ circleAverage f c ‖z‖) {z : ℂ | ‖z‖ ∈ s} := by
  simp_rw [radial_eq]
  exact continuousOn_circle (joint_radial hc)

lemma SubOn.radial (hf : SubOn f {z | dist z c ∈ s}) (hs : IsOpen s) :
    SubOn (fun z : ℂ ↦ circleAverage f c ‖z‖) {z : ℂ | ‖z‖ ∈ s} := by
  simp_rw [radial_eq]
  refine subOn_circle (hs.preimage continuous_norm) (joint_radial hf.continuousOn) ?_
  intro w hw
  apply hf.comp (p:=fun z ↦ c+w*z) (fun _ _ ↦ holAt_complex.mpr (by fun_prop))
  intro z hz
  change dist (c+w*z) c ∈ s
  rw [dist_eq_norm,add_sub_cancel_left,norm_mul,show ‖w‖=1 by simpa using hw, one_mul]
  exact hz

lemma SubOn.annulus {a b A B : ℝ}
    (hf : SubOn f {z | dist z c ∈ Ioo (Real.exp a) (Real.exp b)})
    (hc : ContinuousOn f {z | dist z c ∈ Icc (Real.exp a) (Real.exp b)})
    (ha : circleAverage f c (Real.exp a) ≤ A + B * a)
    (hb : circleAverage f c (Real.exp b) ≤ A + B * b)
    {t : ℝ} (ht : t ∈ Icc a b) :
    circleAverage f c (Real.exp t) ≤ A + B * t := by
  let g (z : ℂ) := circleAverage f c ‖z‖ - (A + B * Real.log ‖z‖)
  let K := {z : ℂ | ‖z‖ ∈ Icc (Real.exp a) (Real.exp b)}
  have hk : IsCompact K :=
    (isCompact_closedBall 0 _).of_isClosed_subset
      (isClosed_Icc.preimage continuous_norm) fun z hz ↦ mem_closedBall_zero_iff.mpr hz.2
  have hl : HarmOn (fun z ↦ A + B * Real.log ‖z‖) K :=
    fun _ hz ↦ harmAt_const.add ((harmAt_log_norm (norm_pos_iff.mp
      ((Real.exp_pos _).trans_le hz.1))).mul _)
  suffices h : ∀ z ∈ K, g z ≤ 0 by
    have ht' : (Real.exp t:ℂ) ∈ K := by simpa [K, Complex.norm_real] using ht
    simpa [g, Complex.norm_real, sub_nonpos] using h _ ht'
  refine compact_max (f:=g) hk hk.ne_univ ((continuousOn_radial hc).sub hl.continuousOn) ?_
  intro z hz h
  have hz' : ‖z‖ ∈ Ioo (Real.exp a) (Real.exp b) := by
    constructor
    · apply hz.1.lt_of_ne
      intro he
      unfold g at h
      rw [← he, Real.log_exp] at h
      linarith
    · apply hz.2.lt_of_ne
      intro he
      unfold g at h
      rw [he, Real.log_exp] at h
      linarith
  exact ⟨mem_of_superset ((isOpen_Ioo.preimage continuous_norm).mem_nhds hz')
      (fun _ h ↦ Ioo_subset_Icc_self h),
    ((hf.radial isOpen_Ioo z hz').sub (hl z hz)).eq_of_max⟩

lemma neg_circleAverage (f : ℂ → ℝ) (c : ℂ) (r : ℝ) :
    circleAverage (-f) c r = -circleAverage f c r := by
  simp [Real.circleAverage_def]

lemma HarmOn.annulus {a b A B : ℝ}
    (hf : HarmOn f {z | dist z c ∈ Ioo (Real.exp a) (Real.exp b)})
    (hc : ContinuousOn f {z | dist z c ∈ Icc (Real.exp a) (Real.exp b)})
    (ha : circleAverage f c (Real.exp a) = A + B * a)
    (hb : circleAverage f c (Real.exp b) = A + B * b)
    {t : ℝ} (ht : t ∈ Icc a b) :
    circleAverage f c (Real.exp t) = A + B * t := by
  apply le_antisymm (hf.subOn.annulus hc ha.le hb.le ht)
  have h := hf.neg.subOn.annulus hc.neg (A:=-A) (B:=-B)
    (by rw [neg_circleAverage,ha]; linarith)
    (by rw [neg_circleAverage,hb]; linarith) ht
  rw [neg_circleAverage] at h
  linarith

end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS
