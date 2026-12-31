module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Setup
public import OAI.Analysis.Calculus.JetBounds.Pointwise
public import OAI.Analysis.Calculus.JointSpatial.TimeDependence
public import OAI.Analysis.Calculus.JetBounds.Integral

/-!
# Regularity calculus for raw fields

Qualitative only, on the full time axis, including jump discontinuities.
This is mostly a convenience API around `CxROn`.

Work on the full time axis, all operations total. `Good` (`Setup`):
smooth in space, bounds on derivatives uniform in time on each spatial
compactum, right continuous pointwise in space. In finite spatial
dimension (and for complete codomain), the pointwise continuity thus automatically upgrades to
joint (right-time-topology × space) continuity at every order.
`prim`: integrate in time on a slab, held fixed at each end; primitives
remain good, have the correct one-sided derivative on the slab (in the
sense of `HasDtR`), and commute with spatial differentiation.
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Calculus.JointSpatial
open OAI.Analysis.Calculus.RightDerivative
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

public section

open Filter Set Metric _root_.MeasureTheory
open scoped Topology ContDiff Analysis.NormEstimates.FastNormed

namespace PressureFeedback.ChamberPackets

variable {E F G H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

variable {f g : ℝ → E → F}

lemma Good.continuousOnR (hf : Good f) (x : E) (I : Set ℝ) :
    ContinuousOnR (fun t => f t x) I :=
  fun t _ => (hf.rc x t).mono inter_subset_right

lemma Good.of_cxROn (hf : CxROn f univ univ) : Good f where
  smooth t := contDiff_iff_contDiffAt.mpr (fun _ => hf.smooth trivial trivial)
  bdd n _ hc := by
    obtain ⟨M, h⟩ := hf.bound (subset_univ _) hc n
    exact ⟨M, fun t => h t trivial⟩
  rc x t := by simpa using hf.continuousOnR (mem_univ x) t trivial

lemma Good.of_contDiff {f : E → F} (hf : ContDiff ℝ ∞ f) : Good (fun _ => f) :=
  .of_cxROn (cxROn_space fun _ _ => hf.contDiffAt)

lemma Good.zero : Good (0 : ℝ → E → F) := .of_contDiff contDiff_const

lemma Good.const (y : F) : Good (fun _ (_ : E) => y) := .of_contDiff contDiff_const

lemma Good.id : Good (fun _ (x : E) => x) := .of_contDiff contDiff_id

lemma Good.param {f : ℝ → F} (hf : ContinuousOnR f univ) {C : ℝ} (hb : ∀ t, ‖f t‖ ≤ C) :
    Good (fun t (_ : E) => f t) :=
  .of_cxROn (cxROn_param hf fun t _ => hb t)

lemma Good.congr (hf : Good f) (he : ∀ t x, g t x = f t x) : Good g :=
  (show g = f from funext fun t => funext (he t)) ▸ hf

lemma Good.diff (hf : Good f) (t : ℝ) : Differentiable ℝ (f t) :=
  (hf.smooth t).differentiable (by simp)

lemma Good.jet (hf : Good f) (k : ℕ) (σ r : ℝ) {K : Set E} (hc : IsCompact K) :
    ∃ M, ∀ t, JetBoundOn k σ r (f t) K M := by
  choose C h using fun i => hf.bdd i K hc
  exact ⟨_, fun t x hx => jetAt_of_terms
    (((hf.smooth t).of_le (nat_le_infty k)).contDiffAt)
    (fun i => jetWeight σ r i * C i)
    fun i _ => mul_le_mul_of_nonneg_left (h i t x hx) (jetWeight_nonneg ..)⟩

lemma Good.bdd₀ (hf : Good f) {K : Set E} (hc : IsCompact K) :
    ∃ M, ∀ t x, x ∈ K → ‖f t x‖ ≤ M := by
  simpa using hf.bdd 0 K hc

lemma Good.spatial (h : ∀ x, ∃ g, Good g ∧ ∀ᶠ y in 𝓝 x, ∀ t, f t y = g t y) : Good f where
  smooth t := by
    refine contDiff_iff_contDiffAt.mpr fun x => ?_
    obtain ⟨_, hg, he⟩ := h x
    exact (hg.smooth t).contDiffAt.congr_of_eventuallyEq (he.mono fun _ hy => hy t)
  rc x t := by
    obtain ⟨_, hg, he⟩ := h x
    simp_rw [he.self_of_nhds]
    exact hg.rc x t
  bdd n K hc := by
    refine hc.induction_on ⟨0, by simp⟩ ?_ ?_ ?_
    · rintro _ _ hs ⟨M, hb⟩
      exact ⟨M, fun t x hx => hb t x (hs hx)⟩
    · rintro _ _ ⟨A, hA⟩ ⟨B, hB⟩
      exact ⟨max A B, fun t x => Or.rec (fun hx => le_max_of_le_left (hA t x hx))
        fun hx => le_max_of_le_right (hB t x hx)⟩
    · intro x _
      obtain ⟨g, hg, he⟩ := h x
      obtain ⟨M, hb⟩ := hg.bdd n K hc
      refine ⟨_, inter_mem_nhdsWithin _ he.eventually_nhds, M, fun t y hy => ?_⟩
      have h' : f t =ᶠ[𝓝 y] g t := hy.2.mono fun _ e => e t
      rw [(h'.iteratedFDeriv ℝ n).self_of_nhds]
      exact hb t y hy.1

lemma Good.closure_map [FiniteDimensional ℝ F] (hf : Good f) {K : Set E} (hk : IsCompact K)
    {S : Set F} (hs : IsClosed S) (hm : ∀ t, MapsTo (f t) K S) :
    ∃ L ⊆ S, IsCompact L ∧ ∀ t, MapsTo (f t) K L := by
  obtain ⟨M, h⟩ := hf.bdd₀ hk
  exact ⟨_, inter_subset_right, (isCompact_closedBall 0 M).inter_right hs, fun t x hx =>
    ⟨mem_closedBall_zero_iff.mpr (h t x hx), hm t hx⟩⟩

variable [FiniteDimensional ℝ E]

section
variable [CompleteSpace F]

lemma Good.cxROn (hf : Good f) : CxROn f univ univ := by
  refine CxROn.of_pointwise isOpen_univ ?_ fun x _ => hf.continuousOnR x _
  intro _ _ hc k
  obtain ⟨M, h⟩ := hf.jet k 1 1 hc
  exact ⟨M, fun t _ => h t⟩

lemma Good.cxOn (hf : Good f) {I : Set ℝ}
    (hc : ∀ x, ContinuousOn (fun t => f t x) I) : SpatialContDiffOn ∞ f (I ×ˢ univ) := by
  refine (CxBOn.of_pointwise isOpen_univ ?_ fun x _ => hc x).cx
  intro _ _ hk k
  obtain ⟨M, h⟩ := hf.jet k 1 1 hk
  exact ⟨M, fun t _ => h t⟩

lemma Good.add (hf : Good f) (hg : Good g) : Good (f + g) :=
  .of_cxROn (hf.cxROn.add hg.cxROn)

lemma Good.neg (hf : Good f) : Good (-f) := .of_cxROn hf.cxROn.neg

lemma Good.sub (hf : Good f) (hg : Good g) : Good (f - g) :=
  .of_cxROn (hf.cxROn.sub hg.cxROn)

lemma Good.smul {c : ℝ → E → ℝ} (hc : Good c) (hf : Good f) :
    Good (fun t x => c t x • f t x) :=
  .of_cxROn (hc.cxROn.smul hf.cxROn)

lemma Good.const_smul (hf : Good f) (c : ℝ) : Good (c • f) := (Good.const c).smul hf

lemma Good.map (hf : Good f) (L : F →L[ℝ] G) : Good (fun t x => L (f t x)) :=
  .of_cxROn (hf.cxROn.map L)

lemma Good.prodMk [CompleteSpace G] (hf : Good f) {g : ℝ → E → G} (hg : Good g) :
    Good (fun t x => (f t x, g t x)) :=
  .of_cxROn (hf.cxROn.prodMk hg.cxROn)

lemma Good.clm [CompleteSpace G] {A : ℝ → E → F →L[ℝ] G} (hA : Good A) (hf : Good f) :
    Good (fun t x => A t x (f t x)) :=
  .of_cxROn (hA.cxROn.clm_apply hf.cxROn)

lemma Good.bilin [CompleteSpace G] (hf : Good f) {g : ℝ → E → G} (hg : Good g)
    (L : F →L[ℝ] G →L[ℝ] H) : Good (fun t x => L (f t x) (g t x)) :=
  .of_cxROn ((hf.cxROn.map L).clm_apply hg.cxROn)

lemma Good.fderiv (hf : Good f) : Good (fun t => fderiv ℝ (f t)) :=
  .of_cxROn hf.cxROn.fderiv

lemma Good.iter (hf : Good f) (i : ℕ) : Good (fun t => iteratedFDeriv ℝ i (f t)) :=
  .of_cxROn (hf.cxROn.iter i)

lemma Good.sum {ι : Type*} {s : Finset ι} {f : ι → ℝ → E → F}
    (hf : ∀ i ∈ s, Good (f i)) : Good (∑ i ∈ s, f i) :=
  Finset.sum_induction f Good (fun _ _ => Good.add) Good.zero hf

lemma Good.sum_apply {ι : Type*} {s : Finset ι} {f : ι → ℝ → E → F}
    (hf : ∀ i ∈ s, Good (f i)) : Good (fun t x => ∑ i ∈ s, f i t x) :=
  (Good.sum hf).congr (by simp)

end

lemma Good.comp [FiniteDimensional ℝ F] [CompleteSpace G] {g : ℝ → F → G}
    (hg : Good g) (hf : Good f) : Good (fun t x => g t (f t x)) :=
  .of_cxROn (hg.cxROn.comp_univ hf.cxROn)

lemma Good.post [FiniteDimensional ℝ F] (hf : Good f) {g : F → G} (hg : ContDiff ℝ ∞ g) :
    Good (fun t x => g (f t x)) :=
  .of_cxROn ((cxROn_space fun _ _ => hg.contDiffAt).comp_univ hf.cxROn)

lemma Good.postAt [FiniteDimensional ℝ F] (hf : Good f) {g : F → G} {S : Set F}
    (hs : IsClosed S) (hm : ∀ t x, f t x ∈ S)
    (hg : ∀ y ∈ S, ContDiffAt ℝ ∞ g y) :
    Good (fun t x => g (f t x)) :=
  .of_cxROn ((cxROn_space hg).comp hf.cxROn (by
    intro _ _ hk
    obtain ⟨L, hL, hc, h⟩ := hf.closure_map hk hs fun t x _ => hm t x
    exact ⟨L, hL, hc, fun t _ => h t⟩))

lemma Good.mul {f g : ℝ → E → ℝ} (hf : Good f) (hg : Good g) : Good (f * g) :=
  hf.smul hg

lemma Good.inv {f : ℝ → E → ℝ} (hf : Good f)
    {c : ℝ} (hc : 0 < c) (hm : ∀ t x, c ≤ |f t x|) : Good (fun t x => (f t x)⁻¹) :=
  hf.postAt (isClosed_le continuous_const continuous_id.abs) hm
    fun _ hy => contDiffAt_id.inv (abs_pos.mp (hc.trans_le hy))

/-! ## Times, gates, primitives -/

omit [FiniteDimensional ℝ E] in
lemma Good.time (hf : Good f) {τ : ℝ → ℝ} (hc : ContinuousOnR τ univ) (hm : Monotone τ) :
    Good (fun t => f (τ t)) where
  smooth _ := hf.smooth _
  bdd n _ hk := by
    obtain ⟨M, h⟩ := hf.bdd n _ hk
    exact ⟨M, fun _ => h _⟩
  rc x t := (hf.rc x (τ t)).comp (by simpa using hc t trivial) fun _ hs => hm hs

variable {a b t : ℝ}

lemma left_le_clip : a ≤ clip a b t := le_max_left ..

lemma clip_mem (hab : a ≤ b) (t : ℝ) : clip a b t ∈ Icc a b :=
  ⟨left_le_clip, max_le hab (min_le_right ..)⟩

lemma clip_eq (ht : t ∈ Icc a b) : clip a b t = t := by
  simp [clip, ht.1, ht.2]

lemma continuous_clip : Continuous (clip a b) := by unfold clip; fun_prop

lemma gate_eq {A : Type*} [Zero A] (g : ℝ → A) (ht : a ≤ t) : gate a g t = g t := ite_eq_left ht

lemma gate_eq_zero {A : Type*} [Zero A] (g : ℝ → A) (ht : t < a) : gate a g t = 0 :=
  ite_eq_right ht.not_ge

lemma step_eq {A : Type*} [Zero A] (g : ℝ → A) (ht : a ≤ t) : step a g t = g a :=
  gate_eq _ ht

lemma step_eq_zero {A : Type*} [Zero A] (g : ℝ → A) (ht : t < a) : step a g t = 0 :=
  gate_eq_zero _ ht

section

omit [FiniteDimensional ℝ E]

lemma Good.gate (hf : Good f) (a : ℝ) : Good (gate a f) where
  smooth t := by unfold ChamberPackets.gate; split <;> [exact hf.smooth _; exact contDiff_const]
  bdd n K hk := by
    obtain ⟨M, h⟩ := hf.bdd n K hk
    refine ⟨max M 0, fun t x hx => ?_⟩
    unfold ChamberPackets.gate
    split
    · exact le_max_of_le_left (h t x hx)
    · simp
  rc x t := by
    rcases le_or_gt a t with h | h
    · exact (hf.rc x t).congr_of_mem (fun y hy => congrFun (gate_eq f (h.trans hy)) x) (le_refl t)
    · refine (continuousWithinAt_const (b := (0 : F))).congr_of_eventuallyEq_of_mem ?_ (le_refl t)
      filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds h)] with y hy
      exact congrFun (gate_eq_zero f hy) x

lemma Good.step (hf : Good f) (a : ℝ) : Good (step a f) :=
  (Good.of_contDiff (hf.smooth a)).gate a

lemma Good.of_cxOn {T : Type*} [TopologicalSpace T] {f : T → E → F} {K : Set T}
    (hf : SpatialContDiffOn ∞ f (K ×ˢ univ)) (hk : IsCompact K) {τ : ℝ → T}
    (hτ : ContinuousOnR τ univ) (hm : ∀ t, τ t ∈ K) :
    Good (fun t => f (τ t)) :=
  .of_cxROn ((hf.cxBOn_compact hk).param _ hτ.comp_time fun _ _ => hm _)

end

variable [CompleteSpace F]

lemma Good.cxTime (hf : Good f) {I : Set ℝ} (hi : I.OrdConnected) : CxTime ∞ f I univ :=
  (hf.cxROn.mono (subset_univ _) subset_rfl).cxTime hi isOpen_univ

lemma Good.smoothIntegrand (hf : Good f) (a b : ℝ) :
    SmoothIntegrand ∞ f (volume.restrict (uIoc a b)) univ :=
  (hf.cxTime ordConnected_univ).int trivial trivial

lemma Good.smoothIntegrand_Ioc (hf : Good f) (a b : ℝ) :
    SmoothIntegrand ∞ f (volume.restrict (Ioc a b)) univ :=
  (hf.smoothIntegrand a b).mono_measure (Measure.restrict_mono Ioc_subset_uIoc le_rfl)

lemma Good.intervalIntegrable (hf : Good f) (x : E) (a b : ℝ) :
    IntervalIntegrable (fun t => f t x) volume a b :=
  intervalIntegrable_iff.mpr ((hf.smoothIntegrand a b).integrable trivial)

lemma Good.hasDtR_prim (hf : Good f) (a b : ℝ) : HasDtR (prim a b f) f (Icc a b) := by
  intro x
  exact ((hf.continuousOnR x _).hasDerivR_integral (hf.intervalIntegrable x a b)).congr
    (fun _ ht => by simp [prim, clip_eq ht]) (fun _ _ => rfl)

lemma Good.prim (hf : Good f) (a b : ℝ) : Good (prim a b f) :=
  .of_cxOn ((hf.cxTime ordConnected_Icc).primitive
    (left_mem_Icc.mpr (le_max_left a b))) isCompact_Icc
    (continuousOnR_of_continuousOn continuous_clip.continuousOn)
    (fun _ => ⟨left_le_clip, max_le (le_max_left ..)
      ((min_le_right ..).trans (le_max_right ..))⟩)

lemma Good.prim_add (hf : Good f) (hg : Good g) :
    ChamberPackets.prim a b (f + g) = ChamberPackets.prim a b f + ChamberPackets.prim a b g := by
  funext t x
  exact intervalIntegral.integral_add (hf.intervalIntegrable x ..) (hg.intervalIntegrable x ..)

lemma Good.prim_sub (hf : Good f) (hg : Good g) :
    ChamberPackets.prim a b (f - g) = ChamberPackets.prim a b f - ChamberPackets.prim a b g := by
  funext t x
  exact intervalIntegral.integral_sub (hf.intervalIntegrable x ..) (hg.intervalIntegrable x ..)

lemma Good.prim_map [CompleteSpace G] (hf : Good f) (L : F →L[ℝ] G) (a b t : ℝ) (x : E) :
    ChamberPackets.prim a b (fun s y => L (f s y)) t x = L (ChamberPackets.prim a b f t x) :=
  L.intervalIntegral_comp_comm (hf.intervalIntegrable x ..)

lemma Good.iter_prim (hf : Good f) (n : ℕ) (a b t : ℝ) :
    iteratedFDeriv ℝ n (ChamberPackets.prim a b f t) =
      ChamberPackets.prim a b (fun s => iteratedFDeriv ℝ n (f s)) t :=
  funext fun _ => (hf.smoothIntegrand _ _).iter_interval trivial (nat_le_infty n)

lemma Good.fderiv_prim (hf : Good f) (a b t : ℝ) :
    _root_.fderiv ℝ (ChamberPackets.prim a b f t) =
      ChamberPackets.prim a b (fun s => _root_.fderiv ℝ (f s)) t := by
  let L := (continuousMultilinearCurryFin1 ℝ E F).toContinuousLinearEquiv.toContinuousLinearMap
  funext x
  have h := (hf.iter 1).prim_map L a b t x
  rw [← hf.iter_prim] at h
  have h' (k : E → F) (y) : L (iteratedFDeriv ℝ 1 k y) = _root_.fderiv ℝ k y := by ext; simp [L]
  simpa only [h'] using h.symm

section
omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace F]

lemma prim_eq (f : ℝ → E → F) (ht : t ∈ Icc a b) (x : E) :
    prim a b f t x = ∫ s in a..t, f s x := by simp [prim, clip_eq ht]

lemma prim_zero : prim a b (0 : ℝ → E → F) = 0 := by funext; simp [prim]

lemma prim_smul (c : ℝ) : prim a b (c • f) = c • prim a b f := by
  funext; simp [prim, intervalIntegral.integral_smul]

lemma prim_eq_zero (ht : t ≤ a) : prim a b f t = 0 := by
  funext
  simp [prim, clip, (min_le_left t b).trans ht]

lemma prim_left : prim a b f a = 0 := prim_eq_zero le_rfl

end

/-! ## Integrating out an extra variable -/

section

variable {P : Type*} [TopologicalSpace P] [T2Space P]
  [MeasurableSpace P] [OpensMeasurableSpace P]

omit [FiniteDimensional ℝ E] [CompleteSpace F] in
lemma good_of_integral {K : Set P} (μ : Measure P) [IsFiniteMeasureOnCompacts μ]
    {f : ℝ → P → E → F} (hk : IsCompact K)
    (hf : CxBOn (fun pt : P × TimeR => f pt.2.time pt.1) (K ×ˢ univ) univ) :
    Good (fun t x => ∫ p in K, f t p x ∂μ) := by
  refine .of_cxROn ⟨hf.cx.integral_param μ le_rfl hk isOpen_univ, ?_⟩
  intro U hU hc k
  obtain ⟨C, h⟩ := hf.jets hU hc k
  refine ⟨μ.real K * C, fun t _ x hx => ?_⟩
  have hc' := (hf.param (I' := K) (fun p => (p, t))
    (by fun_prop) (fun _ hp => ⟨hp, trivial⟩)).cx.of_le (nat_le_infty k)
  exact SpatialContDiffOn.jetAt_integral_const
    (hf := hc') μ hk univ_mem fun p hp => h (p, t) ⟨hp, trivial⟩ x hx

end

lemma Good.with_param [FiniteDimensional ℝ G] {f : ℝ → E × G → F} (hf : Good f)
    {K : Set G} (hk : IsCompact K) :
    CxBOn (fun pt : G × TimeR => fun x => f pt.2.time (x, pt.1)) (K ×ˢ univ) univ := by
  obtain ⟨C, h⟩ := hk.exists_bound_of_continuousOn continuousOn_id
  exact (CxBOn.param hf.cxROn Prod.snd continuousOn_snd (fun _ _ => trivial)).comp_univ
    (cxBOn_id.prodMk (cxBOn_param continuousOn_fst fun _ hp => h _ hp.1))

lemma Good.setIntegral [FiniteDimensional ℝ G] [MeasurableSpace G] [OpensMeasurableSpace G]
    {f : ℝ → E × G → F} (hf : Good f) (μ : Measure G) [IsFiniteMeasureOnCompacts μ]
    {K : Set G} (hk : IsCompact K) :
    Good (fun t x => ∫ p in K, f t (x, p) ∂μ) :=
  good_of_integral μ hk (hf.with_param hk)

lemma Good.integral {f : ℝ → E × ℝ → F} (hf : Good f) (a b : ℝ) :
    Good (fun t x => ∫ p in a..b, f t (x, p)) := by
  simp only [intervalIntegral, ← integral_Icc_eq_integral_Ioc]
  exact (hf.setIntegral volume isCompact_Icc).sub (hf.setIntegral volume isCompact_Icc)

end PressureFeedback.ChamberPackets

end

end OAI.MathematicalPhysics.NavierStokes
