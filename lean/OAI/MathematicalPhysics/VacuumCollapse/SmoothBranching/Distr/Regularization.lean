module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Distr.Wavefront
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.AnalysisCompactIntegral
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsNem
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsIntegral
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.MeanValue
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Realization and regularization

For a test functional on an open set we cut it off and convolve with a mollifier.
The cutoff exhaustions work even in families, being chosen quantitatively.
Inside the domain we get convergence of the resulting integrals to our functional,
giving the realization theorem.

Applied to a distribution this gives a representation `moll` which preserves bounds
on the distribution even in families: late representatives are bounded if
the distribution is, and satisfy the point wave front criterion when it does.
In particular, for ordinary distributions this gives a regularization which
is RF wherever the distribution is clean.

For a compactly supported test, its (real) pairing with the mollified function is
just a test functional applied to *one small translation* of the test, by the mean
value theorem. Thus the estimates (including wave front) are really just translation
estimates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Distr

set_option autoImplicit false

@[expose] public section

noncomputable section

open Filter Set MeasureTheory
open scoped Topology ContDiff FastInstances FastInstances.Normed

open Ultra.Extensions
open scoped Ultra.Grow

open Ultra Stab.Laser
open scoped FastComplex

variable {E F G H : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

/-! ## Passing a test functional through an integral

By Hahn–Banach we can evaluate the functional via a continuous linear map
on jets over any given compact. We use this also for smoothness in parameters.
-/

theorem extend_bound {A : Type} (p : A → Prop) (j : A → F) (f : A → ℝ)
    (zero : ∃ a, p a ∧ j a = 0 ∧ f a = 0)
    (add : ∀ a b, p a → p b → ∃ c, p c ∧ j c = j a + j b ∧ f c = f a + f b)
    (smul : ∀ a (r : ℝ), p a → ∃ c, p c ∧ j c = r • j a ∧ f c = r • f a)
    (C : ℝ) (bound : ∀ a, p a → ‖f a‖ ≤ C * ‖j a‖) :
    ∃ L : F →L[ℝ] ℝ, ∀ a, p a → L (j a) = f a := by
  have uniq a b (ha : p a) (hb : p b) (e : j a = j b) : f a = f b := by
    obtain ⟨c, hc, jc, fc⟩ := smul b (-1) hb
    obtain ⟨d, hd, jd, fd⟩ := add a c ha hc
    apply sub_eq_zero.mp
    simpa only [jd, jc, fd, fc, e, neg_one_smul, add_neg_cancel, norm_zero,
      mul_zero, norm_le_zero_iff, sub_eq_add_neg] using bound d hd
  let V : Submodule ℝ F :=
    { carrier := {x | ∃ a, p a ∧ j a = x}
      zero_mem' := let ⟨a, h, e, _⟩ := zero; ⟨a, h, e⟩
      add_mem' := by
        rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
        obtain ⟨c, h, e, -⟩ := add a b ha hb
        exact ⟨c, h, e⟩
      smul_mem' := by
        rintro r _ ⟨a, ha, rfl⟩
        obtain ⟨c, h, e, -⟩ := smul a r ha
        exact ⟨c, h, e⟩ }
  choose a ha e using show ∀ x : V, ∃ a, p a ∧ j a = x from fun x => x.2
  let L : V →ₗ[ℝ] ℝ :=
    { toFun := f ∘ a
      map_add' := fun x y => by
        obtain ⟨c, h, jc, fc⟩ := add _ _ (ha x) (ha y)
        exact (uniq _ _ (ha (x+y)) h (by rw [jc, e, e, e]; rfl)).trans fc
      map_smul' := fun r x => by
        obtain ⟨c, h, jc, fc⟩ := smul _ r (ha x)
        exact (uniq _ _ (ha (r • x)) h (by rw [jc, e, e]; rfl)).trans fc }
  have bd (x : V) : ‖L x‖ ≤ C * ‖x‖ := by
    have h := bound _ (ha x)
    rw [e] at h
    exact h
  obtain ⟨g, h, -⟩ := exists_extension_norm_eq V (L.mkContinuous C bd)
  refine ⟨g, fun y hy => ?_⟩
  let x : V := ⟨j y, y, hy, rfl⟩
  exact (h x).trans (uniq _ _ (ha x) hy (e x))

section

abbrev JetPaths (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] (K : Set E) (k : ℕ) :=
  (i : Fin (k+1)) → C(K, E [×(i:ℕ)]→L[ℝ] F)

def paths (K : Set E) (k : ℕ) (a : E → F) : JetPaths F K k :=
  fun i => ContinuousMap.mkD (fun x => iteratedFDeriv ℝ i a x) 0

variable {K : Set E} {a : E → F} {k : ℕ}

theorem Test.paths_apply (h : Test a K) (i : Fin (k+1)) (x : K) :
    paths K k a i x = iteratedFDeriv ℝ i a x := by
  have hc : Continuous (fun x : K => iteratedFDeriv ℝ i a x) :=
    (h.cd.continuous_iteratedFDeriv (WithTop.coe_le_coe.mpr le_top)).comp continuous_subtype_val
  rw [paths, ContinuousMap.mkD_of_continuous hc]
  rfl

theorem cd_iter_param {f : G → E → F} {p : G × E}
    (h : ContDiffAt ℝ ∞ (Function.uncurry f) p) (k : ℕ) :
    ContDiffAt ℝ ∞ (fun p => iteratedFDeriv ℝ k (f p.1) p.2) p := by
  induction k with
  | zero =>
    simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply]
    exact (continuousMultilinearCurryFin0 ℝ E F).symm.contDiff.contDiffAt.comp p h
  | succ k ih =>
    simp only [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply]
    exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k+1) => E) F).symm.contDiff.contDiffAt.comp p
      (ContDiffAt.fderiv (m := ∞) (f := fun p : G × E => iteratedFDeriv ℝ k (f p.1))
        (ih.comp (p, p.2) (contDiffAt_fst.fst.prodMk contDiffAt_snd))
        contDiffAt_snd (by simp))

variable [CompactSpace K]

theorem cd_paths {f : G → E → F} {y : G}
    (h : ∀ x ∈ K, ContDiffAt ℝ ∞ (Function.uncurry f) (y, x)) (k : ℕ) :
    ContDiffAt ℝ ∞ (fun z => paths K k (f z)) y :=
  contDiffAt_pi.mpr fun i => contDiffAt_mkD (γ := ⟨Subtype.val, continuous_subtype_val⟩)
    (fun t : K => cd_iter_param (h t t.2) i) (by decide)

variable {L : (E → F) → ℝ} [FiniteDimensional ℝ E]

theorem ContinuousTest.extend_paths (h : ContinuousTest L K) :
    ∃ k, ∃ l : JetPaths F K k →L[ℝ] ℝ, ∀ a, Test a K → l (paths K k a) = L a := by
  obtain ⟨k, C, g⟩ := h.bound_compact (isCompact_iff_compactSpace.mpr inferInstance)
  refine ⟨k, extend_bound _ _ _ ?_ ?_ ?_ C ?_⟩
  · refine ⟨0, .zero, ?_, h.zero⟩
    exact funext fun i => ContinuousMap.ext fun x => by
      rw [Test.zero.paths_apply, iteratedFDeriv_zero]; rfl
  · intro a b ha hb
    refine ⟨_, ha.add hb, funext fun i => ContinuousMap.ext fun x => ?_, h.add ha hb⟩
    rw [(ha.add hb).paths_apply, iteratedFDeriv_add_apply ha.cdAt hb.cdAt,
      ← ha.paths_apply, ← hb.paths_apply]
    rfl
  · intro a c ha
    refine ⟨_, ha.const_smul c, funext fun i => ContinuousMap.ext fun x => ?_, h.smul ha c⟩
    rw [(ha.const_smul c).paths_apply, iteratedFDeriv_const_smul_apply ha.cdAt, ← ha.paths_apply]
    rfl
  · intro a ha
    refine g ha fun x => ?_
    by_cases hx : x ∈ K
    · refine jnorm_le_iff.mpr fun i hi => ?_
      have b := ((paths K k a ⟨i, Nat.lt_succ_of_le hi⟩).norm_coe_le_norm ⟨x, hx⟩).trans
        (norm_le_pi_norm (paths K k a) _)
      rw [ha.paths_apply] at b
      exact b
    · rw [ha.jnorm_zero _ hx]; exact norm_nonneg _

end

theorem path_eval_integral {K : Type} [TopologicalSpace K] [CompactSpace K]
    {I : Type} [Fintype I] {F : I → Type} [∀ i, NormedAddCommGroup (F i)]
    [∀ i, NormedSpace ℝ (F i)] [∀ i, CompleteSpace (F i)]
    {Y : Type} [MeasurableSpace Y] {μ : Measure Y} {f : Y → (i : I) → C(K, F i)}
    (h : Integrable f μ) (i : I) (x : K) :
    (∫ y, f y ∂μ) i x = ∫ y, f y i x ∂μ :=
  (((ContinuousMap.evalCLM ℝ x).comp
    (ContinuousLinearMap.proj (φ := fun i => C(K, F i)) (R := ℝ) i)).integral_comp_comm h).symm

section
variable {K : Set E} {L : (E → F) → ℝ} {f : G → E → F}

theorem ContinuousTest.cd [FiniteDimensional ℝ E] (h : ContinuousTest L K)
    (hc : IsCompact K) {y : G} (hf : ∀ᶠ z in 𝓝 y, Test (f z) K)
    (hs : ∀ x ∈ K, ContDiffAt ℝ ∞ (Function.uncurry f) (y, x)) :
    ContDiffAt ℝ ∞ (fun z => L (f z)) y := by
  let := isCompact_iff_compactSpace.mp hc
  obtain ⟨k, l, g⟩ := h.extend_paths
  exact (l.contDiff.contDiffAt.comp y (cd_paths hs k)).congr_of_eventuallyEq
    (hf.mono fun z hz => (g (f z) hz).symm)

variable [MeasureSpace G] [BorelSpace G] [Measure.IsAddHaarMeasure (volume : Measure G)]
  {s : Set G}

theorem Test.integral (hc : IsCompact K) (hs : IsCompact s)
    (hf : ∀ y ∈ s, Test (f y) K)
    (hd : ∀ y ∈ s, ∀ x ∈ K, ContDiffAt ℝ ∞ (Function.uncurry f) (y, x)) :
    Test (fun x => ∫ y in s, f y x) K := by
  refine .of_compact hc (fun x h => by_contra fun hn => h ?_) fun x hx =>
    contDiffAt_setIntegral_compact hs
      (fun y hy => (hd y hy x hx).comp (x, y) (contDiffAt_snd.prodMk contDiffAt_fst)) (by decide)
  exact setIntegral_eq_zero_of_forall_eq_zero (fun y hy =>
    image_eq_zero_of_notMem_tsupport (fun hx => hn ((hf y hy).support hx)))

theorem ContinuousTest.integral [FiniteDimensional ℝ E] [CompleteSpace F]
    (h : ContinuousTest L K) (hc : IsCompact K) (hs : IsCompact s)
    (hf : ∀ y ∈ s, Test (f y) K)
    (hd : ∀ y ∈ s, ∀ x ∈ K, ContDiffAt ℝ ∞ (Function.uncurry f) (y, x)) :
    L (fun x => ∫ y in s, f y x) = ∫ y in s, L (f y) := by
  let := isCompact_iff_compactSpace.mp hc
  obtain ⟨k, l, g⟩ := h.extend_paths
  have test := Test.integral hc hs hf hd
  have hi : IntegrableOn (fun y => paths K k (f y)) s :=
    ContinuousOn.integrableOn_compact hs fun y hy =>
      (cd_paths (hd y hy) k).continuousAt.continuousWithinAt
  have eq : paths K k (fun x => ∫ y in s, f y x) = ∫ y in s, paths K k (f y) := by
    refine funext fun i => ContinuousMap.ext fun x => ?_
    rw [test.paths_apply, path_eval_integral hi,
      iteratedFDeriv_setIntegral_compact hs
        (fun y hy => ((hd y hy x x.2).comp ((x:E), y)
          (contDiffAt_snd.prodMk contDiffAt_fst)).of_le (WithTop.coe_le_coe.mpr le_top))]
    exact setIntegral_congr_fun hs.measurableSet fun y hy => ((hf y hy).paths_apply i x).symm
  rw [← g _ test, eq, ← l.integral_comp_comm hi]
  exact setIntegral_congr_fun hs.measurableSet fun y hy => g _ (hf y hy)

end

/-! ## One smoothing step -/

theorem dual_function [FiniteDimensional ℝ F] (f : E → (F →L[ℝ] ℝ) → ℝ)
    (add : ∀ x l m, f x (l+m) = f x l + f x m)
    (smul : ∀ x (c : ℝ) l, f x (c • l) = c • f x l)
    (cd : ∀ l, ContDiff ℝ ∞ (fun x => f x l)) :
    ∃ u : E → F, ContDiff ℝ ∞ u ∧ ∀ x (l : F →L[ℝ] ℝ), l (u x) = f x l := by
  obtain ⟨n, e, m, h⟩ := exists_frame F
  refine ⟨(fun x => ∑ i, f x (m i) • e i), .sum (fun i _ => (cd _).smul contDiff_const), ?_⟩
  intro x l
  have he : ∑ i, l (e i) • m i = l := by
    refine ContinuousLinearMap.ext fun v => ?_
    refine Eq.trans ?_ (congrArg l (h v))
    rw [sum_apply, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_apply, smul_eq_mul,
      smul_eq_mul, mul_comm]
  let p : (F →L[ℝ] ℝ) →ₗ[ℝ] ℝ := ⟨⟨f x, add x⟩, smul x⟩
  refine Eq.trans ?_ (congrArg p he)
  rw [map_sum, map_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [map_smul, map_smul]
    exact mul_comm _ _

def cut (χ : E → ℝ) (a : E → F) (x : E) := χ x • a x

theorem Test.cut_right {χ : E → ℝ} {K : Set E} (h : Test χ K) {a : E → F}
    (g : ContDiff ℝ ∞ a) : Test (cut χ a) K :=
  h.smul_right fun _ _ => .of_forall fun _ => g.contDiffAt

variable [FiniteDimensional ℝ E]

section
variable {K : Set E} {χ : E → ℝ} {L : (E → F) → ℝ} {a : E → E → F}

theorem ContinuousTest.cut_cd (h : ContinuousTest L K) (hc : IsCompact K)
    (g : Test χ K) (ha : ContDiff ℝ ∞ (Function.uncurry a)) :
    ContDiff ℝ ∞ (fun y => L (cut χ (a y))) :=
  contDiff_iff_contDiffAt.mpr fun _ =>
    h.cd hc (.of_forall fun _ => g.cut_right <| ha.comp (contDiff_const.prodMk contDiff_id))
      fun _ _ => ((g.cd.comp contDiff_snd).smul ha).contDiffAt

omit [FiniteDimensional ℝ E] in
theorem ContinuousTest.cut_smul (h : ContinuousTest L K) (g : Test χ K)
    {a : E → F} (ha : ContDiff ℝ ∞ a) (c : ℝ) :
    L (cut χ (fun x => c • a x)) = c • L (cut χ a) := by
  rw [← h.smul (g.cut_right ha)]
  exact congrArg _ (funext fun x => smul_comm (χ x) c (a x))

variable [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]
  [CompleteSpace F]

theorem ContinuousTest.cut_integral (h : ContinuousTest L K) (hc : IsCompact K)
    (g : Test χ K) {s : Set E} (hs : IsCompact s)
    (ha : ContDiff ℝ ∞ (Function.uncurry a)) (zero : ∀ y ∉ s, ∀ x, a y x = 0) :
    (∫ y in s, L (cut χ (a y))) = L (fun x => ∫ y, χ x • a y x) := by
  rw [← h.integral hc hs
    (fun y _ => g.cut_right (a := a y) <| ha.comp (contDiff_const.prodMk contDiff_id))
    (fun _ _ _ _ => ((g.cd.comp contDiff_snd).smul ha).contDiffAt)]
  exact congrArg _ (funext fun x => setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun y hy => by rw [cut, zero y hy, smul_zero]))

end

section
variable [FiniteDimensional ℝ F]
  {K : Set E} {χ ρ : E → ℝ} {L : (E → F →L[ℝ] ℝ) → ℝ}

theorem ContinuousTest.kernel (h : ContinuousTest L K) (hc : IsCompact K)
    (g : Test χ K) (hr : ContDiff ℝ ∞ ρ) :
    ∃ u : E → F, ContDiff ℝ ∞ u ∧
      ∀ y (l : F →L[ℝ] ℝ), l (u y) = L (cut χ (fun x => ρ (y-x) • l)) := by
  have cd y (l : F →L[ℝ] ℝ) : ContDiff ℝ ∞ (fun x => ρ (y-x) • l) :=
    (hr.comp (contDiff_const.sub contDiff_id)).smul contDiff_const
  refine dual_function _ ?_ ?_ fun l =>
    h.cut_cd hc g ((hr.comp (contDiff_fst.sub contDiff_snd)).smul contDiff_const)
  · intro y l m
    rw [← h.add (g.cut_right (cd y l)) (g.cut_right (cd y m))]
    exact congrArg _ (funext fun x => by simp only [cut, smul_add, Pi.add_apply])
  · intro y c l
    rw [← h.cut_smul g (cd y l)]
    exact congrArg (L ∘ cut χ) (funext fun x => smul_comm (ρ (y-x)) c l)

variable [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]

theorem ContinuousTest.smoothing (h : ContinuousTest L K) (hc : IsCompact K)
    (g : Test χ K) {s : Set E} (hs : IsCompact s) (hr : Test ρ s) :
    ∃ u : E → F, ContDiff ℝ ∞ u ∧ ∀ a, Test a univ →
      eval u a = ∫ z in s, L (cut χ (fun x => a (x+z))) * ρ z := by
  obtain ⟨u, hu, eu⟩ := h.kernel hc g hr.cd
  refine ⟨u, hu, fun a ha => ?_⟩
  have first := h.cut_integral hc g ha.compact (a := fun y x => ρ (y-x) • a y)
    ((hr.cd.comp (contDiff_fst.sub contDiff_snd)).smul (ha.cd.comp contDiff_fst))
    (fun y hy x => by rw [image_eq_zero_of_notMem_tsupport hy, smul_zero])
  have second := h.cut_integral hc g hs (a := fun z x => ρ z • a (x+z))
    ((hr.cd.comp contDiff_fst).smul (ha.cd.comp (contDiff_snd.add contDiff_fst)))
    fun z hz x => by
      rw [image_eq_zero_of_notMem_tsupport (fun ht => hz (hr.support ht)), zero_smul]
  rw [eval_set _ ha.tsupp]
  simp_rw [eu]
  rw [first]
  refine Eq.trans ?_ (Eq.trans second.symm ?_)
  · refine congrArg L (funext fun x => ?_)
    rw [← integral_add_left_eq_self _ x]
    simp only [add_sub_cancel_left]
  · exact setIntegral_congr_fun hs.measurableSet fun z _ =>
      (h.cut_smul g (ha.cd.comp (contDiff_id.add contDiff_const)) (ρ z)).trans (mul_comm _ _)

end

variable [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]

theorem exists_weight {s : Set E} {x : E} (hs : s ∈ 𝓝 x) :
    ∃ ρ : E → ℝ, Test ρ s ∧ (∀ y, 0 ≤ ρ y) ∧ ∫ y in s, ρ y = 1 := by
  obtain ⟨b, h, e⟩ := exists_bump hs
  let q y := b y * b y
  have ht : Test q s := h.smul_left fun _ _ => h.sm
  have hn y : 0 ≤ q y := mul_self_nonneg _
  let m := ∫ y in s, q y
  have hm : 0 < m := by
    unfold m
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun y hy => image_eq_zero_of_notMem_tsupport (fun t => hy (ht.support t)))]
    exact integral_pos_of_integrable_nonneg_nonzero (x := x) ht.cd.continuous ht.integrable hn
      (by simp only [q, e.eq_of_nhds, Pi.one_apply, one_mul, one_ne_zero, ne_eq, not_false_eq_true])
  exact ⟨_, ht.const_smul m⁻¹, fun y => mul_nonneg (inv_nonneg.mpr hm.le) (hn y),
    (integral_const_mul ..).trans (inv_mul_cancel₀ hm.ne')⟩

/-! ## Mollified representatives -/

open Metric

def width (i : RIdx) : ℝ := 1 / ((@RIdx.index i : ℝ) + 1)

theorem width_pos (i : RIdx) : 0 < width i :=
  one_div_pos.mpr (by positivity)

theorem width_near {i : Hy RIdx} (hi : Near tail i) : Near (𝓝 0) (width i) :=
  hi.map (tendsto_map'_iff.mpr tendsto_one_div_add_atTop_nhds_zero_nat)

def deep (s : Set E) (i : RIdx) : Set E :=
  closedBall 0 (@RIdx.index i) ∩ {x | ∀ z, z ∉ s → width i ≤ dist x z}

section
omit [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]

theorem deep_compact (s : Set E) (i : RIdx) : IsCompact (deep s i) :=
  (isCompact_closedBall ..).inter_right <| by
    simp_rw [ofPred_forall]
    exact isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_le continuous_const (continuous_id.dist continuous_const)

omit [FiniteDimensional ℝ E] [NormedSpace ℝ E] in
theorem deep_nhds {s : Set E} {i : RIdx} {x : E} (hx : x ∈ deep s i) : s ∈ 𝓝 x :=
  mem_of_superset (ball_mem_nhds x (width_pos i))
    fun z hz => by_contra fun hn => not_lt_of_ge (hx.2 z hn) ((dist_comm x z).trans_lt hz)

end

variable {s : Set E}

def StepOK (L : (E → F →L[ℝ] ℝ) → ℝ) (s : Set E) (i : RIdx) (u : E → F) : Prop :=
  ContDiff ℝ ∞ u ∧ ∀ a, Test a univ → ∃ z, ‖z‖ ≤ width i ∧
    (Function.support (fun x => a (x+z)) ⊆ deep s i → eval u a = L (fun x => a (x+z)))

/-- Use mollifiers at steps 1/(n+1), after smooth cutoffs. We record just
the mean-value property needed later. -/
def steps (L : (E → F →L[ℝ] ℝ) → ℝ) (s : Set E) : Sq (E → F) :=
  fun [i : RIdx] => Classical.epsilon (StepOK L s i)

theorem ContinuousTest.step [FiniteDimensional ℝ F] {L : (E → F →L[ℝ] ℝ) → ℝ}
    (h : ContinuousTest L s) [i : RIdx] :
    StepOK L s i (steps L s) := by
  obtain ⟨χ, g, e⟩ := exists_cutoff (deep_compact s i) (fun _ => deep_nhds)
  let B := closedBall (0:E) (width i)
  have hc : IsCompact B := isCompact_closedBall ..
  have hn := closedBall_mem_nhds (0:E) (width_pos i)
  have hb : IsConnected B := ⟨nonempty_of_mem hn, (convex_closedBall _ _).isPreconnected⟩
  obtain ⟨ρ, hr, hp, one⟩ := exists_weight hn
  have hl := h.mono g.support
  obtain ⟨u, hu, eq⟩ := hl.smoothing g.compact g.tsupp hc hr
  refine Classical.epsilon_spec ⟨u, hu, fun a ha => ?_⟩
  have c : ContinuousOn (fun z => L (cut χ (fun x => a (x+z)))) B :=
    (hl.cut_cd g.compact g.tsupp (a := fun z x => a (x+z))
      (ha.cd.comp (contDiff_snd.add contDiff_fst))).continuous.continuousOn
  obtain ⟨z, hz, E⟩ := exists_eq_const_mul_setIntegral_of_nonneg hb hc.measurableSet c
    hr.integrable.integrableOn ((c.mul hr.cd.continuous.continuousOn).integrableOn_compact hc)
    (fun _ _ => hp _)
  rw [one, mul_one] at E
  refine ⟨z, (mem_closedBall_zero_iff.mp hz), fun hs => (eq a ha).trans (E.trans ?_)⟩
  refine congrArg L (funext fun x => ?_)
  by_cases hy : a (x+z) = 0
  · rw [cut, hy, smul_zero]
  · rw [cut, (e x (hs hy)).eq_of_nhds, Pi.one_apply, one_smul]

attribute [irreducible] steps

def shift (z : E) (a : E → F) (x : E) := a (x+z)

variable {i : Hy RIdx} {x : E} {y z : Hy E}

section
omit [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]
  [FiniteDimensional ℝ E] [NormedSpace ℝ E]

theorem deep_ev {s : Hy (Set E)} (hi : Near tail i) (hy : Near (𝓝 x) y)
    (hs : ∀ z : Hy E, Near (𝓝 x) z → Ev (z ∈ s)) :
    Ev (y ∈ deep s i) := by
  have hn : Near atTop (fun [UIdx] => (@RIdx.index i : ℝ)) :=
    hi.map (f := fun i => (@RIdx.index i : ℝ)) (tendsto_map'_iff.mpr tendsto_natCast_atTop_atTop)
  have e : Ev (‖y‖ ≤ @RIdx.index i) := by
    filter_upwards [hy.norm.ev (gt_mem_nhds (lt_add_one ‖x‖)),
      near_atTop.mp hn (‖x‖+1)] with _ h g
    exact (lt_of_lt_of_le h g).le
  refine Ev.and (e.mono fun h => mem_closedBall_zero_iff.mpr h)
    (ev_forall.mpr fun z => ev_imp.mpr fun hz => ?_)
  by_contra h
  refine ev_not.mp hz (hs z (hy.tendsto.congr_dist ?_))
  exact squeeze_zero' (.of_forall fun _ => dist_nonneg)
    ((ev_not.mpr h).mono fun h => (lt_of_not_ge h).le) (width_near hi).tendsto

theorem back_near (hz : Near (𝓝 0) z) (h : Near (𝓝 x) (y + z)) : Near (𝓝 x) y := by
  simpa only [sub_zero, add_sub_cancel_right] using h.sub hz

end

variable [FiniteDimensional ℝ F]

/-- Late steps evaluated against tests on a fixed compact. The functional may vary,
with domains locally containing a neighborhood of each point of the compact. -/
theorem step_shift {L : Hy ((E → F →L[ℝ] ℝ) → ℝ)} {s : Hy (Set E)}
    (h : Ev (ContinuousTest L s)) (hi : Near tail i) {K : Set E} (hc : IsCompact K)
    (hs : ∀ x ∈ K, ∀ y : Hy E, Near (𝓝 x) y → Ev (y ∈ s))
    {a : Hy (E → F →L[ℝ] ℝ)} (ha : Ev (Test a K)) :
    ∃ z : Hy E, Ev (‖z‖ ≤ width i) ∧ Near (𝓝 0) z ∧
      Ev (eval (sample (steps L s) i) a = L (shift z a)) := by
  have e : Ev (StepOK L s i (sample (steps L s) i)) := by
    filter_upwards [h] with _ h
    let : RIdx := i
    exact h.step
  obtain ⟨z, hz⟩ := ev_exists.mp
    ((e.and ha).mono fun p => p.1.2 a (p.2.mono (subset_univ _)))
  have g : Near (𝓝 0) z := squeeze_zero_norm' (hz.mono fun p => p.1) (width_near hi).tendsto
  have sub : Ev (Function.support (shift z a) ⊆ deep s i) := by
    refine ev_forall.mpr fun y => ev_imp.mpr fun hy => ?_
    have ey : Ev (y + z ∈ K) := by
      filter_upwards [ha, hy] with _ ha h using ha.support (subset_tsupport a h)
    obtain ⟨x, hx, g'⟩ := hc.exists_near ey
    exact deep_ev hi (back_near g g') (hs x hx)
  refine ⟨z, hz.mono (fun p => p.1), g, ?_⟩
  filter_upwards [hz, sub] with _ h s using h.2 s

section
variable {L : (E → F →L[ℝ] ℝ) → ℝ}

theorem ContinuousTest.conv_step (h : ContinuousTest L s) (hs : IsOpen s)
    {a : E → F →L[ℝ] ℝ} (ha : Test a s) :
    Conv (eval (steps L s) a) (L a) := by
  obtain ⟨K, hK, hc, sub⟩ := exists_mem_nhdsSet_isCompact_mapsTo continuous_id ha.compact hs ha.support
  have e : ∀ᶠ z in 𝓝 (0:E), ∀ y ∈ tsupport a, y - z ∈ K :=
    IsCompact.eventually_forall_of_forall_eventually ha.compact fun y hy =>
      (continuousAt_snd.sub continuousAt_fst).eventually (show ∀ᶠ w in 𝓝 (y-0), w ∈ K from
        by rw [sub_zero]; exact mem_nhdsSet_iff_forall.mp hK y hy)
  have t : ∀ᶠ z in 𝓝 (0:E), Test (shift z a) K := by
    filter_upwards [e] with z hz
    exact .of_compact hc (fun x h => by
      simpa only [add_sub_cancel_right] using hz (x+z) (subset_tsupport a h))
      fun _ _ => (ha.cd.comp (contDiff_id.add contDiff_const)).contDiffAt
  have c := ((h.mono sub).cd hc t
    (fun _ _ => (ha.cd.comp (contDiff_snd.add contDiff_fst)).contDiffAt)).continuousAt
  refine tendsto_iff_near.mpr fun i hi => ?_
  obtain ⟨z, -, hz, g⟩ := step_shift (.of_forall h) hi ha.compact
    (fun x hx _ hy => hy.mem (hs.mem_nhds (ha.support hx))) (.of_forall ha.tsupp)
  have id : shift 0 a = a := funext fun x => congrArg a (add_zero x)
  rw [← congrArg L id]
  exact (hz.map c).congr (g.mono fun h => h.symm)

theorem ContinuousTest.weak_step (h : ContinuousTest L s) (hs : IsOpen s) (hx : x ∈ s) :
    Weak (steps L s) x :=
  ⟨.of_forall (fun _ _ => h.step.1.contDiffAt), s, hs.mem_nhds hx,
    fun _ ha => ⟨_, h.conv_step hs ha⟩⟩

/-- Realization (field `realizes`). -/
theorem realizes_aux (h : ContinuousTest L s) (hs : IsOpen s) :
    (∀ x ∈ s, Weak (realize L s) x) ∧ (∀ a, Test a s → pair (realize L s) a = L a) := by
  unfold realize
  exact Classical.epsilon_spec (p := fun u : Sq (E → F) => (∀ x ∈ s, Weak u x) ∧
    ∀ a, Test a s → pair u a = L a) ⟨steps L s, fun _ => h.weak_step hs,
    fun _ ha => (h.conv_step hs ha).sqlim_eq⟩

end

omit [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]
  [FiniteDimensional ℝ F] in
theorem ContinuousTest.preclm {L : (E → F) → G} (h : ContinuousTest L s) (hs : IsOpen s)
    (T : H →L[ℝ] F) :
    ContinuousTest (fun a : E → H => L (fun x => T (a x))) s := by
  refine .of_halo hs (fun a b ha hb => ?_) (fun a ha c => ?_) fun x hx _ ha =>
    ((ha.btest (hs.mem_nhds hx)).clm T).bound_continuous h
  · rw [← h.add (ha.clm T) (hb.clm T)]
    exact congrArg _ (funext fun x => map_add T (a x) (b x))
  · rw [← h.smul (ha.clm T)]
    exact congrArg _ (funext fun x => map_smul T c (a x))

theorem dotRealizes_aux {I : Type} [Fintype I] {L : (E → I → ℝ) → ℝ}
    (h : ContinuousTest L s) (hs : IsOpen s) :
    (∀ x ∈ s, Weak (dotRealize L s) x) ∧ (∀ a, Test a s → dotPair (dotRealize L s) a = L a) := by
  obtain ⟨w, e⟩ := realizes_aux (h.preclm hs dotDual.symm.toContinuousLinearMap) hs
  unfold dotRealize
  refine Classical.epsilon_spec (p := fun u : Sq (E → I → ℝ) =>
    (∀ x ∈ s, Weak u x) ∧ ∀ a, Test a s → dotPair u a = L a) ⟨_, w, fun a ha => ?_⟩
  exact (e _ ha.dual).trans (congrArg L (funext fun x => dotDual.symm_apply_apply (a x)))

/-! ## Mollifying a distribution -/

def moll (u : Sq (E → F)) : Sq (E → F) :=
  steps (pair u) {x | Weak u x}

theorem continuousTest_weak (u : Sq (E → F)) :
    ContinuousTest (pair (G := ℝ) u) {x | Weak u x} :=
  continuousTest_pair fun _ hw => hw

theorem cd_moll (u : Sq (E → F)) [RIdx] : ContDiff ℝ ∞ (moll u) :=
  (continuousTest_weak u).step.1

theorem Weak.moll_same {u : Sq (E → F)} (hu : Weak u x) : moll u =ᵈ[x] u := by
  have hs : IsOpen {x | Weak u x} := isOpen_iff_mem_nhds.mpr fun _ => Weak.eventually
  have h := continuousTest_weak u
  exact .of_pair (hs.mem_nhds hu) (h.weak_step hs hu) hu fun _ ha =>
    (h.conv_step hs ha).sqlim_eq

attribute [irreducible] moll

omit [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)] in
theorem HaloTest.shifted {a : Hy (E → G)} (ha : HaloTest a x) (hz : Near (𝓝 0) z) :
    HaloTest (shift z a) x :=
  .of_supp ((ha.cb _).comp (cnear_id.add (CNear.const hz))) fun _ hy =>
    back_near hz (ha.near_of_mem <| hy.mono fun h => subset_tsupport a h)

variable {u : Hy (Sq (E → F))}

theorem hsm_moll (i : Hy RIdx) : HSm (sample (moll u) i) x := by
  refine .of_cd fun _ _ => ?_
  apply Ev.of_forall
  intro j
  let : RIdx := i
  exact (cd_moll u).contDiffAt

theorem moll_shift (h : HWeak u x) (hi : Near tail i)
    {a : Hy (E → F →L[ℝ] ℝ)} (ha : ∀ s ∈ 𝓝 x, Ev (Test a s)) :
    ∃ z : Hy E, Ev (‖z‖ ≤ width i) ∧ Near (𝓝 0) z ∧
      Ev (pair (sample (moll u) i) a = pair u (shift z a)) := by
  obtain ⟨K, ⟨hn, hc⟩, g⟩ := (compact_basis_nhds x).mem_iff.mp h.eventually
  simp_rw [pair_const]
  unfold moll
  exact step_shift (.of_forall (continuousTest_weak u)) hi hc
    (fun x hx _ => HWeak.ev (g hx)) (ha K hn)

theorem DB.moll_sample {r : Hy ℝ} (h : DB .base u x r) (hi : Near tail i) :
    DB .base (sample (moll u) i) x r := by
  refine .of_halo .base (hsm_moll i).hweak fun a ha => ?_
  obtain ⟨z, -, hz, g⟩ := moll_shift h.hweak hi ha.support
  exact bd_congr g (h.halo (ha.shifted hz))

theorem PClean.moll_sample {ξ} (h : PClean u x ξ) (hi : Near tail i) :
    PClean (sample (moll u) i) x ξ := by
  refine .of_modulated (h.db.moll_sample hi) h.ne fun σ η he a ha => ?_
  let b : Hy (E → F →L[ℝ] ℂ) := modu σ.K η a
  suffices ∀ l : ℂ →L[ℝ] ℝ, Rapid σ (l (pair (sample (moll u) i) b)) from
    .of_re_im (this Complex.reCLM) (this Complex.imCLM)
  intro l
  obtain ⟨z, -, hz, g⟩ := moll_shift h.db.hweak hi (a := fun y => l.comp (b y))
    fun s hs => (ha.support s hs).mono fun h => (h.plane σ.K η).post _
  let w : Hy ℂ := wave σ.K (η z)
  let c : Hy (E → F →L[ℝ] ℂ) := fun y => w • shift z a y
  have hw : ‖w‖ ≲[Budget.base] 1 := by simp only [w, norm_wave]; exact .rfl
  have hc : HaloTest c x :=
    (ha.shifted hz).bilinear (ContinuousLinearMap.lsmul ℝ ℂ).flip (.const hw)
  refine .of_eq ?_ ((h.modulated σ he hc).clm l)
  filter_upwards [g, (hsm_moll (u := u) i).hweak.on ha, h.db.hweak.on hc,
    ha.ev_test, hc.ev_test] with _ g wm wu ta tc
  rw [← pair_post wm (ta.plane σ.K η), ← pair_post wu (tc.plane σ.K η)]
  refine g.trans (congrArg (pair u) (funext fun y => ?_))
  refine congrArg (fun m => l.comp m) ?_
  change wave σ.K (η (y+z)) • _ = wave σ.K (η y) • w • _
  rw [map_add, wave_add, mul_smul]
  rfl

theorem HClean.moll_sample {ξ} (h : HClean u x ξ) (hi : Near tail i) :
    HClean (sample (moll u) i) x ξ :=
  .of_pclean <| h.localPC.mono fun _ g => g.moll_sample hi

theorem Clean.moll_rf {u : Sq (E → F)} {ξ} (h : Clean u x ξ) : RF (moll u) x ξ :=
  .of_late (h.weak.moll_same.weak h.weak)
    (h.hclean.localPC.mono fun _ g _ hi => g.moll_sample hi)

theorem reg_spec (u : Sq (E → F)) :
    (∀ [RIdx], ContDiff ℝ ∞ (reg u)) ∧
    (∀ x, Weak u x → reg u =ᵈ[x] u) ∧
    ∀ x ξ, Clean u x ξ → RF (reg u) x ξ := by
  let p (v : Sq (E → F)) := (∀ [RIdx], ContDiff ℝ ∞ v) ∧
    (∀ x, Weak u x → v =ᵈ[x] u) ∧ ∀ x ξ, Clean u x ξ → RF v x ξ
  unfold reg
  exact Classical.epsilon_spec (p := p)
    ⟨moll u, cd_moll u, fun _ => Weak.moll_same, fun _ _ => Clean.moll_rf⟩

/-! ## Distributional closeness of late mollifications -/

section
omit [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]

theorem cb_smul_sub_post [FiniteDimensional ℝ G]
    {c : Hy ℝ} {f g : Hy (E → F)} {f₀ : E → F} {a : Hy (F → G)}
    (hf : CNear f f₀ x) (hg : CNear g f₀ x)
    (hd : CB .base (fun y => c • (g y - f y)) x 1)
    (ha : CB .base a (f₀ x) 1) :
    CB .base (fun y => c • (a (g y) - a (f y))) x 1 := by
  refine CNear.cb (f₀ := fun y => fderiv ℝ (cshadow a) (f₀ y)
    (cshadow (fun z => c • (g z - f z)) y)) ⟨?_, ?_⟩
  · have t := ((ha.comp hg).sub (ha.comp hf)).hsm
    exact .of_cd fun _ hy => (t.cd hy).mono fun h => contDiffAt_const.smul h
  · filter_upwards [hf.localTends, hg.localTends, hd.cnear.localTends,
      hf.sm.cd.continuousAt.eventually ha.cnear.localTends] with _ f g d a
    exact f.smul_sub_post g d a (by simp) (by decide)

theorem HaloTest.shift_quotient {a : Hy (E → F)} (ha : HaloTest a x) (hz : Near (𝓝 0) z)
    {c : Hy ℝ} (hc : ‖c • z‖ ≲ 1) :
    HaloTest (c • (shift z a - a)) x := by
  have g : CNear (fun y => y + z) (fun y => y) x := by
    simpa only [Pi.add_def, add_zero] using cnear_id.add (CNear.const hz) (x := x)
  refine .of_supp (cb_smul_sub_post (c := c) cnear_id g ?_ (ha.cb x)) ?_
  · simp only [add_sub_cancel_left]
    exact .const (Budget.bound_base.mpr hc)
  · intro y hy
    by_cases h : Ev (a y ≠ 0)
    · exact ha.near_of_mem <| h.mono fun h => subset_tsupport _ h
    · refine (ha.shifted hz).near_of_mem ?_
      filter_upwards [hy, ev_not.mpr h] with _ hy h
      refine subset_tsupport _ (fun g => hy ?_)
      simp only [Pi.smul_apply, Pi.sub_apply, g, not_not.mp h, sub_zero, smul_zero]

end

theorem DB.moll_error (h : DB .base u x 1) (hi : Near tail i) :
    DB .base (sample (moll u) i - u) x (width i) := by
  have v := (h.moll_sample hi).hweak
  refine .of_halo .base (v.sub h.hweak) fun a ha => ?_
  obtain ⟨z, w, hz, g⟩ := moll_shift h.hweak hi ha.support
  have p : Ev (0 < width i) := .of_forall (width_pos _)
  have hc : ‖(width i)⁻¹ • z‖ ≲ 1 := by
    simp only [norm_smul, Real.norm_eq_abs]
    ugrow [p, Bound.of_le (.of_forall (norm_nonneg _)) w]
  let b : Hy (E → F →L[ℝ] ℝ) := (width i)⁻¹ • (shift z a - a)
  have hb : ‖pair u b‖ ≲[Budget.base] 1 := h.halo (ha.shift_quotient hz hc)
  have e : Ev (pair (sample (moll u) i - u) a = width i * pair u b) := by
    obtain ⟨s, hs, v⟩ := v
    obtain ⟨t, ht, w⟩ := h.hweak
    filter_upwards [v, w, g, ha.support _ (inter_mem hs ht), (ha.shifted hz).support _ ht]
      with _ v w g ha hshift
    rw [sub_pair (fun x hx => v x hx.1) (fun x hx => w x hx.2) ha, g,
      ← (continuousTest_pair w).sub hshift (ha.mono inter_subset_right)]
    unfold b
    rw [pair_smul w (hshift.sub (ha.mono inter_subset_right)), smul_eq_mul,
      mul_inv_cancel_left₀ (width_pos i).ne']
  refine bd_congr e ?_
  simp only [norm_mul, Real.norm_eq_abs] at hb ⊢
  ugrow [hb]

theorem DB.moll_dnear {b : Budget} (h : DB .base u x 1) (hi : Near tail i)
    (hw : width i ≺[b] 1) :
    sample (moll u) i ≈ᵈ[b, x] u :=
  ⟨_, hw, (h.moll_error hi).mono_budget (Budget.base_le _)⟩

theorem exists_late_moll (b : Budget) :
    ∃ i : Hy RIdx, Near tail i ∧ width i ≺[b] 1 := by
  obtain ⟨c, hc, p⟩ := b.exists_eps
  have t : Tendsto width tail (𝓝 0) := tendsto_map'_iff.mpr tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨i, hi, g⟩ := exists_near_ev (fun i => width i < c) (p.mono fun h => t.eventually (gt_mem_nhds h))
  refine ⟨i, hi, fun hn => hc (hn.trans (.of_le (.of_forall (width_pos i).le) ?_))⟩
  exact g.mono fun h => h.le

/-! ## Gluing distribution germs -/

omit [FiniteDimensional ℝ F] in
theorem Same.scalar_mul {v w : Sq (E → F)} (h : v =ᵈ[x] w) {f : E → ℝ} (hf : Sm f x) :
    f • v =ᵈ[x] f • w :=
  h.clm_apply ((Sm.const (ContinuousLinearMap.lsmul ℝ ℝ (E := F))).clm_apply hf)

-- First glue on a compact by partition of unity. Then use this to construct
-- a test functional on the whole open set, and apply realization.

omit [FiniteDimensional ℝ F] in
theorem glue_compact {u : E → Sq (E → F)} {K : Set E} (hc : IsCompact K)
    (h : ∀ x ∈ K, ∀ᶠ y in 𝓝 x, u x =ᵈ[y] u y) :
    ∃ v : Sq (E → F), ∀ x ∈ K, v =ᵈ[x] u x := by
  let p (f : E → ℝ) := ∃ v : Sq (E → F), ∀ x ∈ K, v =ᵈ[x] f • u x
  refine (cutoff_induction (P := p) hc ?_ ?_ ?_).elim ?_
  · exact ⟨0, fun x _ => .of_forall fun y => (zero_smul ℝ (u x y)).symm⟩
  · rintro f g - - ⟨v, hv⟩ ⟨w, hw⟩
    exact ⟨_, fun x hx => ((hv x hx).add (hw x hx)).trans
      (.of_forall fun y => (add_smul (f y) (g y) (u x y)).symm)⟩
  · intro x hx
    refine ⟨_, h x hx, fun f hf => ⟨f • u x, fun y _ => ?_⟩⟩
    by_cases hy : y ∈ tsupport f
    · exact Same.scalar_mul (hf.support hy) hf.sm
    · refine Same.of_eq ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hy] with z hz
      intro i
      change f z • u x z = f z • u y z
      rw [hz, Pi.zero_apply, zero_smul, zero_smul]
  · rintro f ⟨-, e, v, g⟩
    exact ⟨v, fun x hx => (g x hx).trans (.of_eq ((e x hx).mono fun y h _ => by
      change f y • u x y = _
      rw [h, Pi.one_apply, one_smul]))⟩

theorem glue_aux (hs : IsOpen s) (u : E → Sq (E → F))
    (hu : ∀ x ∈ s, Weak (u x) x)
    (h : ∀ x ∈ s, ∀ᶠ y in 𝓝 x, u x =ᵈ[y] u y) :
    ∃ v : Sq (E → F), ∀ x ∈ s, v =ᵈ[x] u x := by
  let L (a : E → F →L[ℝ] ℝ) :=
    pair (@Classical.epsilon (Sq (E → F)) _
      (fun v => ∀ x ∈ tsupport a, v =ᵈ[x] u x)) a
  have agree {K} (sub : K ⊆ s) {v : Sq (E → F)} (g : ∀ x ∈ K, v =ᵈ[x] u x)
      {a} (ha : Test a K) : L a = pair v a := by
    have e := Classical.epsilon_spec (p := fun v : Sq (E → F) => ∀ x ∈ tsupport a, v =ᵈ[x] u x)
      ⟨v, fun x hx => g x (ha.support hx)⟩
    exact pair_congr (fun x hx => (e x hx).trans (g x (ha.support hx)).symm)
      (fun x hx => (g x (ha.support hx)).weak (hu x (sub (ha.support hx)))) ha.tsupp
  have local_test {K} (hc : IsCompact K) (sub : K ⊆ s) :
      (∀ ⦃a b⦄, Test a K → Test b K → L (a + b) = L a + L b) ∧
      (∀ ⦃a⦄, Test a K → ∀ c : ℝ, L (c • a) = c • L a) ∧
      (∃ k C, TestBound L K k C) := by
    obtain ⟨v, g⟩ := glue_compact hc (fun x hx => h x (sub hx))
    have w x hx := (g x hx).weak (hu x (sub hx))
    obtain ⟨k, C, b⟩ := (continuousTest_pair (G := ℝ) w).bound_compact hc
    refine ⟨fun _ _ ha hb => ?_, fun _ ha c => ?_, k, C, fun _ ha _ g' => ?_⟩
    · rw [agree sub g (ha.add hb), agree sub g ha, agree sub g hb, pair_add w ha hb]
    · rw [agree sub g (ha.const_smul c), agree sub g ha, pair_smul w ha]
    · rw [agree sub g ha]
      exact b ha g'
  have ct : ContinuousTest L s := by
    refine ⟨fun _ _ ha hb => ?_, fun _ ha =>
      (local_test ha.compact ha.support).2.1 ha.tsupp, fun x hx => ?_⟩
    · exact (local_test (IsCompact.union ha.compact hb.compact)
        (union_subset ha.support hb.support)).1
          (ha.tsupp.mono subset_union_left) (hb.tsupp.mono subset_union_right)
    · obtain ⟨K, ⟨hn, hc⟩, sub⟩ := (compact_basis_nhds x).mem_iff.mp (hs.mem_nhds hx)
      exact ⟨K, hn, (local_test hc sub).2.2⟩
  obtain ⟨w, e⟩ := realizes_aux ct hs
  refine ⟨_, fun x hx => .of_pair (inter_mem (hs.mem_nhds hx) (h x hx)) (w x hx) (hu x hx)
    fun a ha => (e _ (ha.mono inter_subset_left)).trans
      (agree inter_subset_left (fun _ hy => hy.2) ha)⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Distr
