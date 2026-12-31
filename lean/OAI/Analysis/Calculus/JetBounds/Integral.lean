module

public import OAI.Analysis.Calculus.JetBounds.Limit
public import OAI.Analysis.Calculus.JointSpatial.DifferentiationUnderIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Jet bounds for integrals

The basic interface `IntegralJetAt` expresses that a k-jet is an integral of
k-jets (e.g. by differentiation under the integral). This allows passing
to the integral without losses, in both the jet norm and the jet distance.

Criterion via integrable bounds on jets (in finite dimension, only need
measurability of the function values as opposed to all derivatives);
applications to compact parameter integrals and intervals.
-/

open OAI.Analysis.Calculus.JointSpatial
open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis.Calculus

@[expose] public noncomputable section

open Filter Set
open scoped Topology ContDiff NormEstimates.FastNormed

namespace JetBounds

open _root_.MeasureTheory

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

section
variable {P : Type*} [MeasurableSpace P]
variable {k : ℕ} {μ : Measure P} {f : P → E → F} {x y : E} {σ r : ℝ} {A : P → ℝ}

/-- The k-jet of g at x is the integral of k-jets of f(p,·) at x. -/
structure IntegralJetAt (k : ℕ) (μ : Measure P) (f : P → E → F) (g : E → F) (x : E) : Prop where
  smooth : ContDiffAt ℝ k g x
  int : ∀ i ≤ k, Integrable (fun p => iteratedFDeriv ℝ i (f p) x) μ
  eq : ∀ i ≤ k, iteratedFDeriv ℝ i g x = ∫ p, iteratedFDeriv ℝ i (f p) x ∂μ

namespace IntegralJetAt

variable {g : E → F}

theorem zero : IntegralJetAt k μ (fun _ _ => (0 : F)) (fun _ => 0) x := by
  change IntegralJetAt k μ (fun _ => 0) 0 x
  exact ⟨contDiffAt_const, fun i _ => by simp; exact integrable_zero P (E [×i]→L[ℝ] F) μ, by simp⟩

theorem int_djet {f' : P → E → F} {g' : E → F}
    (h : IntegralJetAt k μ f g x) (h' : IntegralJetAt k μ f' g' y) :
    Integrable (fun p => djet k σ r (f p) x (f' p) y) μ := by
  simp only [djet, dist_eq_norm]
  exact integrable_finsetSum _ fun i hi =>
    let hi := Finset.mem_range_succ_iff.mp hi
    ((h.int i hi).sub (h'.int i hi)).norm.const_mul _

theorem djet_le {f' : P → E → F} {g' : E → F}
    (h : IntegralJetAt k μ f g x) (h' : IntegralJetAt k μ f' g' y) :
    djet k σ r g x g' y ≤ ∫ p, djet k σ r (f p) x (f' p) y ∂μ := by
  simp only [djet, dist_eq_norm]
  rw [integral_finsetSum]
  · refine Finset.sum_le_sum fun i hi => ?_
    have hi := Finset.mem_range_succ_iff.mp hi
    rw [integral_const_mul, h.eq i hi, h'.eq i hi, ← integral_sub (h.int i hi) (h'.int i hi)]
    exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (jetWeight_nonneg ..)
  · intro i hi
    have hi := Finset.mem_range_succ_iff.mp hi
    exact ((h.int i hi).sub (h'.int i hi)).norm.const_mul _

theorem int_jetNorm (h : IntegralJetAt k μ f g x) :
    Integrable (fun p => jetNorm k σ r (f p) x) μ := by
  simpa using h.int_djet (σ := σ) (r := r) (y := x) .zero

theorem jetAt (h : IntegralJetAt k μ f g x) :
    JetBoundAt k σ r g x (∫ p, jetNorm k σ r (f p) x ∂μ) :=
  ⟨h.smooth, by simpa using h.djet_le (σ := σ) (r := r) (y := x) .zero⟩

theorem bound (h : IntegralJetAt k μ f g x)
    (hA : Integrable A μ) (ha : ∀ᵐ p ∂μ, JetBoundAt k σ r (f p) x (A p)) :
    JetBoundAt k σ r g x (∫ p, A p ∂μ) :=
  h.jetAt.weaken (integral_mono_ae h.int_jetNorm hA (ha.mono fun _ hp => hp.le))

/-- If locally all contributions are in a set, an integral jet formula on the
set gives one for the whole integral. -/
theorem of_set {S : Set P}
    (h : IntegralJetAt k (μ.restrict S) f (fun x => ∫ y in S, f y x ∂μ) x)
    (hc : ∀ᶠ z in 𝓝 x, ∀ y ∉ S, f y z = 0) :
    IntegralJetAt k μ f (fun x => ∫ y, f y x ∂μ) x := by
  have he : (fun x => ∫ y in S, f y x ∂μ) =ᶠ[𝓝 x] fun x => ∫ y, f y x ∂μ :=
    hc.mono fun _ hz => setIntegral_eq_integral_of_forall_compl_eq_zero hz
  have hz (i) (y) (hy : y ∉ S) : iteratedFDeriv ℝ i (f y) x = 0 := by
    have h0 : f y =ᶠ[𝓝 x] 0 := hc.mono fun _ hz => hz y hy
    rw [(h0.iteratedFDeriv (𝕜 := ℝ) i).self_of_nhds]
    simp
  exact ⟨h.smooth.congr_of_eventuallyEq he.symm, fun i hi =>
    IntegrableOn.integrable_of_forall_notMem_eq_zero (s := S)
      (f := fun y => iteratedFDeriv ℝ i (f y) x) (h.int i hi) (hz i),
    fun i hi => (he.symm.iteratedFDeriv (𝕜 := ℝ) i).self_of_nhds.trans ((h.eq i hi).trans
      (setIntegral_eq_integral_of_forall_compl_eq_zero (hz i)))⟩

theorem integrable (h : IntegralJetAt k μ f g x) :
    Integrable (fun y => f y x) μ := by
  rw [← (continuousMultilinearCurryFin0 ℝ E F).symm.toContinuousLinearEquiv.integrable_comp_iff]
  simpa [iteratedFDeriv_zero_eq_comp] using h.int 0 k.zero_le

theorem deriv (h : IntegralJetAt 1 μ f g x) :
    Integrable (fun y => fderiv ℝ (f y) x) μ ∧
    fderiv ℝ g x = ∫ y, fderiv ℝ (f y) x ∂μ := by
  let E₁ := (continuousMultilinearCurryFin1 ℝ E F).toContinuousLinearEquiv
  have e (u : E → F) : fderiv ℝ u x = E₁ (iteratedFDeriv ℝ 1 u x) :=
    ContinuousLinearMap.ext fun v => (iteratedFDeriv_one_apply (fun _ => v)).symm
  simp only [e]
  constructor
  · exact E₁.toContinuousLinearMap.integrable_comp (h.int 1 le_rfl)
  · rw [h.eq 1 le_rfl, E₁.integral_comp_comm]

theorem deriv_apply (h : IntegralJetAt 1 μ f g x) (v : E) :
    fderiv ℝ g x v = ∫ y, fderiv ℝ (f y) x v ∂μ := by
  rw [(deriv h).2, ContinuousLinearMap.integral_apply (deriv h).1]

theorem hasFDerivAt (h : IntegralJetAt 1 μ f g x) :
    HasFDerivAt g (∫ p, fderiv ℝ (f p) x ∂μ) x := by
  rw [← h.deriv.2]
  exact (h.smooth.differentiableAt (by simp)).hasFDerivAt

end IntegralJetAt

/-! ## Dominated families -/

variable {S : Set E}

theorem SmoothIntegrand.integralJetAt (hf : SmoothIntegrand k f μ S) (hx : x ∈ S) :
    IntegralJetAt k μ f (fun y => ∫ p, f p y ∂μ) x :=
  ⟨hf.contDiffAt hx, fun _ hi => hf.iter_integrable hx (Nat.cast_le.mpr hi),
    fun _ hi => hf.iter_integral hx (Nat.cast_le.mpr hi)⟩

theorem smoothIntegrand_of_jetNorm (hS : IsOpen S) (hr : 0 < r) (hA : Integrable A μ)
    (hf : ∀ᵐ p ∂μ, JetBoundOn k σ r (f p) S (A p))
    (hm : ∀ i ≤ k, ∀ x ∈ S, AEStronglyMeasurable (fun p => iteratedFDeriv ℝ i (f p) x) μ) :
    SmoothIntegrand k f μ S :=
  ⟨nat_le_infty k, hS, hf.mono (fun _ h _ => h.smooth), fun i hi =>
    DominatedOn.of_bound (hm i (Nat.cast_le.mp hi)) ((hA.mul_const _).div_const _)
      (hf.mono fun _ h x hx => (h x hx).iter_le hr (Nat.cast_le.mp hi))⟩

variable [FiniteDimensional ℝ E]

open ContinuousLinearMap

theorem ae_clm {L : P → E →L[ℝ] F} (h : ∀ v, AEStronglyMeasurable (fun p => L p v) μ) :
    AEStronglyMeasurable L μ := by
  let b := Module.finBasis ℝ E
  let T i := smulRightL ℝ E F (b.coord i).toContinuousLinearMap
  have he : L = fun p => ∑ i, T i (L p (b i)) := by
    ext p v
    rw [sum_apply]
    change L p v = ∑ i, b.repr v i • L p (b i)
    simpa only [map_sum, map_smul] using congrArg (L p) (b.sum_repr v).symm
  rw [he]
  exact Finset.aestronglyMeasurable_fun_sum _ fun i _ =>
    (T i).continuous.comp_aestronglyMeasurable (h _)

theorem ae_deriv {L : P → E →L[ℝ] F}
    (hm : ∀ᶠ y in 𝓝 x, AEStronglyMeasurable (fun p => f p y) μ)
    (hd : ∀ᵐ p ∂μ, HasFDerivAt (f p) (L p) x) :
    AEStronglyMeasurable L μ := by
  refine ae_clm fun v => ?_
  let g (r : ℝ) p := r • (f p (x + r⁻¹ • v) - f p x)
  have hx : Tendsto (fun r : ℝ => x + r⁻¹ • v) atTop (𝓝 x) := by
    simpa using (tendsto_const_nhds (x := x)).add
      (tendsto_inv_atTop_zero.smul (tendsto_const_nhds (x := v)) (M := ℝ))
  have he : ∀ᶠ r in atTop, AEStronglyMeasurable (g r) μ :=
    (hx.eventually hm).mono fun r h => (h.sub hm.self_of_nhds).const_smul r
  obtain ⟨r, hr, h⟩ := exists_seq_forall_of_frequently he.frequently
  exact aestronglyMeasurable_of_tendsto_ae atTop h (hd.mono fun _ hd =>
    hd.lim v (tendsto_atTop_mono (fun _ => le_abs_self _) hr))

theorem ae_iter (hS : IsOpen S)
    (hm : ∀ x ∈ S, AEStronglyMeasurable (fun p => f p x) μ)
    (hd : ∀ x ∈ S, ∀ᵐ p ∂μ, ContDiffAt ℝ k (f p) x) :
    ∀ i ≤ k, ∀ x ∈ S, AEStronglyMeasurable (fun p => iteratedFDeriv ℝ i (f p) x) μ := by
  intro i
  induction i with
  | zero =>
    intro _ x hx
    exact (iterBase E F).symm.continuous.comp_aestronglyMeasurable (hm x hx)
  | succ i ih =>
    intro hi x hx
    simp_rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply]
    refine (iterPeel E F i).symm.continuous.comp_aestronglyMeasurable ?_
    exact ae_deriv (eventually_of_mem (hS.mem_nhds hx) (ih (by omega))) ((hd x hx).mono
      fun _ h => (h.differentiableAt_iteratedFDeriv (Nat.cast_lt.mpr hi)).hasFDerivAt)

theorem smoothIntegrand_of_jetNorm_fd (hS : IsOpen S) (hr : 0 < r) (hA : Integrable A μ)
    (hf : ∀ᵐ p ∂μ, JetBoundOn k σ r (f p) S (A p))
    (hm : ∀ x ∈ S, AEStronglyMeasurable (fun p => f p x) μ) :
    SmoothIntegrand k f μ S :=
  smoothIntegrand_of_jetNorm hS hr hA hf
    (ae_iter hS hm (fun _ hx => hf.mono fun _ h => h.smooth hx))

theorem jetOn_integral (hS : IsOpen S) (hr : 0 < r) (hA : Integrable A μ)
    (hf : ∀ᵐ p ∂μ, JetBoundOn k σ r (f p) S (A p))
    (hm : ∀ x ∈ S, AEStronglyMeasurable (fun p => f p x) μ) :
    JetBoundOn k σ r (fun y => ∫ p, f p y ∂μ) S (∫ p, A p ∂μ) :=
  fun x hx => (SmoothIntegrand.integralJetAt
    (smoothIntegrand_of_jetNorm_fd hS hr hA hf hm) hx).bound hA
    (hf.mono fun _ h => h x hx)

end

/-! ## Compact parameter -/

section
variable {P : Type*} [MeasurableSpace P]
variable {k : ℕ} {μ : Measure P} {f : P → E → F} {x y : E} {σ r : ℝ} {A : P → ℝ}
variable [TopologicalSpace P] [T2Space P] [OpensMeasurableSpace P]
variable {U : Set P} {V : Set E}
variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
variable {K : P → F →L[ℝ] G}

theorem SpatialContDiffOn.weightedIntegralJetAt
    (hf : SpatialContDiffOn k f (U ×ˢ V)) (hU : IsCompact U)
    (hx : V ∈ 𝓝 x) (hK : IntegrableOn K U μ) :
    IntegralJetAt k (μ.restrict U) (fun p y => K p (f p y))
      (fun y => ∫ p in U, K p (f p y) ∂μ) x :=
  SmoothIntegrand.integralJetAt
    ((hf.mono (prod_mono_right interior_subset)).weightedSmooth (nat_le_infty k)
    hU isOpen_interior hK) (mem_interior_iff_mem_nhds.mpr hx)

variable [IsFiniteMeasureOnCompacts μ]

variable (μ) in
theorem SpatialContDiffOn.integralJetAt (hf : SpatialContDiffOn k f (U ×ˢ V))
    (hU : IsCompact U) (hx : V ∈ 𝓝 x) :
    IntegralJetAt k (μ.restrict U) f (fun y => ∫ p in U, f p y ∂μ) x :=
  SmoothIntegrand.integralJetAt
    ((hf.mono (prod_mono_right interior_subset)).smoothIntegrand (nat_le_infty k)
    hU isOpen_interior) (mem_interior_iff_mem_nhds.mpr hx)

theorem SpatialContDiffOn.jetAt_integral (hf : SpatialContDiffOn k f (U ×ˢ V))
    (hU : IsCompact U) (hx : V ∈ 𝓝 x)
    (hA : IntegrableOn A U μ) (ha : ∀ p ∈ U, JetBoundAt k σ r (f p) x (A p)) :
    JetBoundAt k σ r (fun y => ∫ p in U, f p y ∂μ) x (∫ p in U, A p ∂μ) :=
  (SpatialContDiffOn.integralJetAt (hf := hf) μ hU hx).bound hA
    ((ae_restrict_mem hU.measurableSet).mono ha)

variable (μ)
variable {m : ℕ∞ω}

theorem SpatialContDiffOn.jetAt_integral_const
    (hf : SpatialContDiffOn k f (U ×ˢ V)) (hU : IsCompact U) (hx : V ∈ 𝓝 x)
    {C : ℝ} (ha : ∀ p ∈ U, JetBoundAt k σ r (f p) x C) :
    JetBoundAt k σ r (fun y => ∫ p in U, f p y ∂μ) x (μ.real U * C) := by
  simpa using SpatialContDiffOn.jetAt_integral hf
    (μ := μ) hU hx (integrableOn_const hU.measure_ne_top) ha

theorem SpatialContDiffOn.integral_contDiffAt (hf : SpatialContDiffOn m f (U ×ˢ V)) (hm : m ≤ ∞)
    (hU : IsCompact U) (hx : V ∈ 𝓝 x) :
    ContDiffAt ℝ m (fun y => ∫ p in U, f p y ∂μ) x :=
  ((hf.mono (prod_mono_right interior_subset)).smoothIntegrand hm
    hU isOpen_interior).contDiffAt (mem_interior_iff_mem_nhds.mpr hx)

end

/-! ## Joint smoothness -/

theorem compact_tube {X T : Type*} [TopologicalSpace X] [TopologicalSpace T]
    {P : T × X → Prop} {I : Set T} {x : X} (hI : IsCompact I)
    (hp : ∀ t ∈ I, ∀ᶠ p in 𝓝 (t, x), P p) :
    ∀ᶠ y in 𝓝 x, ∀ t ∈ I, P (t, y) :=
  hI.eventually_forall_of_forall_eventually fun t ht =>
    (continuous_swap.tendsto (x, t)).eventually (hp t ht)

section
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Joint smoothness at a point paired with every parameter. -/
def JointC (m : ℕ∞ω) (s : Set P) (f : P → E → F) (x : E) : Prop :=
  ∀ p ∈ s, ContDiffAt ℝ m (Function.uncurry f) (p, x)

namespace JointC

variable {f : P → E → F} {s : Set P} {m : ℕ∞ω} {k : ℕ} {x : E}

theorem of_le {n} (hf : JointC m s f x) (h : n ≤ m) : JointC n s f x :=
  fun p hp => (hf p hp).of_le h

theorem cxOn (hf : JointC m s f x) : SpatialContDiffOn m f (s ×ˢ {x}) :=
  cxOn_of_contDiffAt (by rintro ⟨p, y⟩ ⟨hp, rfl⟩; exact hf _ hp)

theorem slice (hf : JointC m s f x) {p : P} (hp : p ∈ s) : ContDiffAt ℝ m (f p) x :=
  hf.cxOn.smooth ⟨hp, rfl⟩

theorem continuousOn (hf : JointC m s f x) : ContinuousOn (fun p => f p x) s :=
  hf.cxOn.continuousOn.comp (continuousOn_id.prodMk continuousOn_const) (fun _ hp => ⟨hp, rfl⟩)

theorem continuousOn_fderiv (hf : JointC m s f x) (hm : 1 ≤ m) :
    ContinuousOn (fun p => fderiv ℝ (f p) x) s :=
  (hf.cxOn.continuousOn_fderiv hm).comp
    (continuousOn_id.prodMk continuousOn_const) (fun _ hp => ⟨hp, rfl⟩)

theorem cxOn_near (hf : JointC m s f x) (hs : IsCompact s) (hm : m ≠ ∞) :
    ∃ v ∈ 𝓝 x, SpatialContDiffOn m f (s ×ˢ v) := by
  have h := compact_tube hs (fun p hp => (hf p hp).eventually hm)
  exact ⟨_, h, cxOn_of_contDiffAt (fun _ hp => hp.2 _ hp.1)⟩

variable [MeasurableSpace P] [OpensMeasurableSpace P]
    (μ : Measure P) [IsFiniteMeasureOnCompacts μ]

theorem integrableOn (hf : JointC m s f x) (hs : IsCompact s) :
    IntegrableOn (fun p => f p x) s μ :=
  hf.continuousOn.integrableOn_compact hs

theorem integrableOn_fderiv (hf : JointC m s f x) (hs : IsCompact s) (hm : 1 ≤ m) :
    IntegrableOn (fun p => fderiv ℝ (f p) x) s μ :=
  (hf.continuousOn_fderiv hm).integrableOn_compact hs

theorem integralJetAt (hf : JointC k s f x) (hs : IsCompact s) :
    IntegralJetAt k (μ.restrict s) f (fun y => ∫ p in s, f p y ∂μ) x := by
  obtain ⟨_, hx, h⟩ := hf.cxOn_near hs (by simp)
  exact SpatialContDiffOn.integralJetAt (hf := h) μ hs hx

theorem integral_hasFDerivAt (hf : JointC m s f x) (hs : IsCompact s) (hm : 1 ≤ m) :
    HasFDerivAt (fun y => ∫ p in s, f p y ∂μ)
      (∫ p in s, fderiv ℝ (f p) x ∂μ) x :=
  ((hf.of_le hm).integralJetAt μ hs (k := 1)).hasFDerivAt

theorem integral_hasDerivAt {g : P → ℝ → F} {t : ℝ} {g' : P → F}
    (hg : JointC 1 s g t) (hs : IsCompact s)
    (hd : ∀ p ∈ s, HasDerivAt (g p) (g' p) t) :
    HasDerivAt (fun u => ∫ p in s, g p u ∂μ) (∫ p in s, g' p ∂μ) t := by
  refine (hg.integral_hasFDerivAt μ hs le_rfl).hasDerivAt.congr_deriv ?_
  rw [ContinuousLinearMap.integral_apply (hg.integrableOn_fderiv μ hs le_rfl)]
  exact setIntegral_congr_fun hs.measurableSet fun p hp => (hd p hp).deriv

theorem integral_contDiffAt (hf : JointC m s f x) (hs : IsCompact s) (hm : m ≤ ∞) :
    ContDiffAt ℝ m (fun y => ∫ p in s, f p y ∂μ) x := by
  induction m with
  | top => simp at hm
  | coe m =>
    induction m with
    | top =>
      exact contDiffAt_infty.mpr fun k =>
        ((hf.of_le (nat_le_infty k)).integralJetAt μ hs).smooth
    | coe k => exact (integralJetAt (k := k) μ hf hs).smooth

theorem integral_jetAt_const {σ r C : ℝ} (hf : JointC k s f x) (hs : IsCompact s)
    (hj : ∀ p ∈ s, JetBoundAt k σ r (f p) x C) :
    JetBoundAt k σ r (fun y => ∫ p in s, f p y ∂μ) x (μ.real s * C) := by
  obtain ⟨_, hx, h⟩ := hf.cxOn_near hs (by simp)
  exact SpatialContDiffOn.jetAt_integral_const (hf := h) μ hs hx hj

end JointC

end

/-! ## Interval integration -/

variable {k : ℕ} {m : ℕ∞ω} {a b σ r : ℝ} {x : E} {V : Set E} {f : ℝ → E → F}

theorem compact_joint_cx {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]
    {f : T → E → F} {I : Set T} (hI : IsCompact I)
    (hf : ∀ t ∈ I, ContDiffAt ℝ k (Function.uncurry f) (t, x)) :
    ∃ V ∈ 𝓝 x, SpatialContDiffOn k f (I ×ˢ V) :=
  JointC.cxOn_near hf hI (by simp)

private noncomputable def sgn (a b : ℝ) : ℝ := if a ≤ b then 1 else -1

private theorem int_sgn (g : ℝ → F) :
    ∫ t in a..b, g t = sgn a b • ∫ t in uIcc a b, g t := by
  rw [sgn]
  split_ifs with h
  · rw [uIcc_of_le h, integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le h, one_smul]
  · rw [uIcc_of_ge (le_of_not_ge h), integral_Icc_eq_integral_Ioc,
      intervalIntegral.integral_of_ge (le_of_not_ge h), neg_smul, one_smul]

namespace SpatialContDiffOn

theorem interval_contDiffAt (hf : SpatialContDiffOn m f (uIcc a b ×ˢ V)) (hm : m ≤ ∞)
    (hx : V ∈ 𝓝 x) :
    ContDiffAt ℝ m (fun y => ∫ t in a..b, f t y) x := by
  simp_rw [int_sgn]
  exact (SpatialContDiffOn.integral_contDiffAt (hf := hf) volume hm isCompact_uIcc hx).const_smul _

theorem jetAt_interval (hf : SpatialContDiffOn k f (uIcc a b ×ˢ V)) (hx : V ∈ 𝓝 x)
    {A : ℝ → ℝ} (hA : IntegrableOn A (uIcc a b))
      (ha : ∀ t ∈ uIcc a b, JetBoundAt k σ r (f t) x (A t)) :
    JetBoundAt k σ r (fun y => ∫ t in a..b, f t y) x (∫ t in uIcc a b, A t) := by
  simp_rw [int_sgn]
  have h := (SpatialContDiffOn.jetAt_integral hf isCompact_uIcc hx hA ha).const_smul (sgn a b)
  rwa [show ‖sgn a b‖ = 1 by unfold sgn; split <;> simp, one_mul] at h

theorem jetAt_interval_const (hf : SpatialContDiffOn k f (uIcc a b ×ˢ V)) (hx : V ∈ 𝓝 x)
    {A : ℝ} (ha : ∀ t ∈ uIcc a b, JetBoundAt k σ r (f t) x A) :
    JetBoundAt k σ r (fun y => ∫ t in a..b, f t y) x (|b - a| * A) := by
  simpa using SpatialContDiffOn.jetAt_interval hf hx
    (integrableOn_const isCompact_uIcc.measure_ne_top) ha

theorem hasFDerivAt_interval (hf : SpatialContDiffOn m f (uIcc a b ×ˢ V))
    (hm : 1 ≤ m) (hx : V ∈ 𝓝 x) :
    HasFDerivAt (fun y => ∫ t in a..b, f t y) (∫ t in a..b, _root_.fderiv ℝ (f t) x) x := by
  simp_rw [int_sgn]
  exact (SpatialContDiffOn.integralJetAt
    (hf := (hf.of_le hm)) volume isCompact_uIcc hx).hasFDerivAt.const_smul _

end SpatialContDiffOn

theorem contDiffAt_interval (hm : m ≤ ∞)
    (hf : ∀ t ∈ uIcc a b, ContDiffAt ℝ m (Function.uncurry f) (t, x)) :
    ContDiffAt ℝ m (fun y => ∫ t in a..b, f t y) x := by
  simp_rw [int_sgn]
  exact (JointC.integral_contDiffAt volume hf isCompact_uIcc hm).const_smul _

theorem contDiff_interval (hm : m ≤ ∞) (hf : ContDiff ℝ m (Function.uncurry f)) :
    ContDiff ℝ m (fun y => ∫ t in a..b, f t y) :=
  contDiff_iff_contDiffAt.mpr fun _ => contDiffAt_interval hm (fun _ _ => hf.contDiffAt)

theorem jetAt_interval (hf : ∀ t ∈ uIcc a b, ContDiffAt ℝ k (Function.uncurry f) (t, x))
    {A : ℝ} (ha : ∀ t ∈ uIcc a b, JetBoundAt k σ r (f t) x A) :
    JetBoundAt k σ r (fun y => ∫ t in a..b, f t y) x (|b - a| * A) := by
  obtain ⟨V, hV, hc⟩ := compact_joint_cx isCompact_uIcc hf
  exact SpatialContDiffOn.jetAt_interval_const hc hV ha

end JetBounds

end

end OAI.Analysis.Calculus
