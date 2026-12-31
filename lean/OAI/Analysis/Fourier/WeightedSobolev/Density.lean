module

public import OAI.Analysis.Fourier.WeightedSobolev.LerayProjection
public import OAI.Analysis.VectorCalculus.DistributionalDivergence
import OAI.Analysis.VectorCalculus.IntegrationByParts

/-!
# Compact approximation and density with vanishing moments
-/

open OAI.Analysis.HeatKernel OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.Analysis.Fourier

@[expose] public noncomputable section
open _root_.MeasureTheory Filter
open scoped Real RealInnerProductSpace Topology

namespace WeightedSobolev.HartleySpace

open scoped FastNormed FastVector FastLp FastSob

section

/-!
## Compact fields

Characterize integral-order Sobolev membership of smooth fields. Compact
spatial support also simplifies passing smoothness in a parameter between
physical and Sobolev descriptions.

Smooth compact fields are dense at every polynomial order: regularize
by the heat semigroup and then truncate in space.
-/

open scoped ContDiff

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {w : Weight} {k : ℕ}

theorem mem_polynomial_zero {f : R3 → E} :
    MemSob (.polynomial 0) f ↔ MemLp f 2 volume := by
  constructor
  · rintro ⟨u, hu⟩
    exact u.memLp.ae_eq hu
  · intro h
    obtain ⟨u, hu⟩ := toL2_surjective (h.toLp f)
    exact ⟨u, u.toL2_ae.symm.trans (by rw [hu]; exact h.coeFn_toLp)⟩

/-- Physical-space criterion: all partials through order k are in L². -/
theorem memSob_polynomial_iff {f : R3 → E} (hc : ContDiff ℝ k f) :
    MemSob (.polynomial k) f ↔
      ∀ is : List (Fin 3), is.length ≤ k → MemLp (iteratedPartialDeriv is f) 2 volume := by
  induction k generalizing f with
  | zero => simp [mem_polynomial_zero]
  | succ k ih =>
    have h1 : ContDiff ℝ 1 f := hc.of_le (by simp)
    have hc' : ContDiff ℝ k f := hc.of_le (by simp)
    have hp (i) : ContDiff ℝ k (VectorCalculus.partialDeriv i f) :=
      contDiff_partialDeriv hc i (by simp)
    refine (memSob_up h1 (.polynomial k)).trans ?_
    rw [ih hc']
    simp only [ih (hp _)]
    constructor
    · rintro ⟨h, h'⟩ is
      induction is using List.reverseRecOn with
      | nil => exact fun _ => h _ (Nat.zero_le k)
      | append_singleton is i _ =>
        intro his
        rw [iteratedPartialDeriv_append]
        exact h' i is (by simpa using his)
    · intro h
      refine ⟨fun _ h' => h _ (Nat.le_succ_of_le h'), fun i is h' => ?_⟩
      simpa only [iteratedPartialDeriv_append, iteratedPartialDeriv_cons,
        iteratedPartialDeriv_nil] using h (is ++ [i]) (by simpa)

theorem memSob_compact {f : R3 → E} (hc : ContDiff ℝ k f) (hs : HasCompactSupport f) :
    MemSob (.polynomial k) f :=
  (memSob_polynomial_iff hc).mpr (fun is his =>
    have hp := contDiff_iteratedPartialDeriv hc (m := 0) is (by rw [zero_add]; exact_mod_cast his)
    hp.continuous.memLp_of_hasCompactSupport (hasCompactSupport_iteratedPartialDeriv hs is))

/-- Smooth and compactly supported. -/
def Test (φ : R3 → E) : Prop := ContDiff ℝ ∞ φ ∧ HasCompactSupport φ

omit [FiniteDimensional ℝ E] in
theorem Test.partialDeriv {φ : R3 → E} (h : Test φ) (i) : Test (VectorCalculus.partialDeriv i φ) :=
  ⟨contDiff_partialDeriv h.1 i (by simp), hasCompactSupport_partialDeriv h.2 i⟩

omit [FiniteDimensional ℝ E] in
theorem Test.c1 {φ : R3 → E} (h : Test φ) : ContDiff ℝ 1 φ :=
  h.1.of_le (by simp)

theorem Test.exists_sob {φ : R3 → E} (h : Test φ) (k : ℕ) :
    ∃ f : Sobolev k E, (f : R3 → E) = φ :=
  ⟨_, coe_ofFn (memSob_compact (contDiff_infty.mp h.1 k) h.2) h.1.continuous⟩

/-! ## Families continuous in Sobolev norm -/

omit [FiniteDimensional ℝ E] in
theorem tendsto_up {ι : Type} {l : Filter ι}
    {f : ι → HartleySpace (w.up 1) E} {u : HartleySpace (w.up 1) E}
    (h : Tendsto (fun i => toWeight w (f i)) l (𝓝 (toWeight w u)))
    (hp : ∀ j, Tendsto (fun i => HartleySpace.partialDeriv w j (f i)) l
      (𝓝 (HartleySpace.partialDeriv w j u))) :
    Tendsto f l (𝓝 u) := by
  rw [tendsto_iff_norm_sub_tendsto_zero] at h ⊢
  have hp j := tendsto_iff_norm_sub_tendsto_zero.mp (hp j)
  have := ((h.pow 2).add (tendsto_finsetSum Finset.univ fun j _ => (hp j).pow 2)).sqrt
  simpa only [← map_sub, ← norm_up_sq w, Real.sqrt_sq (norm_nonneg _), zero_pow (by decide : 2 ≠ 0),
    Finset.sum_const_zero, add_zero, Real.sqrt_zero] using this

/-- Family continuous into Sobolev space. -/
structure Family (w : Weight) (φ : ℝ → R3 → E) : Prop where
  phys (t) : HasRepresentative (ofFn w (φ t)) (φ t)
  cont : Continuous (fun t => ofFn w (φ t))

theorem Family.continuous {φ : ℝ → R3 → E} (h : Family w φ)
    {f : ℝ → HartleySpace w E} (hf : ∀ t, HasRepresentative (f t) (φ t)) :
    Continuous f :=
  h.cont.congr fun t => (h.phys t).eq (hf t) (fun _ => rfl)

theorem Family.of {φ : ℝ → R3 → E} {f : ℝ → HartleySpace w E}
    (hc : Continuous f) (hf : ∀ t, HasRepresentative (f t) (φ t)) :
    Family w φ :=
  have hu (t) : HasRepresentative (ofFn w (φ t)) (φ t) := ofFn_ae ⟨_, hf t⟩
  ⟨hu, hc.congr fun t => (hf t).eq (hu t) (fun _ => rfl)⟩

theorem Family.up {φ : ℝ → R3 → E}
    (hc : ∀ t, ContDiff ℝ 1 (φ t)) (h : Family w φ)
    (hp : ∀ i, Family w (fun t => VectorCalculus.partialDeriv i (φ t))) :
    Family (w.up 1) φ := by
  have hf (t) : HasRepresentative (ofFn (w.up 1) (φ t)) (φ t) :=
    ofFn_ae ((memSob_up (hc t) w).mpr ⟨⟨_, h.phys t⟩, fun i => ⟨_, (hp i).phys t⟩⟩)
  exact ⟨hf, continuous_iff_continuousAt.mpr fun t =>
    tendsto_up
      ((h.continuous (fun s => (hf s).toWeight (w.le_up 1))).tendsto t)
      (fun i => ((hp i).continuous (fun s => (hf s).partialDeriv le_rfl i (hc s))).tendsto t)⟩

theorem Family.polynomial_zero {φ : ℝ → R3 → E}
    (hc : Continuous (Function.uncurry φ))
    (h : ∀ t, ∃ B : R3 → ℝ, MemLp B 2 volume ∧ ∀ᶠ s in 𝓝 t, ∀ x, ‖φ s x‖ ≤ B x) :
    Family (.polynomial 0) φ := by
  have hf (s) : HasRepresentative (ofFn (.polynomial 0) (φ s)) (φ s) := by
    obtain ⟨B, hB, b⟩ := h s
    have hm : Continuous (φ s) := hc.comp (continuous_const.prodMk continuous_id)
    exact ofFn_ae (mem_polynomial_zero.mpr (hB.mono' hm.aestronglyMeasurable
      (.of_forall b.self_of_nhds)))
  refine ⟨hf, continuous_iff_continuousAt.mpr fun t => tendsto_polynomial_zero ?_⟩
  obtain ⟨B, hB, b⟩ := h t
  refine tendsto_L2 φ B (.of_forall fun s => (hf s).toLp) hB
    (b.mono fun _ h => .of_forall h) ?_
  filter_upwards [(hf t).toLp] with x hx
  rw [hx]
  exact (hc.comp (continuous_id.prodMk continuous_const)).tendsto t

/-! ## Smooth parameters -/

/-- Smoothly varying family of test fields. -/
structure TestFamily (K : Set R3) (f : ℝ → R3 → E) : Prop where
  compact : IsCompact K
  support (t) : Function.support (f t) ⊆ K
  smooth : ContDiff ℝ ∞ (Function.uncurry f)

namespace TestFamily

variable {K : Set R3} {f : ℝ → R3 → E}

section
omit [FiniteDimensional ℝ E]

theorem smooth_x (h : TestFamily K f) (t : ℝ) : ContDiff ℝ ∞ (f t) :=
  h.smooth.comp (contDiff_const.prodMk contDiff_id)

theorem smooth_t (h : TestFamily K f) (x : R3) : ContDiff ℝ ∞ (fun t => f t x) :=
  h.smooth.comp (contDiff_id.prodMk contDiff_const)

theorem partialDeriv (h : TestFamily K f) (i : Fin 3) :
    TestFamily K (fun t => VectorCalculus.partialDeriv i (f t)) := by
  refine ⟨h.compact, fun t => (partialDeriv_op ℝ i).support_subset h.compact.isClosed
    (h.support t), ?_⟩
  exact contDiff_iff_contDiffAt.mpr fun (t, x) =>
    contDiffAt_uncurry_partialDeriv (h.smooth.contDiffAt (x := (t, x))) i (by simp)

theorem off (h : TestFamily K f) {x : R3} (hx : x ∉ K) (t : ℝ) : f t x = 0 :=
  Function.support_subset_iff'.mp (h.support t) x hx

def dt (f : ℝ → R3 → E) (t : ℝ) (x : R3) : E := deriv (fun s => f s x) t

theorem time (h : TestFamily K f) : TestFamily K (dt f) := by
  refine ⟨h.compact, fun t => Function.support_subset_iff'.mpr fun x hx => ?_, ?_⟩
  · rw [dt, funext (h.off hx), deriv_const]
  · have hs : ContDiff ℝ ∞ (Function.uncurry (fun (z : ℝ × R3) t => f t z.2)) :=
      h.smooth.comp (contDiff_snd.prodMk contDiff_fst.snd)
    exact (hs.fderiv contDiff_fst (by simp)).clm_apply (contDiff_const (c := 1))

end

theorem family (h : TestFamily K f) (k : ℕ) : Family (.polynomial k) f := by
  induction k generalizing f with
  | zero =>
    refine Family.polynomial_zero h.smooth.continuous fun t => ?_
    obtain ⟨C, hC⟩ := ((isCompact_closedBall t 1).prod h.compact).exists_bound_of_continuousOn
      h.smooth.continuous.continuousOn
    refine ⟨K.indicator (fun _ => C),
      memLp_indicator_const _ h.compact.measurableSet _ (.inr h.compact.measure_lt_top.ne), ?_⟩
    filter_upwards [Metric.closedBall_mem_nhds t one_pos] with s hs x
    by_cases hx : x ∈ K
    · rw [Set.indicator_of_mem hx]
      exact hC (s, x) ⟨hs, hx⟩
    · rw [Set.indicator_of_notMem hx, h.off hx, norm_zero]
  | succ k ih =>
    exact Family.up (w := .polynomial k) (fun t => (h.smooth_x t).of_le (by simp))
      (ih h) (fun i => ih (h.partialDeriv i))

theorem derivative (h : TestFamily K f) (k : ℕ) (t : ℝ) :
    HasDerivAt (fun s => ofFn (.polynomial k) (f s)) (ofFn (.polynomial k) (dt f t)) t :=
  Pointwise.hasDerivAt toL2 toL2_injective (h.time.family k).cont
    (fun s => ((h.family k).phys s).toLp) (fun s => ((h.time.family k).phys s).toLp)
    (Eventually.of_forall fun x => (h.time.smooth_t x).continuous)
    (Eventually.of_forall fun x s => ((h.smooth_t x).differentiable (by simp) s).hasDerivAt)
    t

theorem contDiff (h : TestFamily K f) (k : ℕ) :
    ContDiff ℝ ∞ (fun t => ofFn (.polynomial k) (f t)) := by
  refine contDiff_infty.mpr fun n => ?_
  induction n generalizing f with
  | zero =>
    rw [Nat.cast_zero, contDiff_zero]
    exact (h.family k).cont
  | succ n ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_deriv]
    refine ⟨fun t => (h.derivative k t).differentiableAt, by simp, ?_⟩
    rw [funext (fun t => (h.derivative k t).deriv)]
    exact ih h.time

end TestFamily

/-- Smooth dependence, in Sobolev norm, of a smooth test family on a real parameter.
`memSob_compact` guarantees representation by `ofFn` (see `coe_ofFn`). -/
theorem contDiff_ofFn {f : ℝ → R3 → E} {K : Set R3} (h : IsCompact K)
    (hs : ∀ t, Function.support (f t) ⊆ K) (hc : ContDiff ℝ ∞ (Function.uncurry f))
    (k : ℕ) : ContDiff ℝ ∞ fun t => ofFn (.polynomial k) (f t) :=
  TestFamily.contDiff ⟨h, hs, hc⟩ k

/-! ## Spatial truncation -/

namespace Truncate

def cut (χ : R3 → ℝ) (φ : R3 → E) (r : ℝ) (x : R3) := χ (r • x) • φ x

variable {χ : R3 → ℝ} {φ : R3 → E}

omit [FiniteDimensional ℝ E] in
theorem smooth (h : Test χ) (hc : ContDiff ℝ ∞ φ) (r : ℝ) :
    ContDiff ℝ ∞ (cut χ φ r) :=
  (h.1.comp ((contDiff_const (c := r)).smul contDiff_id)).smul hc

theorem family (h : Test χ) (hc : ContDiff ℝ ∞ φ) (hm : MemSob (.polynomial k) φ) :
    Family (.polynomial k) (cut χ φ) := by
  induction k generalizing χ φ with
  | zero =>
    obtain ⟨C, hC⟩ := h.2.exists_bound_of_continuous h.1.continuous
    have hb := (mem_polynomial_zero.mp hm).norm.const_mul C
    refine Family.polynomial_zero
      ((h.1.continuous.comp (continuous_fst.smul continuous_snd)).smul
        (hc.continuous.comp continuous_snd))
      fun _ => ⟨_, hb, .of_forall fun r x => ?_⟩
    exact (norm_smul ..).trans_le (mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _))
  | succ k ih =>
    obtain ⟨hm, hp⟩ := (memSob_up (hc.of_le (by simp)) (.polynomial k)).mp hm
    refine Family.up (fun r => (smooth h hc r).of_le (by simp)) (ih h hc hm) (fun i => ?_)
    have U := ih (h.partialDeriv i) hc hm
    have V := ih h (contDiff_partialDeriv hc i (by simp)) (hp i)
    refine Family.of ((continuous_id.smul U.cont).add V.cont) fun r =>
      (((U.phys r).smul r).add (V.phys r)).congr (fun x => ?_)
    have hs : Differentiable ℝ (fun x => χ (r • x)) :=
      (h.1.differentiable (by simp)).comp (by fun_prop)
    unfold cut
    rw [VectorCalculus.partialDeriv_smul i (hs x)
      (hc.differentiable (by simp) x), partialDeriv_comp_smul, smul_assoc]

theorem closure_of_smooth {f : Sobolev k E} (hf : ContDiff ℝ ∞ f) :
    f ∈ closure {g : Sobolev k E | Test g} := by
  obtain ⟨χ, h, h0⟩ : ∃ χ : R3 → ℝ, Test χ ∧ χ 0 = 1 := by
    let b : ContDiffBump (0 : R3) := ⟨1, 2, one_pos, by norm_num⟩
    exact ⟨_, ⟨b.contDiff, b.hasCompactSupport⟩,
      b.one_of_mem_closedBall (Metric.mem_closedBall_self zero_le_one)⟩
  have W := family (k := k) h hf ⟨f, .rfl⟩
  have e : ofFn (.polynomial k) (cut χ f 0) = f :=
    (W.phys 0).eq f.hasPhys fun x => by rw [cut, zero_smul, h0, one_smul]
  rw [← e]
  refine mem_closure_of_tendsto (b := 𝓝[≠] 0) ((W.cont.tendsto 0).mono_left nhdsWithin_le_nhds) ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hc := smooth h hf r
  rw [(W.phys r).coe_eq hc.continuous]
  exact ⟨hc, (h.2.comp_homeomorph (Homeomorph.smulOfNeZero r hr)).smul_right (f' := f)⟩

end Truncate

/-- Density of compact smooth fields. Heat regularize at small time; this
gains smoothness. Multiply by a smooth cutoff χ(r·). This depends continuously
on r even at r = 0: use Leibniz's rule, inducting on the Sobolev order and
using dominated convergence at order zero. -/
theorem dense_compact (k : ℕ) : Dense {g : Sobolev k E | Test g} :=
  fun f => isClosed_closure.mem_of_tendsto (heat_limit f)
    (eventually_mem_nhdsWithin.mono fun _ ht =>
      Truncate.closure_of_smooth (smooth_heat ht f))

end

/-!
## Distributional solenoidality and density with vanishing moments

Includes the compact-data density argument used in Paper IV, for integral
Sobolev order. Cut both low and high frequencies, take curl primitives,
and approximate by compact smooth potentials; iterated curls ensure exact
moment cancellations. Here the frequency cut is a difference of heat
kernels, giving the dense-range lemma used in the argument.
-/

open scoped ContDiff ComplexConjugate
variable {w : Weight} {𝕜 : Type} [RCLike 𝕜]

/-! ### Orthogonality to gradients -/

namespace Weak

theorem conj_test {φ : R3 → 𝕜} (h : Test φ) : Test (fun x => conj (φ x)) :=
  let L : 𝕜 →L[ℝ] 𝕜 := RCLike.conjCLE.toContinuousLinearMap
  ⟨L.contDiff.comp h.1, h.2.comp_left (map_zero L)⟩

theorem conj_grad {φ : R3 → 𝕜} (h : Test φ) (x) :
    grad (fun y => conj (φ y)) x = conjVec (grad φ x) := by
  let L : 𝕜 →L[ℝ] 𝕜 := RCLike.conjCLE.toContinuousLinearMap
  ext i
  exact partialDeriv_clm i L (h.c1.differentiable one_ne_zero x)

theorem pairing {φ : Sobolev 1 𝕜} (h : Test φ) (f : Sobolev 0 (V 3 𝕜)) :
    inner 𝕜 (HartleySpace.grad (.polynomial 0) φ) f = ∫ x, dot (f x)
      (grad (fun y => conj (φ y)) x) := by
  rw [inner_eq_integral', funext
    (HartleySpace.grad_apply (v := .polynomial 0) (w := .polynomial 1) le_rfl h.c1)]
  apply integral_congr_ae
  filter_upwards with x
  rw [dot_comm, conj_grad h, dot_conj_left]

theorem grad_iff (f : Sobolev 0 (V 3 𝕜)) :
    Solenoidal f ↔ ∀ φ : Sobolev 1 𝕜, inner 𝕜 (HartleySpace.grad (.polynomial 0) φ) f = 0 := by
  constructor
  · intro h φ
    refine (dense_compact 1).induction ?_
      (isClosed_eq ((HartleySpace.grad _).continuous.inner continuous_const) continuous_const) φ
    intro ψ hψ
    exact (pairing hψ f).trans (h.eq _ (conj_test hψ).1 (conj_test hψ).2)
  · intro h
    refine ⟨f.memLp.locallyIntegrable (by norm_num), fun φ hd hs => ?_⟩
    have ht := conj_test ⟨hd, hs⟩
    obtain ⟨ψ, he⟩ := ht.exists_sob 1
    rw [← he] at ht
    simpa only [pairing ht f, he, starRingEnd_self_apply] using h ψ

theorem leray_iff (f : Sobolev 0 (V 3 𝕜)) : Solenoidal f ↔ leray f = f := by
  rw [grad_iff]
  constructor
  · intro h
    refine ext_inner_left 𝕜 fun g => ?_
    refine DenseRange.induction_on (coordLaplacian_dense (w := .polynomial 0)) g ?_ ?_
    · exact isClosed_eq (continuous_id.inner continuous_const)
        (continuous_id.inner continuous_const)
    · intro g
      obtain ⟨φ, e⟩ := coordLaplacian_gradient g
      rw [← inner_leray, eq_comm, ← sub_eq_zero, ← inner_sub_left, e]
      exact h φ
  · intro h φ
    have hw : (Weight.polynomial 0).up 1 ≤ Weight.polynomial 1 := le_rfl
    rw [← h, ← inner_leray, leray_grad hw, inner_zero_left]

end Weak

/-- The range of the Leray projection consists exactly of the weakly
divergence-free fields. -/
theorem solenoidal_iff (f : HartleySpace w (V 3 𝕜)) : Solenoidal f ↔ leray f = f := by
  have hw : Weight.polynomial 0 ≤ w := Weight.polynomial_le (Nat.zero_le _)
  rw [← coe_toWeight hw f, Weak.leray_iff, leray_toWeight hw, (toWeight_injective hw).eq_iff]

theorem solenoidal_leray (f : HartleySpace w (V 3 𝕜)) : Solenoidal (leray f) :=
  (solenoidal_iff _).mpr (leray_leray f)

theorem isClosed_solenoidal (𝕜 : Type) [RCLike 𝕜] (w) :
    IsClosed {f : HartleySpace w (V 3 𝕜) | Solenoidal f} := by
  simp only [solenoidal_iff]
  exact isClosed_eq leray.continuous continuous_id

/-! ### Moments -/

namespace Moments
open Finset

/-- Vanishing against smooth homogeneous fields of nonnegative integer
degree less than n. Testing against these instead of just monomials
makes the IBP below particularly simple (no bookkeeping of exponents). -/
def Vanish (n : ℕ) (f : R3 → V 3 𝕜) : Prop :=
  ∀ m : ℕ, m < n → ∀ φ : R3 → V 3 𝕜, ContDiff ℝ ∞ φ →
    (∀ r : ℝ, ∀ x, φ (r • x) = r ^ m • φ x) →
    (∫ x, dot (f x) (φ x)) = 0

variable {n : ℕ} {f : R3 → V 3 𝕜}

theorem Vanish.of_curl (h : Vanish n f) (hf : Test f) :
    Vanish (n + 1) (curl f) := by
  intro m hm φ hc he
  rw [integral_curl_dot hf.c1 hf.2 (fun _ _ => (hc.of_le (by simp)).contDiffAt)]
  have scale (r : ℝ) (x : R3) : r • curl φ (r • x) = r ^ m • curl φ x := by
    rw [← curl_op.comp_smul, funext (he r), curl_op.restrict.const_smul]
  cases m with
  | zero =>
    have hv (x) : curl φ x = 0 := by simpa using (scale 0 x).symm
    simp [hv]
  | succ m =>
    have hc' := contDiff_curl hc (k := ∞) (by simp)
    apply h m (Nat.lt_of_succ_lt_succ hm) _ hc'
    intro r x
    -- Cancel r, extending to r = 0 by continuity.
    refine (dense_compl_singleton (0 : ℝ)).induction ?_ ?_ r
    · intro t ht
      apply smul_right_injective _ (show t ≠ 0 from ht)
      simpa only [pow_succ', mul_smul] using scale t x
    · exact isClosed_eq (hc'.continuous.comp (continuous_id.smul continuous_const))
        ((continuous_id.pow m).smul continuous_const)

theorem Vanish.moments (h : Vanish (n + 1) f) (hf : Test f) :
    HasVanishingMoments n f := by
  intro a ha
  let p (x : R3) := ∏ i, x i ^ a i
  have hc : ContDiff ℝ ∞ p := by unfold p; fun_prop
  have hi : Integrable (fun x => p x • f x) :=
    (hc.continuous.smul hf.1.continuous).integrable_of_hasCompactSupport hf.2.smul_left
  refine ⟨hi, ?_⟩
  ext i
  let e : V 3 𝕜 := unitVec i
  have hz := h _ (Nat.lt_succ_of_le ha) (fun x => p x • e) (hc.smul contDiff_const)
    (fun r x => by simp [p, mul_pow, prod_mul_distrib, prod_pow_eq_pow_sum, mul_smul])
  rw [← dot_unitVec_right]
  change ((dotCLM 𝕜).flip e) (∫ x, p x • f x) = 0
  rw [← ContinuousLinearMap.integral_comp_comm _ hi, ← hz]
  apply integral_congr_ae
  filter_upwards with x
  rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), RCLike.real_smul_eq_coe_smul (K := 𝕜),
    map_smul, dot_smul_right]
  rfl

/-! ### Density -/

/-- Approximants for the density theorem: n levels of vanishing moments,
solenoidal if n is nonzero. -/
def good (n : ℕ) : Set (HartleySpace w (V 3 𝕜)) :=
  {f | Test f ∧ Vanish n f ∧ (0 < n → leray f = f)}

theorem maps :
    Set.MapsTo (HartleySpace.curl (w := w.up 1) (𝕜 := 𝕜) w) (good n) (good (n + 1)) := by
  rintro f ⟨ht, hv, -⟩
  have e : (HartleySpace.curl w f : R3 → V 3 𝕜) = curl f :=
    funext (HartleySpace.curl_apply (v := w) (f := f) le_rfl ht.c1)
  refine ⟨?_, ?_, fun _ => leray_curl le_rfl f⟩
  · rw [e]
    exact ⟨contDiff_curl ht.1 (by simp), hasCompactSupport_diffOp (hf := ht.2) curl_op⟩
  · rw [e]
    exact hv.of_curl ht

theorem dense (n : ℕ) {k : ℕ} (f : Sobolev k (V 3 𝕜)) :
    leray f ∈ closure (good n) := by
  induction n generalizing k with
  | zero =>
    refine closure_mono ?_ (dense_compact k (leray f))
    exact fun _ ht => ⟨ht, fun _ h => (Nat.not_lt_zero _ h).elim, fun h => (lt_irrefl _ h).elim⟩
  | succ n ih =>
    -- Reduce to twice a curl, since projected Laplacians are such.
    refine (coordLaplacian_dense (w := .polynomial k)).induction_on f ?_ ?_
    · exact isClosed_closure.preimage leray.continuous
    · intro u
      rw [← neg_neg (leray _), ← curl_twice, ← map_neg]
      apply maps.closure (HartleySpace.curl _).continuous
      have he : ((Weight.polynomial k).up 1).up 1 ≤ (Weight.polynomial k).up 2 := le_rfl
      rw [← leray_curl he, ← map_neg]
      exact ih (k := k + 1) _

end Moments

open Moments in
/-- Density of compact smooth solenoidal fields with cancellation of moments
through any given finite order (inclusive). -/
theorem mem_closure_solenoidal {k : ℕ} (N : ℕ) {f : Sobolev k (V 3 𝕜)} (hf : Solenoidal f) :
    f ∈ closure {g : Sobolev k (V 3 𝕜) | Solenoidal g ∧ ContDiff ℝ ∞ g ∧
      HasCompactSupport (g : R3 → V 3 𝕜) ∧ HasVanishingMoments N g} := by
  rw [← (solenoidal_iff _).mp hf]
  refine closure_mono ?_ (Moments.dense (N + 1) f)
  rintro g ⟨ht, hv, h⟩
  exact ⟨(solenoidal_iff g).mpr (h (Nat.succ_pos _)), ht.1, ht.2, hv.moments ht⟩

end WeightedSobolev.HartleySpace

end

end OAI.Analysis.Fourier
