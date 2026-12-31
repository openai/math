module

public import OAI.Analysis.IncompressibleFlow.VolumePreserving.Definition
public import OAI.Analysis.Calculus.Gevrey.Definition
public import OAI.Analysis.Calculus.JetBounds.Basic
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Topology.Algebra.Module.Determinant
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import OAI.Analysis.VectorCalculus.FrechetDerivative
import OAI.Analysis.Calculus.JetBounds.Series
import OAI.Analysis.Calculus.JetBounds.Special
import OAI.Analysis.Calculus.JetBounds.Derivative
import OAI.Analysis.Calculus.JetBounds.Integral
import OAI.Analysis.Calculus.JetBounds.Inverse

/-!
# Local Gevrey-2 calculus

We use quantitative jet bounds. For composition we shrink
the input radius to fit the transition. Parameter integration takes a uniform radius
on a neighborhood of the compact segment. Inversion combines the ordinary inverse
function theorem (to work on open sets and have all differentiability orders) and
the jet inverse estimate uniform over the orders. No quantitative radius/inverse
bounds appear in the interface.

* `GevreyAt f x`, `GevreyOn f s`, `LocallyGevrey f` are local predicates (no uniformity required). Use
  `hf.jetOn` with compactness to recover a *uniform* positive radius over an entire set.
  `hf.contDiffAt`, `hf.contDiffOn`, `hf.contDiff` give `C^∞`.
* `fun_prop` works for many `GevreyAt` goals. First unfold `GevreyOn`, `LocallyGevrey` (including in hypotheses if
  necessary). We also provide manual composition combinators like `hf.comp hg`, with naming
  close to `ContDiffAt`.
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis.Calculus

public section

open Filter Set
open scoped Topology ContDiff

namespace Gevrey

section Local
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {f g : E → F} {x : E} {s t : Set E}

theorem GevreyAt.eventually (hf : GevreyAt f x) : ∀ᶠ y in 𝓝 x, GevreyAt f y := by
  obtain ⟨r, hr, A, h⟩ := hf
  exact h.eventually_nhds.mono fun y hy => ⟨r, hr, A, hy⟩

theorem isOpen_gevreyAt : IsOpen {x | GevreyAt f x} :=
  isOpen_iff_mem_nhds.2 fun _ hx => GevreyAt.eventually hx

theorem GevreyAt.congr (hf : GevreyAt f x) (h : g =ᶠ[𝓝 x] f) : GevreyAt g x := by
  obtain ⟨r, hr, A, hf⟩ := hf
  refine ⟨r, hr, A, ?_⟩
  filter_upwards [hf, h.eventually_nhds] with y hy h' k
  exact (hy k).congr h'

theorem GevreyAt.contDiffAt (hf : GevreyAt f x) : ContDiffAt ℝ ∞ f x := by
  obtain ⟨_, _, _, h⟩ := hf
  exact contDiffAt_infty.mpr fun k => (h.self_of_nhds k).smooth

theorem GevreyAt.differentiableAt (hf : GevreyAt f x) : DifferentiableAt ℝ f x :=
  hf.contDiffAt.differentiableAt (by simp)

theorem GevreyAt.hasFDerivAt (hf : GevreyAt f x) : HasFDerivAt f (fderiv ℝ f x) x :=
  hf.differentiableAt.hasFDerivAt

theorem GevreyAt.continuousAt (hf : GevreyAt f x) : ContinuousAt f x :=
  hf.contDiffAt.continuousAt

@[fun_prop]
theorem gevreyAt_const {c : F} : GevreyAt (fun _ => c) x :=
  ⟨1, one_pos, ‖c‖, .of_forall fun _ _ => .const c⟩

theorem gevreyAt_of_notMem (hx : x ∉ tsupport f) : GevreyAt f x :=
  gevreyAt_const.congr (notMem_tsupport_iff_eventuallyEq.mp hx)

theorem GevreyOn.mono (hf : GevreyOn f t) (h : s ⊆ t) : GevreyOn f s :=
  fun _ hx => hf _ (h hx)

theorem GevreyOn.gevreyAt (hf : GevreyOn f s) (hx : x ∈ s) : GevreyAt f x :=
  hf x hx

theorem GevreyOn.congr (hf : GevreyOn f s) (hs : IsOpen s) (h : EqOn g f s) : GevreyOn g s :=
  fun _ hx => (hf _ hx).congr (h.eventuallyEq_of_mem (hs.mem_nhds hx))

theorem GevreyOn.contDiffOn (hf : GevreyOn f s) : ContDiffOn ℝ ∞ f s :=
  fun _ hx => (hf _ hx).contDiffAt.contDiffWithinAt

theorem GevreyOn.continuousOn (hf : GevreyOn f s) : ContinuousOn f s :=
  hf.contDiffOn.continuousOn

theorem GevreyOn.gev (hf : GevreyOn f s) (hs : tsupport f ⊆ s) : LocallyGevrey f := by
  intro y
  by_cases hy : y ∈ tsupport f
  · exact hf _ (hs hy)
  · exact gevreyAt_of_notMem hy

@[fun_prop]
theorem LocallyGevrey.gevreyAt (hf : LocallyGevrey f) : GevreyAt f x :=
  hf x

theorem LocallyGevrey.gOn (hf : LocallyGevrey f) : GevreyOn f s :=
  fun _ _ => hf _

theorem LocallyGevrey.contDiff (hf : LocallyGevrey f) : ContDiff ℝ ∞ f :=
  contDiff_iff_contDiffAt.mpr fun x => (hf x).contDiffAt

theorem LocallyGevrey.differentiable (hf : LocallyGevrey f) : Differentiable ℝ f :=
  fun x => (hf x).differentiableAt

theorem LocallyGevrey.continuous (hf : LocallyGevrey f) : Continuous f :=
  hf.contDiff.continuous

private theorem GevreyOn.eventually_jetNorm (hf : GevreyOn f s) (hs : IsCompact s) :
    ∀ᶠ A in atTop, ∀ᶠ x in 𝓝ˢ s, ∀ k, JetBoundAt k 2 A⁻¹ f x A := by
  have h : ∀ᶠ p in atTop ×ˢ 𝓝ˢ s, ∀ k, JetBoundAt k 2 p.1⁻¹ f p.2 p.1 := by
    refine hs.mem_prod_nhdsSet_of_forall fun y hy => ?_
    obtain ⟨r, hr, B, he⟩ := hf _ hy
    filter_upwards [(tendsto_inv_atTop_zero.comp tendsto_fst) (ge_mem_nhds hr),
      tendsto_fst.eventually (eventually_ge_atTop B), tendsto_snd.eventually he] with p hr hb hp k
    exact ((hp k).shrink hr).weaken hb
  exact h.curry

theorem GevreyOn.eventually_jetOn (hf : GevreyOn f s) (hs : IsCompact s) :
    ∀ᶠ A in atTop, ∀ k, JetBoundOn k 2 A⁻¹ f s A := by
  filter_upwards [hf.eventually_jetNorm hs] with A h k y hy using h.self_of_nhdsSet y hy k

theorem GevreyOn.jetOn (hf : GevreyOn f s) (hs : IsCompact s) :
    ∃ r > 0, ∃ A > 0, ∀ k, JetBoundOn k 2 r f s A := by
  obtain ⟨A, hA, h⟩ := ((eventually_gt_atTop 0).and (hf.eventually_jetOn hs)).exists
  exact ⟨_, inv_pos.mpr hA, A, hA, h⟩

theorem LocallyGevrey.jetNorm_periodic {f : ℝ → E}
    (hf : LocallyGevrey f) (hp : Function.Periodic f 1) :
    ∀ᶠ P in atTop, ∀ k z, JetBoundAt k 2 (1 / P) f z P := by
  filter_upwards [hf.gOn.eventually_jetOn (isCompact_Icc (a := 0) (b := 0 + 1))] with P h k z
  obtain ⟨n, hn, -⟩ := existsUnique_add_zsmul_mem_Ico zero_lt_one z 0
  rw [add_comm z] at hn
  have ht : (fun x => f (n • (1 : ℝ) + x)) = f :=
    funext fun x => by rw [add_comm, hp.zsmul]
  rw [← ht, one_div]
  exact (h k _ (Ico_subset_Icc_self hn)).shift

theorem LocallyGevrey.eventually_jetOn (hf : LocallyGevrey f) (hc : HasCompactSupport f) :
    ∀ᶠ A in atTop, ∀ k, JetBoundOn k 2 A⁻¹ f univ A := by
  filter_upwards [hf.gOn.eventually_jetOn hc, eventually_ge_atTop 0] with A h hA k
  exact (h k).global .rfl hA

/-- Globalize estimates for a spatially localized displacement frozen at late times. -/
theorem JetBoundOn.frozen {k : ℕ} {σ r A : ℝ} {f : ℝ × E → F}
    (h : JetBoundOn k σ r f (Icc 0 2 ×ˢ s) A) (hA : 0 ≤ A) (hS : IsClosed s)
    (hoff : ∀ p, p.1 < 0 ∨ p.2 ∉ s → f p = 0)
    (hlate : ∀ p, 1 < p.1 → f p = f (1, p.2)) (p) : JetBoundAt k σ r f p A := by
  by_cases hp : p.1 < 0 ∨ p.2 ∉ s
  · refine ((JetBoundAt.const (0 : F)).weaken (by simpa)).congr ?_
    filter_upwards [((isOpen_lt continuous_fst continuous_const).union
      (hS.isOpen_compl.preimage continuous_snd)).mem_nhds hp] with q hq using hoff q hq
  push Not at hp
  rcases le_or_gt p.1 2 with ht | ht
  · exact h p ⟨⟨hp.1, ht⟩, hp.2⟩
  let z : ℝ × E := (2 - p.1, 0)
  have hz : (z + p).1 = 2 := sub_add_cancel ..
  have hs : (z + p).2 ∈ s := by simpa [z] using hp.2
  refine (h (z + p) ⟨by rw [hz]; norm_num, hs⟩).shift.congr ?_
  filter_upwards [continuousAt_fst.eventually (lt_mem_nhds ht),
    (continuousAt_const (y := z) |>.add continuousAt_id).fst.eventually (lt_mem_nhds
      (by rw [hz]; norm_num : 1 < (z + p).1))] with q h₁ h₂
  rw [hlate q ((by norm_num : (1 : ℝ) < 2).trans h₁), hlate (z + q) h₂]
  simp [z]

end Local

/-- A smaller radius meeting also an auxiliary linear smallness condition. -/
private theorem choose_radius {r t : ℝ} (hr : 0 < r) (ht : 0 < t) (c : ℝ) :
    ∃ s > 0, s ≤ r ∧ c * s ≤ t := by
  have h : ∀ᶠ s in 𝓝[>] (0 : ℝ), c * s ≤ t :=
    (continuousWithinAt_const.mul continuousWithinAt_id)
      (ge_mem_nhds (by simpa using ht))
  exact ((eventually_mem_set.mpr (Ioc_mem_nhdsGT hr)).and h).exists.imp
    (fun _ ⟨⟨h₁, h₂⟩, h₃⟩ => ⟨h₁, h₂, h₃⟩)

/-! ## Closure properties -/

section

theorem gev_smoothTransition : LocallyGevrey Real.smoothTransition :=
  fun _ => ⟨1 / 2048, by norm_num, 36, .of_forall fun _ _ => jetAt_smoothTransition _⟩

variable {E F G H : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  {f : E → F} {g : F → G} {x : E}

theorem contDiffAt_gevreyAt (hf : ContDiffAt ℝ ω f x) : GevreyAt f x := by
  obtain ⟨r, hr, A, h⟩ := jetNorm_of_omega hf
  exact ⟨r, hr, A, h.mono fun _ hy k => (hy k).mono le_rfl (by norm_num) le_rfl⟩

theorem analyticAt_gevreyAt [CompleteSpace F] (hf : AnalyticAt ℝ f x) : GevreyAt f x :=
  contDiffAt_gevreyAt hf.contDiffAt

theorem contDiff_gev (hf : ContDiff ℝ ω f) : LocallyGevrey f :=
  fun _ => contDiffAt_gevreyAt hf.contDiffAt

@[fun_prop]
theorem gevreyAt_id : GevreyAt (fun y => y) x :=
  contDiffAt_gevreyAt contDiffAt_id

theorem GevreyAt.comp (hg : GevreyAt g (f x)) (hf : GevreyAt f x) : GevreyAt (g ∘ f) x := by
  have hc := hf.continuousAt
  obtain ⟨r, hr, A, hf⟩ := hf
  obtain ⟨s, hs, B, hg⟩ := hg
  obtain ⟨a, ha, ha₁, ha₂⟩ := choose_radius hr hs (A / r)
  refine ⟨a, ha, B, ?_⟩
  filter_upwards [hf, hc.eventually hg] with y hy hz k
  apply (hz k).comp' (f := f) (hy k).smooth
  exact ((hy k).taper ha ha₁).trans ((by ring : a / r * A = _).trans_le ha₂)

@[fun_prop]
theorem GevreyAt.fun_comp (hg : GevreyAt g (f x))
    (hf : GevreyAt f x) : GevreyAt (fun y => g (f y)) x :=
  hg.comp hf

/-- `Calculus.Gevrey.GevreyAt.comp` in reverse argument order; often elaborates better. -/
theorem GevreyAt.post (hf : GevreyAt f x) (hg : GevreyAt g (f x)) : GevreyAt (g ∘ f) x :=
  hg.comp hf

theorem GevreyAt.comp_of_eq {y : F} (hg : GevreyAt g y) (hf : GevreyAt f x) (h : f x = y) :
    GevreyAt (g ∘ f) x :=
  hf.post (h ▸ hg)

theorem GevreyOn.comp {s : Set E} {t : Set F}
    (hg : GevreyOn g t) (hf : GevreyOn f s) (h : MapsTo f s t) :
    GevreyOn (g ∘ f) s :=
  fun _ hx => (hg _ (h hx)).comp (hf _ hx)

theorem LocallyGevrey.comp (hg : LocallyGevrey g) (hf : LocallyGevrey f) : LocallyGevrey (g ∘ f) :=
  fun _ => (hg _).comp (hf _)

@[fun_prop]
theorem GevreyAt.prodMk {g : E → G} (hf : GevreyAt f x) (hg : GevreyAt g x) :
    GevreyAt (fun y => (f y, g y)) x := by
  obtain ⟨r, hr, A, hf⟩ := hf
  obtain ⟨s, hs, B, hg⟩ := hg
  refine ⟨min r s, lt_min hr hs, A + B, ?_⟩
  filter_upwards [hf, hg] with y hy hz k
  exact ((hy k).shrink (min_le_left ..)).prodMk ((hz k).shrink (min_le_right ..))

theorem GevreyAt.comp₂ {g : E → G} {h : F × G → H}
    (hh : GevreyAt h (f x, g x)) (hf : GevreyAt f x) (hg : GevreyAt g x) :
    GevreyAt (fun y => h (f y, g y)) x :=
  (hf.prodMk hg).post hh

theorem gevreyAt_fst {p : F × G} : GevreyAt Prod.fst p := contDiffAt_gevreyAt contDiffAt_fst

theorem gevreyAt_snd {p : F × G} : GevreyAt Prod.snd p := contDiffAt_gevreyAt contDiffAt_snd

@[fun_prop]
theorem GevreyAt.fst {f : E → F × G} (hf : GevreyAt f x) : GevreyAt (fun y => (f y).1) x :=
  hf.post gevreyAt_fst

@[fun_prop]
theorem GevreyAt.snd {f : E → F × G} (hf : GevreyAt f x) : GevreyAt (fun y => (f y).2) x :=
  hf.post gevreyAt_snd

@[fun_prop]
theorem gevreyAt_integral [CompleteSpace F] {f : E → ℝ → F} {a b : ℝ}
    (hf : ∀ t ∈ uIcc a b, GevreyAt (fun p : E × ℝ => f p.1 p.2) (x, t)) :
    GevreyAt (fun y => ∫ t in a..b, f y t) x := by
  have hg : GevreyOn (Function.uncurry f) (Prod.mk x '' uIcc a b) := by
    rintro _ ⟨t, ht, rfl⟩; exact hf t ht
  obtain ⟨A, hA, h⟩ := ((eventually_gt_atTop 0).and
    (hg.eventually_jetNorm (isCompact_uIcc.image (by fun_prop)))).exists
  have h : ∀ᶠ y in 𝓝 x, ∀ t ∈ uIcc a b, ∀ k, JetBoundAt k 2 A⁻¹ (Function.uncurry f) (y, t) A :=
    isCompact_uIcc.eventually_forall_of_forall_eventually fun t ht =>
      h.filter_mono (nhds_le_nhdsSet (mem_image_of_mem _ ht))
  refine ⟨_, inv_pos.mpr hA, |b - a| * A, ?_⟩
  filter_upwards [h] with y hj k
  refine jetAt_interval (f := fun t z => f z t) ?_ ?_
  · intro t ht
    exact (hj t ht k).smooth.comp (t, y) (f := Prod.swap) (contDiffAt_snd.prodMk contDiffAt_fst)
  · intro t ht
    exact (hj t ht k).slice_left

section Algebra

@[fun_prop]
theorem GevreyAt.neg (hf : GevreyAt f x) : GevreyAt (fun y => -f y) x :=
  hf.post (contDiffAt_gevreyAt contDiffAt_id.neg)

@[fun_prop]
theorem GevreyAt.add {g : E → F} (hf : GevreyAt f x) (hg : GevreyAt g x) :
    GevreyAt (fun y => f y + g y) x :=
  (hf.prodMk hg).post (contDiffAt_gevreyAt (contDiffAt_fst.add contDiffAt_snd))

@[fun_prop]
theorem GevreyAt.sub {g : E → F} (hf : GevreyAt f x) (hg : GevreyAt g x) :
    GevreyAt (fun y => f y - g y) x :=
  (hf.prodMk hg).post (contDiffAt_gevreyAt (contDiffAt_fst.sub contDiffAt_snd))

@[fun_prop]
theorem gevreyAt_sum {ι : Type*} {s : Finset ι} {f : ι → E → F}
    (hf : ∀ i ∈ s, GevreyAt (f i) x) : GevreyAt (fun y => ∑ i ∈ s, f i y) x := by
  simp_rw [← Finset.sum_apply]
  exact Finset.sum_induction f (GevreyAt · x) (fun _ _ => GevreyAt.add) gevreyAt_const hf

section Ring
variable {A : Type} [NormedRing A] [NormedAlgebra ℝ A] {f g : E → A}

@[fun_prop]
theorem GevreyAt.mul (hf : GevreyAt f x) (hg : GevreyAt g x) : GevreyAt (fun y => f y * g y) x :=
  (hf.prodMk hg).post (contDiffAt_gevreyAt (contDiffAt_fst.mul contDiffAt_snd))

@[fun_prop]
theorem GevreyAt.pow (hf : GevreyAt f x) (n : ℕ) : GevreyAt (fun y => f y ^ n) x :=
  hf.post (contDiffAt_gevreyAt (contDiffAt_id.pow n))

@[fun_prop]
theorem GevreyAt.smul [Module A F] [IsBoundedSMul A F] [IsScalarTower ℝ A F]
    {g : E → F} (hf : GevreyAt f x) (hg : GevreyAt g x) :
    GevreyAt (fun y => f y • g y) x :=
  (hf.prodMk hg).post (contDiffAt_gevreyAt (contDiffAt_fst.smul contDiffAt_snd))

end Ring

@[fun_prop]
theorem gevreyAt_prod {ι : Type*} {s : Finset ι} {A : Type} [NormedCommRing A] [NormedAlgebra ℝ A]
    {f : ι → E → A} (hf : ∀ i ∈ s, GevreyAt (f i) x) : GevreyAt (fun y => ∏ i ∈ s, f i y) x := by
  simp_rw [← Finset.prod_apply]
  exact Finset.prod_induction f (GevreyAt · x) (fun _ _ => GevreyAt.mul) gevreyAt_const hf

variable {K : Type} [NormedField K] [NormedAlgebra ℝ K] {f g : E → K}

@[fun_prop]
theorem GevreyAt.inv (hf : GevreyAt f x) (h : f x ≠ 0) : GevreyAt (fun y => (f y)⁻¹) x :=
  hf.post (contDiffAt_gevreyAt (contDiffAt_id.inv h))

@[fun_prop]
theorem GevreyAt.div (hf : GevreyAt f x) (hg : GevreyAt g x) (h : g x ≠ 0) :
    GevreyAt (fun y => f y / g y) x := by
  simp_rw [div_eq_mul_inv]
  exact hf.mul (hg.inv h)

@[fun_prop]
theorem GevreyAt.div_const (hf : GevreyAt f x) (c : K) : GevreyAt (fun y => f y / c) x := by
  simp_rw [div_eq_mul_inv]
  exact hf.mul gevreyAt_const

@[fun_prop]
theorem GevreyAt.zpow (hf : GevreyAt f x) (n : ℤ) (h : f x ≠ 0) :
    GevreyAt (fun y => f y ^ n) x := by
  cases n with
  | ofNat n => simpa using hf.pow n
  | negSucc n => simpa [zpow_negSucc] using (hf.pow (n + 1)).inv (pow_ne_zero _ h)

end Algebra

section Maps

@[fun_prop]
theorem continuousLinearMap_gevreyAt (L : E →L[ℝ] F) : GevreyAt L x :=
  contDiff_gev L.contDiff x

@[fun_prop]
theorem continuousLinearEquiv_gevreyAt (L : E ≃L[ℝ] F) : GevreyAt L x :=
  contDiff_gev L.contDiff x

@[fun_prop]
theorem linearMap_gevreyAt [FiniteDimensional ℝ E] (L : E →ₗ[ℝ] F) : GevreyAt L x :=
  continuousLinearMap_gevreyAt L.toContinuousLinearMap

@[fun_prop]
theorem GevreyAt.clm_apply {f : E → F →L[ℝ] G} {g : E → F} (hf : GevreyAt f x) (hg : GevreyAt g x) :
    GevreyAt (fun y => f y (g y)) x :=
  (hf.prodMk hg).post (contDiffAt_gevreyAt (contDiffAt_fst.clm_apply contDiffAt_snd))

@[fun_prop]
theorem GevreyAt.clm_comp {f : E → G →L[ℝ] H} {g : E → F →L[ℝ] G}
    (hf : GevreyAt f x) (hg : GevreyAt g x) :
    GevreyAt (fun y => (f y).comp (g y)) x :=
  (hf.prodMk hg).post (contDiffAt_gevreyAt (contDiffAt_fst.clm_comp contDiffAt_snd))

@[fun_prop]
theorem GevreyAt.clm_inverse [CompleteSpace F] {f : E → F →L[ℝ] G}
    (hf : GevreyAt f x) (h : (f x).IsInvertible) : GevreyAt (fun y => (f y).inverse) x :=
  hf.post (contDiffAt_gevreyAt h.contDiffAt_map_inverse)

end Maps

section Pi
variable {ι : Type} {A : ι → Type} [Fintype ι]
  [∀ i, NormedAddCommGroup (A i)] [∀ i, NormedSpace ℝ (A i)]
  {f : E → ∀ i, A i}

@[fun_prop]
theorem gevreyAt_apply (i : ι) {z : ∀ i, A i} : GevreyAt (fun y => y i) z :=
  continuousLinearMap_gevreyAt (ContinuousLinearMap.proj (φ := A) (R := ℝ) i)

theorem GevreyAt.apply (hf : GevreyAt f x) (i : ι) : GevreyAt (fun y => f y i) x :=
  hf.post (gevreyAt_apply i)

@[fun_prop]
theorem GevreyAt.single [DecidableEq ι] (i : ι) {f : E → A i} (hf : GevreyAt f x) :
    GevreyAt (fun y => Pi.single i (f y) : E → ∀ i, A i) x :=
  hf.post (continuousLinearMap_gevreyAt (ContinuousLinearMap.single ℝ A i))

@[fun_prop]
theorem GevreyAt.pi (hf : ∀ i, GevreyAt (fun y => f y i) x) :
    GevreyAt (fun y i => f y i) x := by
  classical
  have hs : GevreyAt (fun y => ∑ i, Pi.single i (f y i) : E → ∀ i, A i) x :=
    gevreyAt_sum fun i _ => (hf i).single i
  simpa only [Finset.univ_sum_single] using hs

theorem gevreyAt_pi : GevreyAt f x ↔ ∀ i, GevreyAt (fun y => f y i) x :=
  ⟨fun hf => hf.apply, GevreyAt.pi⟩

@[fun_prop]
theorem GevreyAt.vecCons {n : ℕ} {f : E → F} {g : E → Fin n → F}
    (hf : GevreyAt f x) (hg : GevreyAt g x) :
    GevreyAt (fun y => Matrix.vecCons (f y) (g y)) x := by
  rw [gevreyAt_pi]
  intro i
  cases i using Fin.cases with
  | zero => simp only [Matrix.cons_val_zero]; exact hf
  | succ i => simp only [Matrix.cons_val_succ]; exact hg.apply i

variable {p : ENNReal} [Fact (1 ≤ p)] {g : E → PiLp p A}

@[fun_prop]
theorem GevreyAt.toLp (hf : GevreyAt f x) : GevreyAt (fun y => WithLp.toLp p (f y)) x :=
  hf.post (contDiff_gev PiLp.contDiff_toLp _)

@[fun_prop]
theorem GevreyAt.ofLp (hg : GevreyAt g x) : GevreyAt (fun y => (g y).ofLp) x :=
  hg.post (contDiff_gev PiLp.contDiff_ofLp _)

@[fun_prop]
theorem GevreyAt.piLp_apply (hg : GevreyAt g x) (i : ι) : GevreyAt (fun y => g y i) x :=
  hg.ofLp.apply i

theorem gevreyAt_piLp : GevreyAt g x ↔ ∀ i, GevreyAt (fun y => g y i) x :=
  ⟨fun hg => hg.piLp_apply, fun hg => (GevreyAt.pi hg).toLp⟩

end Pi

section Special

@[fun_prop]
theorem GevreyAt.inner (K : Type) [RCLike K] [InnerProductSpace K F]
    {g : E → F} (hf : GevreyAt f x) (hg : GevreyAt g x) :
    GevreyAt (fun y => inner K (f y) (g y)) x :=
  (hf.prodMk hg).post (contDiffAt_gevreyAt (contDiffAt_fst.inner K contDiffAt_snd))

section Norm
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {f : E → V}

@[fun_prop]
theorem GevreyAt.norm (hf : GevreyAt f x) (h : f x ≠ 0) : GevreyAt (fun y => ‖f y‖) x :=
  hf.post (contDiffAt_gevreyAt (contDiffAt_id.norm ℝ h))

theorem GevreyAt.norm_sq (hf : GevreyAt f x) : GevreyAt (fun y => ‖f y‖ ^ 2) x :=
  hf.post (contDiffAt_gevreyAt (contDiffAt_id.norm_sq ℝ))

end Norm

section Real
variable {f g : E → ℝ}

@[fun_prop]
theorem GevreyAt.abs (hf : GevreyAt f x) (h : f x ≠ 0) : GevreyAt (fun y => |f y|) x :=
  hf.norm h

@[fun_prop]
theorem GevreyAt.sqrt (hf : GevreyAt f x) (h : f x ≠ 0) : GevreyAt (fun y => √(f y)) x :=
  hf.post (contDiffAt_gevreyAt (contDiffAt_id.sqrt h))

@[fun_prop]
theorem GevreyAt.rpow (hf : GevreyAt f x) (hg : GevreyAt g x) (h : f x ≠ 0) :
    GevreyAt (fun y => f y ^ g y) x :=
  (hf.prodMk hg).post (contDiffAt_gevreyAt (contDiffAt_fst.rpow contDiffAt_snd h))

@[fun_prop]
theorem GevreyAt.sin (hf : GevreyAt f x) : GevreyAt (fun y => Real.sin (f y)) x :=
  hf.post (contDiffAt_gevreyAt contDiffAt_id.sin)

@[fun_prop]
theorem GevreyAt.cos (hf : GevreyAt f x) : GevreyAt (fun y => Real.cos (f y)) x :=
  hf.post (contDiffAt_gevreyAt contDiffAt_id.cos)

@[fun_prop]
theorem GevreyAt.exp (hf : GevreyAt f x) : GevreyAt (fun y => Real.exp (f y)) x :=
  hf.post (contDiffAt_gevreyAt contDiffAt_id.exp)

@[fun_prop]
theorem GevreyAt.log (hf : GevreyAt f x) (h : f x ≠ 0) : GevreyAt (fun y => Real.log (f y)) x :=
  hf.post (contDiffAt_gevreyAt (contDiffAt_id.log h))

@[fun_prop]
theorem GevreyAt.smoothTransition (hf : GevreyAt f x) :
    GevreyAt (fun y => Real.smoothTransition (f y)) x :=
  hf.post (gev_smoothTransition _)

@[fun_prop]
theorem GevreyAt.ofReal (hf : GevreyAt f x) : GevreyAt (fun y => (f y : ℂ)) x :=
  hf.post (continuousLinearMap_gevreyAt Complex.ofRealCLM)

end Real

section Complex
variable {f : E → ℂ}

@[fun_prop]
theorem GevreyAt.re (hf : GevreyAt f x) : GevreyAt (fun y => (f y).re) x :=
  hf.post (continuousLinearMap_gevreyAt Complex.reCLM)

@[fun_prop]
theorem GevreyAt.im (hf : GevreyAt f x) : GevreyAt (fun y => (f y).im) x :=
  hf.post (continuousLinearMap_gevreyAt Complex.imCLM)

open scoped ComplexConjugate in
@[fun_prop]
theorem GevreyAt.conj (hf : GevreyAt f x) : GevreyAt (fun y => conj (f y)) x :=
  hf.post (continuousLinearEquiv_gevreyAt Complex.conjCLE)

@[fun_prop]
theorem GevreyAt.csin (hf : GevreyAt f x) : GevreyAt (fun y => Complex.sin (f y)) x :=
  hf.post (contDiffAt_gevreyAt (contDiffAt_id.csin.restrict_scalars ℝ))

@[fun_prop]
theorem GevreyAt.ccos (hf : GevreyAt f x) : GevreyAt (fun y => Complex.cos (f y)) x :=
  hf.post (contDiffAt_gevreyAt (contDiffAt_id.ccos.restrict_scalars ℝ))

@[fun_prop]
theorem GevreyAt.cexp (hf : GevreyAt f x) : GevreyAt (fun y => Complex.exp (f y)) x :=
  hf.post (contDiffAt_gevreyAt contDiffAt_id.cexp)

end Complex

end Special

section Derivatives

@[fun_prop]
theorem GevreyAt.fderiv_right (hf : GevreyAt f x) : GevreyAt (fderiv ℝ f) x := by
  obtain ⟨r, hr, A, h⟩ := hf
  exact ⟨r / 4, by positivity, _, h.mono fun _ hy k => (hy (k + 1)).fderiv_quarter hr⟩

theorem LocallyGevrey.fderiv (hf : LocallyGevrey f) : LocallyGevrey (fderiv ℝ f) :=
  fun _ => (hf _).fderiv_right

@[fun_prop]
theorem GevreyAt.fderiv {f : E → F → G} {g : E → F}
    (hf : GevreyAt (Function.uncurry f) (x, g x)) (hg : GevreyAt g x) :
    GevreyAt (fun y => fderiv ℝ (f y) (g y)) x := by
  have he := gevreyAt_id.prodMk hg
  refine ((he.post hf.fderiv_right).clm_comp
    (gevreyAt_const (c := ContinuousLinearMap.inr ℝ E F))).congr ?_
  filter_upwards [he.continuousAt.eventually hf.eventually] with y hy
  exact ContinuousLinearMap.ext (fderiv_right_eq hy.differentiableAt)

@[fun_prop]
theorem GevreyAt.deriv_right {f : ℝ → F} {t : ℝ} (hf : GevreyAt f t) :
    GevreyAt (deriv f) t :=
  hf.fderiv_right.clm_apply (gevreyAt_const (c := 1))

@[fun_prop]
theorem GevreyAt.deriv {f : E → ℝ → F} {g : E → ℝ}
    (hf : GevreyAt (Function.uncurry f) (x, g x)) (hg : GevreyAt g x) :
    GevreyAt (fun y => deriv (f y) (g y)) x :=
  (hf.fderiv hg).clm_apply (gevreyAt_const (c := 1))

end Derivatives

end

/-! ## Inversion -/

variable {E F P : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup P] [NormedSpace ℝ P]

section Inverse
variable [CompleteSpace E] {f : E → F} {x : E}

theorem GevreyAt.openPartial (hf : GevreyAt f x) (h : (_root_.fderiv ℝ f x).IsInvertible) :
    ∃ e : OpenPartialHomeomorph E F, (e : E → F) = f ∧ x ∈ e.source := by
  obtain ⟨A, hA⟩ := h
  have hd : HasFDerivAt f (A : E →L[ℝ] F) x := hA.symm ▸ hf.hasFDerivAt
  exact ⟨_, rfl, hf.contDiffAt.mem_toOpenPartialHomeomorph_source hd (by simp)⟩

theorem GevreyAt.map_nhds (hf : GevreyAt f x) (h : (_root_.fderiv ℝ f x).IsInvertible) :
    map f (𝓝 x) = 𝓝 (f x) := by
  obtain ⟨e, rfl, hx⟩ := hf.openPartial h
  exact e.map_nhds_eq hx

/-- Inverse regularity in homeomorphism form. Take radii and the inverse-derivative bound
uniform on neighborhoods first, so the order-by-order jet estimates use common constants. -/
private theorem gev_symm (e : OpenPartialHomeomorph E F) (hx : x ∈ e.source)
    (hf : GevreyAt e x) (hi : (fderiv ℝ e x).IsInvertible) :
    GevreyAt e.symm (e x) := by
  have hc := hf.fderiv_right
  have hv : ∀ᶠ z in 𝓝 x, (fderiv ℝ e z).IsInvertible :=
    hc.continuousAt (ContinuousLinearEquiv.isOpen.mem_nhds hi)
  let I := ‖(fderiv ℝ e x).inverse‖ + 1
  have hb : ∀ᶠ z in 𝓝 x, ‖(fderiv ℝ e z).inverse‖ ≤ I :=
    (hc.clm_inverse hi).continuousAt.norm (ge_mem_nhds (lt_add_one _))
  have hs := e.tendsto_symm hx
  have hn : ∀ᶠ y in 𝓝 (e x), ‖e.symm y‖ ≤ ‖x‖ + 1 :=
    hs.norm (ge_mem_nhds (lt_add_one _))
  obtain ⟨r, hr, A, h⟩ := hf
  obtain ⟨s, hs₀, hsr, hs'⟩ := choose_radius hr (pow_pos hr 2) (4 * I * A)
  obtain ⟨ρ, hρ, -, hρ'⟩ := choose_radius hs₀ hs₀ (2 * I)
  refine ⟨ρ, hρ, ‖x‖ + 1 + s, ?_⟩
  filter_upwards [e.open_target.mem_nhds (e.map_source hx), hs.eventually h,
    hs.eventually hv, hs.eventually hb, hn] with y hy hj hd hl hn' k
  refine ((hj k).rightInverse ?_ (e.eventually_right_inverse hy) hd.inverse_apply_self hl
    hs₀ hsr hs' hρ').weaken (add_le_add_left hn' s)
  obtain ⟨L, hL⟩ := hd
  exact e.contDiffAt_symm hy (f₀' := L)
    (hL.symm ▸ ((hj 1).smooth.differentiableAt (by simp)).hasFDerivAt) (hj k).smooth

theorem GevreyAt.exists_inverse
    (hf : GevreyAt f x) (h : (_root_.fderiv ℝ f x).IsInvertible) :
    ∃ g, GevreyAt g (f x) ∧ (∀ᶠ y in 𝓝 x, g (f y) = y) ∧ ∀ᶠ z in 𝓝 (f x), f (g z) = z := by
  obtain ⟨e, rfl, hx⟩ := hf.openPartial h
  exact ⟨e.symm, gev_symm e hx hf h, e.eventually_left_inverse hx,
    e.eventually_right_inverse (e.map_source hx)⟩

theorem GevreyAt.inverse {g : F → E}
    (hf : GevreyAt f x) (h : (_root_.fderiv ℝ f x).IsInvertible)
    (hgf : ∀ᶠ y in 𝓝 x, g (f y) = y) : GevreyAt g (f x) := by
  obtain ⟨g', hg, hl, _⟩ := hf.exists_inverse h
  apply hg.congr
  rw [← hf.map_nhds h, Filter.EventuallyEq, eventually_map]
  exact (hgf.and hl).mono fun _ ⟨a, b⟩ => a.trans b.symm

/-- An embedding on a compact set is injective on some neighborhood. -/
theorem GevreyOn.exists_injOn {K : Set E} (hf : GevreyOn f K) (hK : IsCompact K)
    (hd : ∀ x ∈ K, (fderiv ℝ f x).IsInvertible) (hi : InjOn f K) :
    ∃ s, IsOpen s ∧ K ⊆ s ∧ InjOn f s := by
  refine hi.exists_isOpen_superset hK (fun _ hx => (hf _ hx).continuousAt) fun x hx => ?_
  obtain ⟨e, rfl, he⟩ := (hf _ hx).openPartial (hd _ hx)
  exact ⟨_, e.open_source.mem_nhds he, e.injOn⟩

end Inverse

theorem invertible_det [FiniteDimensional ℝ E]
    {L : E →L[ℝ] E} (h : L.det ≠ 0) : L.IsInvertible :=
  ⟨(L.toLinearMap.equivOfDetNeZero h).toContinuousLinearEquiv, rfl⟩

section Parameter
variable {f : P → E → F} {p : P} {x : E}

theorem invertible_skew
    (hf : DifferentiableAt ℝ (Function.uncurry f) (p, x))
    (h : (fderiv ℝ (f p) x).IsInvertible) :
    (fderiv ℝ (fun q : P × E => (q.1, f q.1 q.2)) (p, x)).IsInvertible := by
  let L := fderiv ℝ (Function.uncurry f) (p, x)
  obtain ⟨A, hA⟩ := h
  refine ⟨(ContinuousLinearEquiv.refl ℝ P).skewProd A (fderiv ℝ (f · x) p), ?_⟩
  rw [show fderiv ℝ (fun q : P × E => (q.1, f q.1 q.2)) (p, x) =
    (ContinuousLinearMap.fst ℝ P E).prod L from
    (hasFDerivAt_fst.prodMk hf.hasFDerivAt).fderiv]
  apply ContinuousLinearMap.ext
  rintro ⟨v, w⟩
  apply Prod.ext (by rfl)
  change (A : E →L[ℝ] F) w + fderiv ℝ (f · x) p v = L (v, w)
  rw [hA, add_comm]
  exact (fderiv_uncurry_add hf v w).symm

variable [CompleteSpace E] [CompleteSpace P]

open Function in
theorem LocallyGevrey.inverseParam {g : P → F → E}
    (hf : LocallyGevrey (uncurry f)) (hb : ∀ p, Surjective (f p))
    (h : ∀ p x, (_root_.fderiv ℝ (f p) x).IsInvertible)
    (hg : ∀ p, LeftInverse (g p) (f p)) :
    LocallyGevrey (uncurry g) := by
  rintro ⟨p, y⟩
  obtain ⟨x, rfl⟩ := hb p y
  have hk : GevreyAt (fun q : P × F => (q.1, g q.1 q.2)) (p, f p x) :=
    (gevreyAt_fst.prodMk (hf (p, x))).inverse (invertible_skew (hf _).differentiableAt (h p x))
      (.of_forall fun q => Prod.ext rfl (hg q.1 q.2))
  exact hk.snd

end Parameter

/-! ## Moving endpoints and localization -/

@[fun_prop]
theorem gevreyAt_integral₂ [CompleteSpace E] {f : P → ℝ → E} {a b : P → ℝ} {p : P}
    (ha : GevreyAt a p) (hb : GevreyAt b p)
    (hf : ∀ t ∈ uIcc (a p) (b p), GevreyAt (fun q : P × ℝ => f q.1 q.2) (p, t)) :
    GevreyAt (fun q => ∫ t in a q..b q, f q t) p := by
  have he (q) : (∫ t in a q..b q, f q t) =
      (b q - a q) • ∫ t in (0 : ℝ)..1, f q ((b q - a q) * t + a q) := by
    rw [intervalIntegral.smul_integral_comp_mul_add, mul_zero, zero_add, mul_one, sub_add_cancel]
  simp_rw [he]
  refine (hb.sub ha).smul (gevreyAt_integral fun t ht => ?_)
  have h : (b p - a p) * t + a p ∈ uIcc (a p) (b p) := by
    rw [← segment_eq_uIcc, segment_eq_image_lineMap]
    refine ⟨t, by simpa using ht, ?_⟩
    rw [AffineMap.lineMap_apply_module]
    simp only [smul_eq_mul]
    ring
  have hk : GevreyAt (fun q : P × ℝ => (q.1, (b q.1 - a q.1) * q.2 + a q.1)) (p, t) :=
    gevreyAt_fst.prodMk ((((gevreyAt_fst.post hb).sub
      (gevreyAt_fst.post ha)).mul gevreyAt_snd).add (gevreyAt_fst.post ha))
  exact hk.post (hf _ h)

/-- A compactly supported cutoff inside any open set, identically one near `K`. -/
theorem exists_gev_cutoff [FiniteDimensional ℝ E] {K U : Set E}
    (hK : IsCompact K) (hU : IsOpen U) (h : K ⊆ U) :
    ∃ f : E → ℝ, LocallyGevrey f ∧ HasCompactSupport f ∧ tsupport f ⊆ U ∧
      (∀ x, f x ∈ Icc 0 1) ∧ ∀ᶠ x in 𝓝ˢ K, f x = 1 := by
  suffices ∀ {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [ProperSpace V],
    (E ≃L[ℝ] V) → _ from this (V := EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
      (.ofFinrankEq (by simp))
  intro V _ _ _ L
  have hk := hK.image L.continuous
  obtain ⟨R, hr, hU⟩ := hk.exists_cthickening_subset_open (L.isOpenMap U hU) (image_mono h)
  let S := L ⁻¹' Metric.cthickening R (L '' K)
  have hs : IsCompact S := L.toHomeomorph.isCompact_preimage.mpr hk.cthickening
  have hsu : S ⊆ U := fun _ hy => (L.injective.mem_set_image).mp (hU hy)
  obtain ⟨r, hr₀, hr⟩ := exists_between hr
  obtain ⟨t, htk, ht, hc⟩ := hk.finite_cover_balls hr₀
  let f (x) := Real.smoothTransition (∑ a ∈ ht.toFinset, cutBall a r R (L x))
  have hf : tsupport f ⊆ S := by
    refine closure_minimal ?_ hs.isClosed
    intro x hx
    by_contra hs
    refine hx (Real.smoothTransition.zero_of_nonpos ?_)
    refine Finset.sum_nonpos fun a ha => le_of_eq (cutBall_zero hr₀.le hr ?_)
    exact le_of_not_gt fun hd => hs (Metric.closedBall_subset_cthickening
      (htk (ht.mem_toFinset.mp ha)) _ hd.le)
  refine ⟨f, ?_, hs.of_isClosed_subset (isClosed_tsupport f) hf, hf.trans hsu,
    fun _ => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩, ?_⟩
  · intro x
    refine GevreyAt.smoothTransition (gevreyAt_sum fun a _ => ?_)
    apply (continuousLinearEquiv_gevreyAt L).post (g := cutBall a r R)
    exact ⟨_, div_pos (sub_pos.mpr hr) (by norm_num), _,
      .of_forall fun _ _ => jetAt_cutBall hr₀.le hr⟩
  · refine eventually_nhdsSet_iff_forall.mpr fun x hx => ?_
    obtain ⟨a, ha, hx⟩ := mem_iUnion₂.mp (hc (mem_image_of_mem _ hx))
    filter_upwards [L.continuous.continuousAt (Metric.isOpen_ball.mem_nhds hx)] with y hy
    apply Real.smoothTransition.one_of_one_le
    exact (cutBall_one hr (Metric.ball_subset_closedBall hy)).ge.trans
      (Finset.single_le_sum (f := fun a => cutBall a r R (L y))
        (fun _ _ => cutBall_nonneg) (ht.mem_toFinset.mpr ha))

/-! ## Companion: invertibility test for real functions -/

/-- A real function with slope bounded below by a positive number. -/
structure UniformRise (a : ℝ) (f : ℝ → ℝ) : Prop where
  pos : 0 < a
  mono : Monotone fun x => f x - a * x

namespace UniformRise

variable {a b x : ℝ} {f : ℝ → ℝ}

theorem strictMono (h : UniformRise a f) : StrictMono f := fun _ _ he => by
  linarith [h.mono he.le, mul_lt_mul_of_pos_left he h.pos]

theorem surj (h : UniformRise a f) (hc : Continuous f) : Function.Surjective f := by
  intro x
  let y := (x - f 0) / a
  have e : a * y = x - f 0 := mul_div_cancel₀ _ h.pos.ne'
  have hy : x ∈ uIcc (f 0) (f y) := by
    rcases le_total (f 0) x with hx | hx
    · have := h.mono (show 0 ≤ y from div_nonneg (by linarith) h.pos.le)
      exact mem_uIcc_of_le hx (by linarith)
    · have := h.mono (show y ≤ 0 from div_nonpos_of_nonpos_of_nonneg (by linarith) h.pos.le)
      rw [uIcc_comm]
      exact mem_uIcc_of_le (by linarith) hx
  obtain ⟨z, -, hz⟩ := intermediate_value_uIcc hc.continuousOn hy
  exact ⟨z, hz⟩

theorem le (h : UniformRise a f) (hd : HasDerivAt f b x) : a ≤ b := by
  have := h.mono.deriv_nonneg (x := x)
  rwa [(hd.fun_sub ((hasDerivAt_id' x).const_mul a)).deriv, mul_one, sub_nonneg] at this

theorem plus (ha : 0 < a) (hf : Monotone f) : UniformRise a (fun x => a * x + f x) :=
  ⟨ha, by simpa⟩

theorem add_id (hf : Monotone f) : UniformRise 1 (fun x => x + f x) :=
  ⟨one_pos, by simpa⟩

theorem invertible (h : UniformRise a f) (hd : DifferentiableAt ℝ f x) :
    (fderiv ℝ f x).IsInvertible :=
  invertible_det (by
    rw [ContinuousLinearMap.det, LinearMap.det_ring]
    exact (h.pos.trans_le (h.le hd.hasDerivAt)).ne')

end UniformRise

end Gevrey

end

end OAI.Analysis.Calculus
