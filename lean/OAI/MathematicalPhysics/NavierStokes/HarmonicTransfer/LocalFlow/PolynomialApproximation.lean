module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.LocalFlow.Dilate
public import OAI.Analysis.PotentialTheory.BiotSavart.Newton
import OAI.Analysis.Harmonic.SolidHarmonic.HarmProof.Interior
import OAI.Analysis.Harmonic.SolidHarmonic.Kelvin
import OAI.Analysis.Calculus.JetBounds.Integral
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Polynomial approximation of a time-dependent potential

Represent by Newton potential of a smooth source away from the
approximation region. By Runge, replace the kernel on a larger
region by a family of harmonic polynomials depending smoothly
on the source point. The approximation works also in spacetime jets:
the kernel error costs little through all required derivatives by
interior harmonic estimates, while time derivatives fall conveniently
on the source (we need no further temporal Fourier approximation).
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Harmonic.SolidHarmonic
open OAI.Analysis.NormEstimates OAI.Analysis.PotentialTheory.BiotSavart
open OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace HarmonicTransfer.LocalFlow

open Set Filter Metric
open scoped ContDiff Topology
open scoped FastNormed FastVector FastRealJet

/-! ## Two general lemmas -/

-- Identity principle for membership in a closed subspace.
theorem analytic_mem
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : Submodule ℝ F) [IsClosed (L : Set F)] {f : E → F} {U : Set E}
    (hf : AnalyticOnNhd ℝ f U) (hU : IsPreconnected U)
    {x} (hx : x ∈ U) (h : ∀ᶠ z in 𝓝 x, f z ∈ L) {y} (hy : y ∈ U) :
    f y ∈ L := by
  have ha : AnalyticOnNhd ℝ (L.mkQL ∘ f) U :=
    fun _ hw ↦ (L.mkQL.analyticAt _).comp (hf _ hw)
  apply (Submodule.Quotient.mk_eq_zero L).mp
  refine ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero hU hx ?_ hy
  exact h.mono fun _ ↦ (Submodule.Quotient.mk_eq_zero L).mpr

-- Approximate smooth lifting from a dense union.
theorem smooth_lift
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {V : ℕ → Type*} [∀ n, NormedAddCommGroup (V n)] [∀ n, NormedSpace ℝ (V n)]
    (L : ∀ n, V n →ₗ[ℝ] F) (hm : Monotone fun n ↦ (L n).range)
    {A : Set E} (hA : IsCompact A) {f : E → F} (hf : ContinuousOn f A)
    (h : ∀ y ∈ A, f y ∈ (⨆ n, (L n).range).topologicalClosure)
    {ε} (hε : 0 < ε) :
    ∃ n, ∃ g : E → V n, ContDiff ℝ ∞ g ∧ ∀ y ∈ A, dist (f y) (L n (g y)) < ε := by
  -- Compactness gives a common n.
  let U n := thickening ε ((L n).range : Set F)
  have hU : Monotone U := fun _ _ h ↦ thickening_subset_of_subset _ (hm h)
  have cover : f '' A ⊆ ⋃ n, U n := by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨z, hz, hd⟩ := Metric.mem_closure_iff.mp (h y hy) ε hε
    obtain ⟨n, hn⟩ := (Submodule.mem_iSup_of_directed _ hm.directed_le).mp hz
    exact mem_iUnion.mpr ⟨n, mem_thickening_iff.mpr ⟨z, hn, hd⟩⟩
  obtain ⟨n, hn⟩ := (hA.image_of_continuousOn hf).elim_directed_cover U
    (fun _ ↦ isOpen_thickening) cover hU.directed_le
  -- Partition of unity yields smooth choices.
  let S y := {c | y ∈ A → dist (f y) (L n c) < ε}
  have hc y : Convex ℝ (S y) := by
    intro a ha b hb _ _ hx hy hz hyA
    exact mem_ball'.mp (((convex_ball (f y) ε).linear_preimage (L n))
      (mem_ball'.mpr (ha hyA)) (mem_ball'.mpr (hb hyA)) hx hy hz)
  have hl y : ∃ c, ∀ᶠ y' in 𝓝 y, c ∈ S y' := by
    by_cases hy : y ∈ A
    · obtain ⟨_, ⟨c, rfl⟩, hd⟩ := mem_thickening_iff.mp (hn (mem_image_of_mem _ hy))
      exact ⟨c, eventually_nhdsWithin_iff.mp (hf y hy (isOpen_ball.mem_nhds hd))⟩
    · exact ⟨0, eventually_of_mem (hA.isClosed.isOpen_compl.mem_nhds hy)
        fun _ h h' ↦ (h h').elim⟩
  obtain ⟨g, hg⟩ := exists_contMDiffMap_forall_mem_convex_of_local_const
    (modelWithCornersSelf ℝ E) (n := ⊤) hc hl
  exact ⟨n, g, contMDiff_iff_contDiff.mp g.contMDiff, hg⟩

namespace Runge

/-!
## Harmonic Runge approximation of a pole

The closure of harmonic polynomial restrictions is a closed linear subspace of C(Y).
As a function of source point outside the compact set Y,
the Newton kernel takes values there: first for sufficiently far
source points by Taylor expansion, then (assuming connected complement)
everywhere by analyticity and the identity principle above.
-/

-- Harmonic away from the diagonal in each variable; in y also as a C(Y)-valued function.

def pole (x y : R3) := newtonKernel 0 (x - y)

def kernel (Y : Set R3) (y : R3) : C(Y, ℝ) :=
  .mkD (fun x ↦ pole x y) 0

variable {x y : R3} {Y : Set R3}

section

variable [KernelTheory] [HarmTheory]

theorem harm_y (h : x ≠ y) : IsHarmonicAt (pole x) y := by
  have hx : x + (-1 : ℝ) • y ≠ 0 := by simpa [← sub_eq_add_neg] using sub_ne_zero.mpr h
  unfold pole
  simpa [← sub_eq_add_neg] using (IsHarmonicAt.kernel hx).rescale

theorem harm_x (h : x ≠ y) : IsHarmonicAt (fun x ↦ pole x y) x := by
  have hx : -y + x ≠ 0 := by rw [add_comm, ← sub_eq_add_neg]; exact sub_ne_zero.mpr h
  unfold pole
  simp_rw [sub_eq_add_neg, add_comm _ (-y)]
  exact (IsHarmonicAt.kernel hx).comp_add_left

theorem smooth_pole {n} {p : R3 × R3} (h : p.1 ≠ p.2) :
    ContDiffAt ℝ n (fun p ↦ pole p.1 p.2) p :=
  (IsHarmonicAt.kernel (sub_ne_zero.mpr h)).contDiffAt.comp p (contDiffAt_fst.sub contDiffAt_snd)

theorem kernel_apply (hy : y ∉ Y) (x : Y) : kernel Y y x = pole x y :=
  ContinuousMap.mkD_apply_of_continuousOn (f := fun x ↦ pole x y)
    (fun _ hx ↦ (harm_x (ne_of_mem_of_not_mem hx hy)).cd2.continuousAt.continuousWithinAt)

theorem harm_kernel [CompactSpace Y] : IsHarmonicOn (kernel Y) Yᶜ := by
  have hu := (isCompact_iff_compactSpace.mpr (inferInstance : CompactSpace Y)).isClosed
    |>.isOpen_compl
  apply HarmProof.harmonic_of_weak (fun x ↦ ContinuousMap.evalCLM ℝ x)
    (fun h ↦ ContinuousMap.ext h) hu
  · apply ContinuousMap.continuousOn_mkD_restrict_of_uncurry (fun y x ↦ pole x y)
    intro z hz
    exact ((smooth_pole (n := 0) (p := z.swap) (ne_of_mem_of_not_mem hz.2 hz.1)).continuousAt.comp
      continuous_swap.continuousAt).continuousWithinAt
  · intro x y hy
    exact (harm_y (ne_of_mem_of_not_mem x.property hy)).congr
      (eventually_of_mem (hu.mem_nhds hy) fun _ hz ↦ kernel_apply hz x)

end

variable [HarmTheory]

-- The Runge argument.

def res (Y : Set R3) (d : ℕ) : HPoly d →ₗ[ℝ] C(Y, ℝ) where
  toFun q := ⟨fun x ↦ q.eval x,
    ((HPoly.contDiff_evalL d).continuous.comp continuous_subtype_val).clm_apply continuous_const⟩
  map_add' a b := by ext x; exact map_add (HPoly.evalL x) a b
  map_smul' c a := by ext x; exact map_smul (HPoly.evalL x) c a

def polys (Y : Set R3) : Submodule ℝ C(Y, ℝ) :=
  ⨆ d, (res Y d).range

variable [KernelTheory]

theorem kernel_far [CompactSpace Y] {r} (hr : 0 < r) (hY : Y ⊆ closedBall 0 (r / (8 * harmC)))
    (hy : y ∉ Y) (hb : r < ‖y‖) :
    kernel Y y ∈ (polys Y).topologicalClosure := by
  let f (x : R3) := pole x y
  have hf : IsHarmonicOn f (ball 0 r) :=
    fun x hx ↦ harm_x (ne_of_apply_ne norm (ne_of_lt ((mem_ball_zero_iff.mp hx).trans hb)))
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨d, hd⟩ := (Metric.tendstoUniformlyOn_iff.mp (HPoly.taylor_tendsto hr hf)
    ε hε).exists
  let q := HPoly.taylor d f 0
  refine ⟨res Y d q, (le_iSup (fun d ↦ (res Y d).range) d ⟨q, rfl⟩),
    (ContinuousMap.dist_lt_iff hε).mpr fun x ↦ ?_⟩
  rw [kernel_apply hy]
  simpa only [zero_add] using! hd x (hY x.property)

theorem kernel_mem (hc : IsCompact Y) (hY : IsPreconnected Yᶜ) (hy : y ∉ Y) :
    kernel Y y ∈ (polys Y).topologicalClosure := by
  let := isCompact_iff_compactSpace.mp hc
  obtain ⟨R, hb⟩ := hc.exists_bound_of_continuousOn continuousOn_id
  let r := (8 * harmC) * max R 1
  have hp := harmC_pos
  have hr : 0 < r := by unfold r; positivity
  have hr' : Y ⊆ closedBall 0 (r / (8 * harmC)) := by
    rw [mul_div_cancel_left₀ _ (by positivity : 8 * harmC ≠ 0)]
    exact fun x hx ↦ mem_closedBall_zero_iff.mpr ((hb x hx).trans (le_max_left ..))
  obtain ⟨z, hz⟩ := NormedSpace.exists_lt_norm ℝ R3 (max R r)
  obtain ⟨hz₁, hz₂⟩ := max_lt_iff.mp hz
  have hz' : z ∈ Yᶜ := fun hz ↦ hz₁.not_ge (hb z hz)
  let L := (polys Y).topologicalClosure
  let : IsClosed (L : Set C(Y, ℝ)) := isClosed_closure
  -- Analytic continuation in the quotient.
  refine analytic_mem L harm_kernel.analytic hY hz' ?_ hy
  filter_upwards [hc.isClosed.isOpen_compl.mem_nhds hz',
    continuous_norm.continuousAt (lt_mem_nhds hz₂)] with w hw hw'
  exact kernel_far hr hr' hw hw'

/-- Uniform approximation of poles, with smoothly varying coefficients. -/
theorem approx_pole (hc : IsCompact Y) (hY : IsPreconnected Yᶜ)
    {A : Set R3} (hA : IsCompact A) (hs : A ⊆ Yᶜ) {ε} (hε : 0 < ε) :
    ∃ d, ∃ q : R3 → HPoly d, ContDiff ℝ ∞ q ∧
      ∀ y ∈ A, ∀ x ∈ Y, ‖pole x y - (q y).eval x‖ ≤ ε := by
  let := isCompact_iff_compactSpace.mp hc
  have hm : Monotone (fun d ↦ (res Y d).range) := by
    rintro d e h _ ⟨p, rfl⟩
    refine ⟨p.cut e, ?_⟩
    ext x
    exact congrFun (p.eval_cut h) x
  obtain ⟨d, q, hq, h⟩ := smooth_lift (res Y) hm hA
    (fun _ hy ↦ (harm_kernel _ (hs hy)).cd2.continuousAt.continuousWithinAt)
    (fun _ hy ↦ kernel_mem hc hY (hs hy)) hε
  refine ⟨d, q, hq, fun y hy x hx ↦ ?_⟩
  rw [← kernel_apply (hs hy) ⟨x, hx⟩, ← dist_eq_norm]
  exact (ContinuousMap.dist_apply_le_dist _).trans (h y hy).le

end Runge

/-! ## Represent, approximate and estimate -/

open _root_.MeasureTheory Runge

theorem source [KernelTheory] {H : Q → ℝ} (hc : ContDiff ℝ ∞ H)
    {K} (hK : IsCompact K) (hs : ∀ t ∈ times, tsupport (fun x ↦ H (t, x)) ⊆ K)
    {U} (hU : IsOpen U) (hl : ∀ t ∈ times, ∀ x ∈ U, coordLaplacian (fun y ↦ H (t, y)) x = 0) :
    ∃ (A : Set R3) (f : Q → ℝ), IsCompact A ∧ A ⊆ Uᶜ ∧ ContDiff ℝ ∞ f ∧
      ∀ z ∈ slab, H z = ∫ y in A, f (z.1, y) * pole z.2 y := by
  refine ⟨K \ U, fun z ↦ -coordLaplacian (fun y ↦ H (z.1, y)) z.2,
    hK.diff hU, fun _ hy ↦ hy.2, ?_, ?_⟩
  · apply contDiff_iff_contDiffAt.mpr
    intro z
    refine (ContDiffAt.sum ?_).neg
    intro i _
    have hf := first_opX (partialDeriv_op ℝ (E := ℝ) i)
    exact hf.contDiffAt (hf.contDiffAt hc.contDiffAt)
  rintro ⟨t, x⟩ ⟨ht, -⟩
  let u y := H (t, y)
  have hu : HasCompactSupport u := hK.of_isClosed_subset (isClosed_tsupport _) (hs t ht)
  have hu2 : ContDiff ℝ 2 u := (hc.of_le (by decide)).comp (by fun_prop)
  have hl' y (hy : y ∉ K \ U) : coordLaplacian u y = 0 := by
    by_cases h : y ∈ U
    · exact hl t ht y h
    · exact image_eq_zero_of_notMem_tsupport fun h' ↦ hy
        ⟨hs t ht (tsupport_coordLaplacian_subset h'), h⟩
  change u x = ∫ y in K \ U, -coordLaplacian u y * pole x y
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (by
    intro y hy; simp [hl' _ hy])]
  simp_rw [neg_mul, integral_neg, mul_comm (coordLaplacian _ _)]
  change u x = -newtonianPotential 0 (coordLaplacian u) x
  rw [newtonianPotential_coordLaplacian hu2 (.inr hu), newtonErrorOp_zero le_rfl]
  simp

/-- Approximation of `v` by harmonic polynomial gradient histories,
in any fixed joint jet norm on `times ×ˢ X`. -/
@[expose] public def PolyApprox (v : Q → R3) (X : Set R3) : Prop :=
  ∀ k ε, 0 < ε → ∃ d, ∃ p : ℝ → VJet d, ContDiff ℝ ∞ p ∧
    JetBoundOn k 2 1 (fun z ↦ v z - field p z) (times ×ˢ X) ε

/-- Runge step in Paper II, "Independent histories on several balls".
Here `U` is where our potential `H` is harmonic; `Y ⊆ U` is compact with
connected complement; `X` is a slightly smaller set on which we want
approximation of the gradient. -/
public theorem polynomial [HarmTheory] [KernelTheory] {H : Q → ℝ} (hc : ContDiff ℝ ∞ H)
    {K} (hK : IsCompact K) (hs : ∀ t ∈ times, tsupport (fun x ↦ H (t, x)) ⊆ K)
    {U} (hU : IsOpen U) (hl : ∀ t ∈ times, ∀ x ∈ U, coordLaplacian (fun y ↦ H (t, y)) x = 0)
    {X Y} (hY : IsCompact Y) (hYU : Y ⊆ U) (hconn : IsPreconnected Yᶜ)
    {r} (hr : 0 < r) (hb : ∀ x ∈ X, ball x r ⊆ Y) :
    PolyApprox (gradX H) X := by
  intro k ε hε
  obtain ⟨A, f, hA, hAU, hf, hrep⟩ := source hc hK hs hU hl
  have hAY := hAU.trans (compl_subset_compl.mpr hYU)
  obtain ⟨C, -, hC⟩ := jet_compact (S := times ×ˢ A) (isCompact_Icc.prod hA)
    (fun _ _ ↦ hf.contDiffAt) (k + 1)
  obtain ⟨D, -, hD⟩ := HarmInterior.fixed_radius (k + 1) hr
  obtain ⟨δ, hδ, hδε⟩ := exists_pos_mul_lt hε (tax k * volume.real A * C * D)
  obtain ⟨d, q, hqs, hq⟩ := approx_pole hY hconn hA hAY hδ
  -- candidate polynomial
  let F y t := f (t, y) • q y
  let P t := ∫ y in A, F y t
  let p t := HPoly.grad (P t)
  have hF t : JointC ∞ A F t := fun y _ ↦
    (hf.contDiffAt.comp _ (contDiffAt_snd.prodMk contDiffAt_fst)).smul
      (hqs.contDiffAt.comp (y, t) contDiffAt_fst)
  have hP : ContDiff ℝ ∞ P :=
    contDiff_iff_contDiffAt.mpr fun t ↦ (hF t).integral_contDiffAt volume hA le_rfl
  refine ⟨d, p, HPoly.grad.contDiff.comp hP, ?_⟩
  -- represent the discrepancy
  let G (z : Q) := (P z.1).eval z.2
  have hL : ContDiff ℝ ∞ (HPoly.evalL (d := d)) :=
    (HPoly.contDiff_evalL _).of_le le_top
  have hG : ContDiff ℝ ∞ G := (hL.comp contDiff_snd).clm_apply (hP.comp contDiff_fst)
  let e y (z : Q) := f (z.1, y) * (pole z.2 y - (q y).eval z.2)
  have hj (z : Q) (hx : z.2 ∈ Y) : JointC ∞ A e z := by
    intro y hy
    have hne : z.2 ≠ y := ne_of_mem_of_not_mem hx (hAY hy)
    exact (hf.contDiffAt.comp _ (contDiffAt_snd.fst.prodMk contDiffAt_fst)).mul
      (((smooth_pole (p := (z.2, y)) hne).comp (y, z)
          (f := fun x : R3 × Q ↦ (x.2.2, x.1)) (contDiffAt_snd.snd.prodMk contDiffAt_fst)).sub
        ((hL.contDiffAt.comp _ contDiffAt_snd.snd).clm_apply
          (hqs.contDiffAt.comp (y, z) (f := Prod.fst) contDiffAt_fst)))
  have he (z) (hz : z ∈ times ×ˢ Y) : H z - G z = ∫ y in A, e y z := by
    let L := HPoly.evalL (d := d) z.2
    have hFI := (hF z.1).integrableOn volume hA
    rw [sub_eq_iff_eq_add, hrep _ ⟨hz.1, trivial⟩,
      show G z = ∫ y in A, L (F y z.1) from (L.integral_comp_comm hFI).symm,
      ← integral_add ((hj z hz.2).integrableOn volume hA)
        (L.integrable_comp hFI)]
    apply integral_congr_ae
    refine Eventually.of_forall fun y ↦ ?_
    simp [e, F, L, HPoly.eval, mul_sub]
  -- estimate
  have hegrad : (fun z ↦ gradX H z - field p z) = gradX (fun z ↦ H z - G z) := by
    funext z
    have hg : gradX G z = field p z := congrFun (HPoly.grad_eval (P z.1)) _
    rw [first_grad.sub (hc.differentiable (by simp) z)
      (hG.differentiable (by simp) z), hg]
  rw [hegrad]
  intro z hz
  have hz' : z ∈ slab := ⟨hz.1, trivial⟩
  have hyn : Y ∈ 𝓝 z.2 := mem_of_superset (ball_mem_nhds _ hr) (hb _ hz.2)
  have hjk := (hj z (mem_of_mem_nhds hyn)).of_le (nat_le_infty (k + 1))
  have hpoint (y) (hy : y ∈ A) : JetBoundAt (k + 1) 2 1 (e y) z (C * (D * δ)) := by
    have h1 : JetBoundAt (k + 1) 1 1 (fun x ↦ pole x y - (q y).eval x) z.2 (D * δ) :=
      hD (fun x hx ↦
          (harm_x (ne_of_mem_of_not_mem (hb _ hz.2 hx) (hAY hy))).sub (HPoly.harm_eval _ _))
        (fun x hx ↦ hq _ hy x (hb _ hz.2 hx))
    have h2 : JetBoundAt (k + 1) 2 1 (fun z : Q ↦ f (z.1, y)) z C :=
      (hC (z.1, y) ⟨hz.1, hy⟩).slice_left.precomp (ContinuousLinearMap.fst ℝ ℝ R3)
        (by rw [mul_one]; exact ContinuousLinearMap.norm_fst_le ..)
    exact h2.mul
      ((h1.mono le_rfl (by norm_num) le_rfl).precomp (ContinuousLinearMap.snd ℝ ℝ R3)
        (by rw [mul_one]; exact ContinuousLinearMap.norm_snd_le ..))
  have hess := jet_transfer hz'
    (hjk.integral_jetAt_const volume hA hpoint) (hc.contDiffAt.sub hG.contDiffAt)
    (near_slab hyn he)
  exact (first_grad.jet hess).weaken ((le_of_eq (by ring)).trans hδε.le)

end HarmonicTransfer.LocalFlow

end

end OAI.MathematicalPhysics.NavierStokes
