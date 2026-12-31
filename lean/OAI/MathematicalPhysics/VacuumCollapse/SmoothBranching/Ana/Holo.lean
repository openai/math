module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Calculus.UniformLimitsDeriv

/-!
# Holomorphic functions of several variables

Tools for analytic data (cf. Zd4). We prove `DifferentiableOn` on an open set implies
`AnalyticOnNhd` (domain finite-dimensional), with Cauchy estimates on balls and convergence
of derivatives under uniform convergence.

Plan:
* A Weierstrass theorem via first-derivative estimates (multivariate Schwarz lemma).
* Holomorphy of partial derivatives by uniform convergence of difference quotients
  (now use the second-order Schwarz lemma), hence smoothness.
* Iteration of derivative estimates gives factorial bounds.
* Identification with Taylor series by slicing on complex lines.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ana

set_option autoImplicit false

@[expose] public section
noncomputable section

/-! ## Optional instance shortcuts
As in `FastInstances` (including its warnings about extra dependencies), for
calculus in complex normed spaces. Use together with
`open scoped FastInstances FastInstances.Normed`.
-/

section
namespace FastC

open scoped FastInstances FastInstances.Normed

variable (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (ι : Type*) [Fintype ι]

@[reducible] scoped instance (priority := 1001) nsComplex :
    NormedSpace ℝ ℂ := by infer_instance

@[reducible] scoped instance (priority := 1001) nsSelf :
    NormedSpace ℂ ℂ := by infer_instance

@[reducible] scoped instance (priority := 1001) nsProd :
    NormedSpace ℂ (E × F) := by infer_instance

@[reducible] scoped instance (priority := 1001) nsPi :
    NormedSpace ℂ (ι → E) := by infer_instance

@[reducible] scoped instance (priority := 1001) normedCLM :
    NormedAddCommGroup (E →L[ℂ] F) := by infer_instance

@[reducible] scoped instance (priority := 1001) nsCLM :
    NormedSpace ℂ (E →L[ℂ] F) := by infer_instance

@[reducible] scoped instance (priority := 1001) normedCMM :
    NormedAddCommGroup (ContinuousMultilinearMap ℂ (fun _ : ι => E) F) := by infer_instance

@[reducible] scoped instance (priority := 1001) nsCMM :
    NormedSpace ℂ (ContinuousMultilinearMap ℂ (fun _ : ι => E) F) := by infer_instance

namespace Elementwise

open scoped Matrix.Norms.Elementwise

@[reducible] scoped instance (priority := 1001) nsMatrix (κ : Type*) [Fintype κ] :
    NormedSpace ℂ (Matrix ι κ E) := by infer_instance

end Elementwise

@[reducible] scoped instance (priority := 1001) : Module ℂ E := by infer_instance
@[reducible] scoped instance (priority := 1001) : SMul ℂ E := by infer_instance

scoped instance (priority := 1001) : IsBoundedSMul ℂ E := by infer_instance
scoped instance (priority := 1001) : ContinuousSMul ℂ E := by infer_instance
scoped instance (priority := 1001) : IsScalarTower ℂ ℂ E := by infer_instance
scoped instance (priority := 1001) : SMulCommClass ℂ ℂ E := by infer_instance

end FastC
end

/-! ## Complex analysis -/

namespace Holo

open scoped FastInstances FastInstances.Normed FastC

open Filter Metric Set
open scoped Topology ContDiff

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  {s : Set E} {f : E → F} {x : E} {r a : ℝ}

theorem norm_fderiv_le (hr : 0 < r) (hd : DifferentiableOn ℂ f (ball x r))
    (hb : ∀ y ∈ ball x r, ‖f y‖ ≤ a) :
    ‖fderiv ℂ f x‖ ≤ 2 * a / r :=
  Complex.norm_fderiv_le_div_of_mapsTo_ball hd (fun y hy =>
    (dist_le_norm_add_norm ..).trans (by
      rw [two_mul]
      exact add_le_add (hb y hy) (hb x (mem_ball_self hr)))) hr

variable {ι : Type*} {l : Filter ι} [l.NeBot] {u : ι → E → F}

/-- Several-variable Weierstrass convergence theorem, uniform version. -/
theorem limit [CompleteSpace F] (hs : IsOpen s)
    (h : TendstoUniformlyOn u f l s)
    (hd : ∀ᶠ i in l, DifferentiableOn ℂ (u i) s) :
    DifferentiableOn ℂ f s := by
  intro x hx
  obtain ⟨r, hr, hs'⟩ := Metric.isOpen_iff.mp hs x hx
  have hr' := half_pos hr
  have hc : UniformCauchySeqOn (fun i => fderiv ℂ (u i)) l (ball x (r / 2)) := by
    intro w hw
    obtain ⟨ε, hε, he⟩ := mem_uniformity_dist.mp hw
    let δ := (ε / 2) * (r / 2) / 2
    filter_upwards [h.uniformCauchySeqOn _ (dist_mem_uniformity (show 0 < δ from by positivity)),
      tendsto_fst.eventually hd, tendsto_snd.eventually hd] with ⟨i, j⟩ hij hi hj y hy
    have hs'' := (ball_half_subset y hy).trans hs'
    have hy' := hs.mem_nhds (hs'' (mem_ball_self hr'))
    apply he
    rw [dist_eq_norm, ← fderiv_sub (hi.differentiableAt hy') (hj.differentiableAt hy')]
    have hbd : ∀ z ∈ ball y (r / 2), ‖(u i - u j) z‖ ≤ δ :=
      fun z hz => by rw [Pi.sub_apply, ← dist_eq_norm]; exact le_of_lt (hij z (hs'' hz))
    apply (norm_fderiv_le hr' ((hi.sub hj).mono hs'') hbd).trans_lt
    apply lt_of_eq_of_lt _ (half_lt_self hε)
    rw [div_eq_iff hr'.ne']
    exact mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)
  let g' := fun y => l.limUnder (fun i => fderiv ℂ (u i) y)
  have hc' := hc.tendstoUniformlyOn_of_tendsto (f := g') fun y hy =>
    tendsto_nhds_limUnder (cauchy_map_iff_exists_tendsto.mp (hc.cauchy_map hy))
  have hl : TendstoUniformlyOnFilter (fun i => fderiv ℂ (u i)) g' l (𝓝 x) := by
    intro w hw
    exact (hc'.tendstoUniformlyOnFilter w hw).filter_mono
      (prod_mono le_rfl (le_principal_iff.mpr (ball_mem_nhds x hr')))
  apply DifferentiableAt.differentiableWithinAt
  apply HasFDerivAt.differentiableAt
  refine hasFDerivAt_of_tendstoUniformlyOnFilter (f := u) hl ?_ ?_
  · filter_upwards [tendsto_fst.eventually hd,
      tendsto_snd.eventually (eventually_mem_set.mpr (hs.mem_nhds hx))] with ⟨i, y⟩ hi hy
    exact (hi.differentiableAt (hs.mem_nhds hy)).hasFDerivAt
  · filter_upwards [hs.mem_nhds hx] with y hy using h.tendsto_at hy

theorem norm_remainder_le (hr : 0 < r) (hd : DifferentiableOn ℂ f (ball x r))
    (hb : ∀ y ∈ ball x r, ‖f y‖ ≤ a) {y : E} (hy : y ∈ ball x r) :
    ‖f y - f x - fderiv ℂ f x (y - x)‖ ≤ 4 * a * (dist y x / r) ^ 2 := by
  let g := fun z => f z - f x - fderiv ℂ f x (z - x)
  have hg : DifferentiableOn ℂ g (ball x r) :=
    (hd.sub_const _).sub ((fderiv ℂ f x).differentiable.comp_differentiableOn
      (differentiableOn_id.sub_const _))
  have hx := mem_ball_self (x := x) hr
  have hg0 : g x = 0 := by simp [g]
  change ‖g y‖ ≤ _
  rw [← dist_zero_right, ← hg0]
  refine Complex.dist_le_mul_div_pow_of_mapsTo_ball_of_isLittleO (n := 1) hg ?_ ?_ hy
  · rw [hg0]
    intro z hz
    rw [mem_closedBall, dist_zero_right]
    calc
      ‖g z‖ ≤ ‖f z - f x‖ + ‖fderiv ℂ f x (z - x)‖ := norm_sub_le ..
      _ ≤ (a + a) + ‖fderiv ℂ f x‖ * r := by
        apply add_le_add ((norm_sub_le ..).trans (add_le_add (hb z hz) (hb x hx)))
        exact (fderiv ℂ f x).le_opNorm_of_le (le_of_lt (mem_ball_iff_norm.mp hz))
      _ ≤ 4 * a := by
        have h := (le_div_iff₀ hr).mp (norm_fderiv_le hr hd hb)
        linarith only [h]
  · simp only [hg0, sub_zero, pow_one]
    exact (hd.differentiableAt (ball_mem_nhds x hr)).hasFDerivAt.isLittleO.norm_right

private theorem bounded_ball (hs : IsOpen s) (hd : DifferentiableOn ℂ f s) (hx : x ∈ s) :
    ∃ r a : ℝ, 0 < r ∧ DifferentiableOn ℂ f (ball x r) ∧ ∀ y ∈ ball x r, ‖f y‖ ≤ a := by
  have h := hs.mem_nhds hx
  obtain ⟨a, ha⟩ := exists_gt ‖f x‖
  obtain ⟨r, hr, hb⟩ := nhds_basis_ball.mem_iff.mp
    (inter_mem h ((hd.differentiableAt h).continuousAt.norm (Iic_mem_nhds ha)))
  exact ⟨r, a, hr, hd.mono (fun _ hy => (hb hy).1), fun _ hy => (hb hy).2⟩

variable [CompleteSpace F]

theorem differentiableOn_direction (hs : IsOpen s) (hd : DifferentiableOn ℂ f s) (v : E) :
    DifferentiableOn ℂ (fun y => fderiv ℂ f y v) s := by
  intro x hx
  obtain ⟨r, a, hr, hd, hb⟩ := bounded_ball hs hd hx
  have hr' := half_pos hr
  let q := fun (t : ℂ) y => t⁻¹ • (f (y + t • v) - f y)
  have hsmall (b : ℝ) : Tendsto (fun t : ℂ => ‖t‖ * b) (𝓝[≠] 0) (𝓝 0) := by
    have h : Tendsto (fun t : ℂ => t) (𝓝[≠] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa only [norm_zero, zero_mul] using h.norm.mul_const b
  have hm : ∀ᶠ t : ℂ in 𝓝[≠] 0, ∀ y : E, y + t • v ∈ ball y (r / 2) := by
    filter_upwards [(hsmall ‖v‖).eventually_lt_const hr'] with t ht y
    rwa [mem_ball_iff_norm, add_sub_cancel_left, norm_smul]
  have hlim : TendstoUniformlyOn q (fun y => fderiv ℂ f y v)
      (𝓝[≠] 0) (ball x (r / 2)) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [self_mem_nhdsWithin, hm,
      (hsmall (4 * a * (‖v‖ / (r / 2)) ^ 2)).eventually_lt_const hε] with t ht ht' h y hy
    have ht : t ≠ 0 := ht
    apply lt_of_le_of_lt _ h
    rw [dist_comm, dist_eq_norm]
    apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr ht)
    rw [← norm_smul, smul_sub]
    dsimp [q]
    rw [smul_inv_smul₀ ht]
    have hz := ball_half_subset y hy
    have hc := norm_remainder_le hr' (hd.mono hz) (fun z h => hb z (hz h)) (ht' y)
    rw [dist_eq_norm, add_sub_cancel_left, map_smul, norm_smul] at hc
    exact hc.trans_eq (by ring)
  have hdiff : ∀ᶠ t in 𝓝[≠] 0, DifferentiableOn ℂ (q t) (ball x (r / 2)) := by
    filter_upwards [hm] with t ht
    unfold q
    apply DifferentiableOn.const_smul
    apply DifferentiableOn.sub _ (hd.mono (ball_subset_ball (half_le_self hr.le)))
    exact hd.comp (differentiableOn_id.add_const _) (fun y hy => ball_half_subset y hy (ht y))
  exact ((limit isOpen_ball hlim hdiff).differentiableAt
    (ball_mem_nhds x hr')).differentiableWithinAt

variable [FiniteDimensional ℂ E]

theorem differentiableOn_fderiv (hs : IsOpen s) (hd : DifferentiableOn ℂ f s) :
    DifferentiableOn ℂ (fderiv ℂ f) s := by
  let b := Module.finBasis ℂ E
  let A := fun i => ContinuousLinearMap.smulRightL ℂ E F
    ((b.coord i).toContinuousLinearMap)
  have heq : fderiv ℂ f = ∑ i, fun y => A i (fderiv ℂ f y (b i)) := by
    ext y v
    rw [Finset.sum_apply, sum_apply]
    change _ = ∑ i, (b.repr v) i • fderiv ℂ f y (b i)
    simp_rw [← map_smul]
    rw [← map_sum, b.sum_repr]
  rw [heq]
  exact DifferentiableOn.sum fun i _ =>
    (A i).differentiable.comp_differentiableOn (differentiableOn_direction hs hd (b i))

theorem smooth (hs : IsOpen s) (hd : DifferentiableOn ℂ f s) :
    ContDiffOn ℂ ∞ f s := by
  rw [contDiffOn_infty]
  intro n
  induction n generalizing F with
  | zero => exact contDiffOn_zero.mpr hd.continuousOn
  | succ n ih =>
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen hs]
    exact ⟨hd, by simp, ih (differentiableOn_fderiv hs hd)⟩

/-- A crude Cauchy estimate by taking `n` equal steps. -/
theorem norm_iteratedFDeriv_le (hr : 0 < r) (hd : DifferentiableOn ℂ f (ball x r))
    (hb : ∀ y ∈ ball x r, ‖f y‖ ≤ a) (n : ℕ) :
    ‖iteratedFDeriv ℂ n f x‖ ≤ (2 * n / r) ^ n * a := by
  induction n generalizing F r a with
  | zero => rw [pow_zero, one_mul, norm_iteratedFDeriv_zero]; exact hb x (mem_ball_self hr)
  | succ n ih =>
    rw [← norm_iteratedFDeriv_fderiv]
    rcases n.eq_zero_or_pos with rfl | hn
    · rw [norm_iteratedFDeriv_zero, pow_one, Nat.cast_one, mul_one, div_mul_eq_mul_div]
      exact norm_fderiv_le hr hd hb
    push_cast
    let d := r / (n + 1)
    have hnp : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    have hdp : 0 < d := by positivity
    have heq : (n : ℝ) * d + d = r := by
      rw [← add_one_mul, mul_comm]
      exact div_mul_cancel₀ _ (by positivity)
    have hs := ball_subset_ball (x := x) (show (n : ℝ) * d ≤ r from by linarith only [heq, hdp])
    have hb' (y) (hy : y ∈ ball x (n * d)) : ‖fderiv ℂ f y‖ ≤ 2 * a / d := by
      have hs' := ball_subset_ball' (show d + dist y x ≤ r from by
        rw [add_comm]
        exact (add_le_add_left (le_of_lt hy) d).trans_eq heq)
      exact norm_fderiv_le hdp (hd.mono hs') (fun z hz => hb z (hs' hz))
    refine (ih (by positivity) ((differentiableOn_fderiv isOpen_ball hd).mono hs) hb').trans_eq ?_
    rw [mul_comm _ d, mul_div_mul_right _ _ hnp.ne', pow_succ, mul_assoc _ _ a,
      ← div_mul_eq_mul_div, show 2 / d = 2 * (n + 1) / r by rw [div_div_eq_mul_div]]

theorem tendsto_iteratedFDeriv (hs : IsOpen s)
    (h : TendstoUniformlyOn u f l s)
    (hd : ∀ᶠ i in l, DifferentiableOn ℂ (u i) s) (hx : x ∈ s) (n : ℕ) :
    Tendsto (fun i => iteratedFDeriv ℂ n (u i) x) l (𝓝 (iteratedFDeriv ℂ n f x)) := by
  have df := limit hs h hd
  obtain ⟨r, hr, hs'⟩ := Metric.isOpen_iff.mp hs x hx
  rw [Metric.tendsto_nhds]
  intro ε hε
  let c := (2 * n / r) ^ n
  have hc : 0 < c + 1 := by positivity
  let δ := ε / (c + 1)
  have hδ : 0 < δ := by positivity
  filter_upwards [hd, Metric.tendstoUniformlyOn_iff.mp h δ hδ] with i di hi
  have smoothAt {g : E → F} (dg : DifferentiableOn ℂ g s) : ContDiffAt ℂ (n : ℕ∞ω) g x :=
    (contDiffOn_infty.mp (smooth hs dg) n).contDiffAt (hs.mem_nhds hx)
  rw [dist_comm, dist_eq_norm, ← iteratedFDeriv_sub_apply (smoothAt df) (smoothAt di)]
  have hb : ∀ y ∈ ball x r, ‖(f - u i) y‖ ≤ δ := by
    intro y hy; rw [Pi.sub_apply, ← dist_eq_norm]; exact (hi y (hs' hy)).le
  calc
    _ ≤ c * δ := norm_iteratedFDeriv_le hr ((df.sub di).mono hs') hb n
    _ < (c + 1) * δ := mul_lt_mul_of_pos_right (lt_add_one _) hδ
    _ = ε := mul_div_cancel₀ _ hc.ne'

theorem iteratedDeriv_slice (hs : IsOpen s) (hd : DifferentiableOn ℂ f s)
    (hx : x ∈ s) (v : E) (n : ℕ) :
    iteratedDeriv n (fun t : ℂ => f (x + t • v)) 0 =
      iteratedFDeriv ℂ n f x (fun _ => v) := by
  let L : ℂ →L[ℂ] E := (ContinuousLinearMap.id ℂ ℂ).smulRight v
  let B := (x + ·) ⁻¹' s
  have ho : IsOpen B := hs.preimage (continuous_const.add continuous_id)
  have ho' := ho.preimage L.continuous
  have h0 : L 0 ∈ B := by rwa [mem_preimage, map_zero, add_zero]
  have hg : ContDiffOn ℂ n (fun y => f (x + y)) B :=
    (contDiffOn_infty.mp (smooth hs hd) n).comp (contDiffOn_const.add contDiffOn_id)
      (fun _ hy => hy)
  rw [iteratedDeriv_eq_iteratedFDeriv]
  change iteratedFDeriv ℂ n ((fun y => f (x + y)) ∘ L) 0 (fun _ => 1) = _
  rw [← iteratedFDerivWithin_of_isOpen n ho' (show 0 ∈ L ⁻¹' B from h0),
    L.iteratedFDerivWithin_comp_right hg ho.uniqueDiffOn ho'.uniqueDiffOn h0 le_rfl,
    iteratedFDerivWithin_of_isOpen n ho h0,
    iteratedFDeriv_comp_add_left, map_zero, add_zero]
  change iteratedFDeriv ℂ n f x (fun _ => (1 : ℂ) • v) = _
  simp only [one_smul]

/-- Holomorphic functions of finitely many complex variables are analytic. -/
theorem analyticOnNhd (hs : IsOpen s) (hd : DifferentiableOn ℂ f s) :
    AnalyticOnNhd ℂ f s := by
  intro x hx
  obtain ⟨r, a, hr, hd, hb⟩ := bounded_ball hs hd hx
  have ha : 0 ≤ a := (norm_nonneg _).trans (hb x (mem_ball_self hr))
  let p : FormalMultilinearSeries ℂ E F :=
    fun n => (n.factorial : ℂ)⁻¹ • iteratedFDeriv ℂ n f x
  let t : NNReal := ⟨r / (2 * Real.exp 1), by positivity⟩
  have htval : (t : ℝ) = r / (2 * Real.exp 1) := rfl
  have ht : 0 < t := NNReal.coe_pos.mp (by rw [htval]; positivity)
  refine ⟨p, t, ?_, ENNReal.coe_pos.mpr ht, ?_⟩
  · refine p.le_radius_of_bound a (fun n => ?_)
    simp only [p, norm_smul, norm_inv, Complex.norm_natCast]
    have hc : (n : ℝ) ^ n / n.factorial ≤ (Real.exp 1) ^ n := by
      rw [← Real.exp_nat_mul, mul_one]
      exact Real.pow_div_factorial_le_exp _ (Nat.cast_nonneg _) _
    have ht' : 2 * (n : ℝ) / r * t = n / Real.exp 1 := by
      rw [htval]
      field_simp
    calc
      _ ≤ (n.factorial : ℝ)⁻¹ * ((2 * n / r) ^ n * a) * t ^ n := by
        gcongr; exact norm_iteratedFDeriv_le hr hd hb n
      _ = (n.factorial : ℝ)⁻¹ * (2 * n / r * t) ^ n * a := by rw [mul_pow]; ring
      _ = ((n : ℝ) ^ n / n.factorial / Real.exp 1 ^ n) * a := by rw [ht', div_pow]; ring
      _ ≤ a := mul_le_of_le_one_left ha ((div_le_one (by positivity)).mpr hc)
  · intro v hv
    rw [eball_coe, mem_ball_zero_iff] at hv
    have hv' : ‖v‖ < r / 2 :=
      hv.trans_le (div_le_div_of_nonneg_left hr.le (by norm_num)
        (le_mul_of_one_le_right (by norm_num) (Real.one_le_exp (by norm_num))))
    have hm : MapsTo (fun z : ℂ => x + z • v) (ball 0 2) (ball x r) := by
      intro z hz
      rw [mem_ball_zero_iff] at hz
      rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul]
      exact (mul_le_mul_of_nonneg_right hz.le (norm_nonneg v)).trans_lt (by linarith only [hv'])
    have hg : DifferentiableOn ℂ (fun z : ℂ => f (x + z • v)) (ball 0 2) :=
      hd.comp ((differentiableOn_id.smul_const v).const_add x) hm
    have ht := Complex.hasSum_taylorSeries_on_ball hg
      (show (1 : ℂ) ∈ ball 0 2 from by norm_num [mem_ball_zero_iff])
    simp only [iteratedDeriv_slice isOpen_ball hd (mem_ball_self hr) v, sub_zero, one_pow,
      one_smul] at ht
    exact ht

end Holo

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ana
