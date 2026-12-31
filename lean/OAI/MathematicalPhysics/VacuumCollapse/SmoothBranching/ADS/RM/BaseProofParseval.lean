module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.BaseAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierWeight
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
public import Mathlib.MeasureTheory.Function.LpSeminorm.Prod
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Fourier analysis with a complete orthonormal system

Bridge Hilbert space theory to the `Arr`/`Fits` API. Scalar Parseval, then
finite systems of fields. Realization of the chosen representatives
by local averages. Proofs of `Base.CAnalysis` and `Base.SAnalysis`, and of
the non-differential part of `Base.Periodic`.

For the application to the periodic cylinder:

* Space analysis uses the Peter–Weyl input; scalar time analysis uses
  a normalized Fourier basis (we also need these two theories separately).
* We check that their products give a basis by an iterated analysis argument.
* Realization remembers continuous values even at seams by periodicity.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM

set_option autoImplicit false

public section
noncomputable section

section
namespace Modes
open Micro MeasureTheory Set Filter
open scoped ComplexConjugate InnerProductSpace Topology

variable {X K I : Type} [MeasurableSpace X] {w : Modes X K}

/-! ## Parseval -/

variable (w)

theorem cf₀_congr {f g} (h : f =ᵐ[w.μ] g) : w.cf₀ f = w.cf₀ g := by
  funext k
  rw [cf₀_def, cf₀_def, ← sub_eq_zero, ← map_sub]
  have hh : ((fun x => conj (w.mode k x) * f x) - fun x => conj (w.mode k x) * g x) =ᵐ[w.μ] 0 :=
    h.mono fun x hx => sub_eq_zero.mpr (congrArg _ hx)
  rw [hintegral_eq _ ((integrable_congr hh).mpr (integrable_zero ..)), integral_congr_ae hh]
  exact integral_zero ..

theorem cf_congr {f g : X → Arr I} (h : f =ᵐ[w.μ] g) : w.cf f = w.cf g := by
  funext p
  rw [cf_def, cf_def, w.cf₀_congr (h.mono fun x hx => congrFun hx p.2)]

theorem pr_cf (f : X → Arr I) (i : I) :
    pr i (w.cf f) = w.cf₀ (fun x => f x i) :=
  funext fun k => w.cf_def f (k,i)

/-- Complete orthonormal system of bounded modes for a finite measure. -/
class Basis : Prop where
  finite : IsFiniteMeasure w.μ
  bdd (k) : MemLp (w.mode k) ⊤ w.μ
  orth (k l) : (∫ x, conj (w.mode k x) * w.mode l x ∂w.μ) = unit l k
  total {f : Arr X} (hf : MemLp f 2 w.μ)
    (h : ∀ k, (∫ x, conj (w.mode k x) * f x ∂w.μ) = 0) : f =ᵐ[w.μ] 0

attribute [local instance] Basis.finite

section
variable [w.Basis] {f g : Arr X}

theorem memLp_mode (k) {p} : MemLp (w.mode k) p w.μ :=
  (Basis.bdd (w := w) k).mono_exponent le_top

theorem integrable_summand (hf : Integrable f w.μ) (k) :
    Integrable (fun x => conj (w.mode k x) * f x) w.μ :=
  (Basis.bdd (w := w) k).star.integrable_mul (memLp_one_iff_integrable.mpr hf)

theorem cf₀_apply (hf : Integrable f w.μ) (k) :
    w.cf₀ f k = ∫ x, conj (w.mode k x) * f x ∂w.μ := by
  rw [cf₀_def]
  exact hintegral_eq _ (w.integrable_summand hf k)

theorem cf₀_mode (l) : w.cf₀ (w.mode l) = unit l :=
  funext fun k => by
    rw [w.cf₀_apply (memLp_one_iff_integrable.mp (w.memLp_mode l)), Basis.orth]

private def vec (k : K) : Lp ℂ 2 w.μ := (w.memLp_mode k).toLp _

private theorem inner_vec (k) (F : Lp ℂ 2 w.μ) :
    ⟪w.vec k, F⟫_ℂ = ∫ x, conj (w.mode k x) * F x ∂w.μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(w.memLp_mode k (p := 2)).coeFn_toLp] with x hx
  rw [vec, hx, RCLike.inner_apply']

private theorem vec_orthonormal : Orthonormal ℂ w.vec := by
  classical
  rw [orthonormal_iff_ite]
  intro k l
  rw [← unit_apply, ← Basis.orth (w := w), inner_vec]
  exact integral_congr_ae ((w.memLp_mode l (p := 2)).coeFn_toLp.mono fun x hx => congrArg _ hx)

private def basis : HilbertBasis K ℂ (Lp ℂ 2 w.μ) :=
  HilbertBasis.mkOfOrthogonalEqBot w.vec_orthonormal (by
    apply eq_bot_iff.mpr
    intro F hF
    rw [Submodule.mem_orthogonal] at hF
    rw [Submodule.mem_bot]
    refine Lp.ext ((Basis.total (Lp.memLp F) ?_).trans (Lp.coeFn_zero ..).symm)
    intro k
    rw [← inner_vec]
    exact hF _ (Submodule.subset_span (mem_range_self _)))

private theorem repr_cf₀ (F : Lp ℂ 2 w.μ) :
    ↑(w.basis.repr F) = w.cf₀ F := by
  funext k
  rw [HilbertBasis.repr_apply_apply, basis, HilbertBasis.coe_mkOfOrthogonalEqBot, inner_vec,
    w.cf₀_apply ((Lp.memLp F).integrable (by norm_num))]

private theorem fits_memℓp {u : Arr K} : Fits 1 u ↔ Memℓp u 2 := by
  rw [fits_iff, memℓp_gen_iff (by norm_num)]
  simp

theorem fits_cf₀ (hf : MemLp f 2 w.μ) : Fits 1 (w.cf₀ f) := by
  rw [fits_memℓp, ← w.cf₀_congr hf.coeFn_toLp, ← repr_cf₀]
  exact lp.memℓp _

theorem cf₀_onto {u : Arr K} (hu : Fits 1 u) :
    ∃ f, MemLp f 2 w.μ ∧ w.cf₀ f = u := by
  obtain ⟨F,hF⟩ := w.basis.repr.surjective ⟨u, fits_memℓp.mp hu⟩
  exact ⟨F, Lp.memLp F, by rw [← repr_cf₀, hF]⟩

theorem pair_cf₀ (hf : MemLp f 2 w.μ) (hg : MemLp g 2 w.μ) :
    pair (w.cf₀ f) (w.cf₀ g) = ∫ x, conj (f x) * g x ∂w.μ := by
  have h := lp.hasSum_inner (𝕜 := ℂ) (w.basis.repr (hf.toLp f)) (w.basis.repr (hg.toLp g))
  rw [repr_cf₀, repr_cf₀, w.cf₀_congr hf.coeFn_toLp, w.cf₀_congr hg.coeFn_toLp,
    LinearIsometryEquiv.inner_map_map, L2.inner_def] at h
  simp only [RCLike.inner_apply'] at h
  rw [((w.fits_cf₀ hf).hasSum_pair_one (w.fits_cf₀ hg)).unique h]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x h₁ h₂
  rw [h₁, h₂]

theorem wnorm_cf₀_sq (hf : MemLp f 2 w.μ) :
    wnorm 1 (w.cf₀ f) ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂w.μ := by
  apply Complex.ofReal_injective
  rw [← (w.fits_cf₀ hf).pair_self, w.pair_cf₀ hf hf, ← integral_complex_ofReal]
  simp only [Complex.conj_mul', Complex.ofReal_pow]

end

/-! ## Systems -/

/-- A mode in one component. -/
@[expose] def wave (p : K × I) (x : X) : Arr I :=
  w.mode p.1 x • unit p.2

section
variable [w.Basis]

theorem cf_wave (p : K × I) : w.cf (w.wave p) = unit p := by
  classical
  obtain ⟨k,i⟩ := p
  funext ⟨l,j⟩
  by_cases h : j = i
  · subst j
    simp [cf_def, wave, unit_apply, cf₀_mode]
  · simp [cf_def, wave, h, show (fun _ : X => (0:ℂ)) = 0 from rfl]

variable [Fintype I] {f g : X → Arr I}

theorem memLp_wave (p : K × I) {q} : MemLp (w.wave p) q w.μ :=
  .of_eval fun _ => (w.memLp_mode _).mul_const _

theorem cf_apply (hf : Integrable f w.μ) (p) :
    w.cf f p = ∫ x, conj (w.mode p.1 x) * f x p.2 ∂w.μ :=
  (w.cf_def _ _).trans (w.cf₀_apply (hf.eval _) _)

theorem fits_cf (hf : MemLp f 2 w.μ) : Fits 1 (w.cf f) := by
  apply (fits_fiber_iff (w := 1)).mpr
  intro i
  rw [pr_cf]
  exact w.fits_cf₀ (hf.eval _)

theorem pair_cf (hf : MemLp f 2 w.μ) (hg : MemLp g 2 w.μ) :
    pair (w.cf f) (w.cf g) = ∫ x, star (f x) ⬝ᵥ g x ∂w.μ := by
  have hf' : Fits (Wt.fiber (1 : Wt K))⁻¹ (w.cf f) := by simpa using w.fits_cf hf
  rw [hf'.pair_sum_pr (w.fits_cf hg)]
  simp only [dotProduct]
  rw [integral_finsetSum]
  swap; · exact fun i _ => (hf.eval i).star.integrable_mul (hg.eval i)
  exact Finset.sum_congr rfl fun i _ => by
    rw [pr_cf, pr_cf]
    exact w.pair_cf₀ (hf.eval i) (hg.eval i)

theorem wnorm_cf_sq (hf : MemLp f 2 w.μ) :
    wnorm 1 (w.cf f) ^ 2 = ∫ x, ∑ i, ‖f x i‖ ^ 2 ∂w.μ := by
  apply Complex.ofReal_injective
  rw [← (w.fits_cf hf).pair_self, w.pair_cf hf hf, ← integral_complex_ofReal]
  simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul', Complex.ofReal_sum,
    Complex.ofReal_pow]

theorem ball_cf_iff (hf : MemLp f 2 w.μ) (A) :
    Ball 1 (w.cf f) A ↔ 0 ≤ A ∧ (∫ x, ∑ i, ‖f x i‖ ^ 2 ∂w.μ) ≤ A ^ 2 := by
  rw [← w.wnorm_cf_sq hf]
  exact ball_iff_energy (w.fits_cf hf).energy

end

section
variable {E : Type} [NormedAddCommGroup E] {μ : Measure X}

theorem lpNorm_sq {f : X → E} (hf : MemLp f 2 μ) :
    lpNorm f 2 μ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by simp) hf.aestronglyMeasurable]
  convert Real.sq_sqrt (integral_nonneg (μ := μ) fun x => sq_nonneg ‖f x‖) using 2
  simp [Real.sqrt_eq_rpow]

theorem integrable_sq {f : X → E} (hf : MemLp f 2 μ) :
    Integrable (fun x => ‖f x‖ ^ 2) μ := hf.norm.integrable_sq

variable [Fintype I]

theorem norm_sq_le (v : I → E) : ‖v‖ ^ 2 ≤ ∑ i, ‖v i‖ ^ 2 := by
  rw [← Real.le_sqrt (norm_nonneg _) (by positivity),
    pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
  exact fun i => Real.le_sqrt_of_sq_le
    (Finset.single_le_sum (f := fun i => ‖v i‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i))

theorem sum_sq_le (v : I → E) : ∑ i, ‖v i‖ ^ 2 ≤ Fintype.card I * ‖v‖ ^ 2 :=
  Finset.sum_le_card_nsmul _ _ _ (fun i _ =>
    pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm v i) _)
    |>.trans_eq (by simp)

theorem integrable_sum_sq {f : X → I → E} (hf : MemLp f 2 μ) :
    Integrable (fun x => ∑ i, ‖f x i‖ ^ 2) μ :=
  integrable_finsetSum _ fun i _ => integrable_sq (hf.eval i)

variable [w.Basis] {f : X → Arr I}

theorem lpNorm_le_wnorm_cf (hf : MemLp f 2 w.μ) :
    lpNorm f 2 w.μ ≤ wnorm 1 (w.cf f) := by
  rw [← sq_le_sq₀ lpNorm_nonneg (wnorm_nonneg ..), lpNorm_sq hf, w.wnorm_cf_sq hf]
  exact integral_mono (integrable_sq hf) (integrable_sum_sq hf) fun _ => norm_sq_le _

theorem wnorm_cf_le (hf : MemLp f 2 w.μ) :
    wnorm 1 (w.cf f) ≤ √(Fintype.card I) * lpNorm f 2 w.μ := by
  rw [← sq_le_sq₀ (wnorm_nonneg ..) (mul_nonneg (Real.sqrt_nonneg _) lpNorm_nonneg),
    mul_pow, lpNorm_sq hf, w.wnorm_cf_sq hf, Real.sq_sqrt (by positivity), ← integral_const_mul]
  exact integral_mono (integrable_sum_sq hf) ((integrable_sq hf).const_mul _)
    fun _ => sum_sq_le _

end

section
/-! ## Representatives by local averages -/

theorem avg_cf₀ [w.Basis] {f : Arr X} (hf : MemLp f 2 w.μ) {s} (hs : MeasurableSet s) :
    w.avg s (w.cf₀ f) = ⨍ x in s, f x ∂w.μ := by
  have h : MemLp (s.indicator 1 : Arr X) 2 w.μ := (memLp_const (1:ℂ)).indicator hs
  rw [avg_def, w.pair_cf₀ h hf, setAverage_eq, Complex.real_smul, Complex.ofReal_inv,
    ← integral_indicator hs]
  congr 1
  apply integral_congr_ae
  exact .of_forall fun x => by by_cases hx : x ∈ s <;> simp [hx]

open Metric

variable [MetricSpace X]

/-- Wrap preserves almost all points and returns any other point
to the support. -/
class Cell : Prop where
  fixed : w.wrap =ᵐ[w.μ] id
  pos {x : X} {s} (hs : s ∈ 𝓝 (w.wrap x)) : 0 < w.μ s

variable [BorelSpace X] [w.Basis]

theorem fn₀_cf₀ {f : Arr X} (hf : MemLp f 2 w.μ) (x) :
    w.fn₀ (w.cf₀ f) x =
      smallLim (fun r => ⨍ y in closedBall (w.wrap x) r, f y ∂w.μ) := by
  rw [fn₀_def]
  exact congrArg _ (funext fun _ => w.avg_cf₀ hf measurableSet_closedBall)

variable [w.Cell]

section
variable [SecondCountableTopology X] [HasBesicovitchCovering X]

theorem fn₀_cf₀_ae {f : Arr X} (hf : MemLp f 2 w.μ) :
    w.fn₀ (w.cf₀ f) =ᵐ[w.μ] f := by
  have h := (Besicovitch.vitaliFamily w.μ).ae_tendsto_average
    (hf.integrable (by norm_num)).locallyIntegrable
  filter_upwards [h, Cell.fixed (w := w)] with x hx hwrap
  rw [w.fn₀_cf₀ hf, hwrap]
  exact smallLim_eq (hx.comp (Besicovitch.tendsto_filterAt w.μ x))

theorem rep₀ {u : Arr K} (hu : Fits 1 u) :
    MemLp (w.fn₀ u) 2 w.μ ∧ w.cf₀ (w.fn₀ u) = u := by
  obtain ⟨f,hf,rfl⟩ := w.cf₀_onto hu
  have h := w.fn₀_cf₀_ae hf
  exact ⟨hf.ae_eq h.symm, w.cf₀_congr h⟩

variable [Fintype I]

theorem fn_cf_ae {f : X → Arr I} (hf : MemLp f 2 w.μ) :
    w.fn (w.cf f) =ᵐ[w.μ] f := by
  filter_upwards [ae_all_iff.mpr (fun i => w.fn₀_cf₀_ae (hf.eval i))] with x hx
  exact funext fun i => by rw [fn_def, pr_cf]; exact hx i

theorem rep {u : Arr (K × I)} (hu : Fits 1 u) :
    MemLp (w.fn u) 2 w.μ ∧ w.cf (w.fn u) = u := by
  have h (i) := w.rep₀ ((fits_fiber_iff (w := 1)).mp hu i)
  constructor
  · exact .of_eval fun i => by simpa only [fn_def] using (h i).1
  · funext p
    simp only [cf_def, fn_def]
    exact congrFun (h p.2).2 p.1

end

/-! ## Local properties -/

private theorem cluster {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] {f : X → E} (hf : MemLp f 2 w.μ)
    {x s} (hs : s ∈ 𝓝 (w.wrap x)) {z b}
    (h : ∀ᵐ y ∂w.μ, y ∈ s → dist (f y) z ≤ b) :
    ∃ v, dist v z ≤ b ∧
      Tendsto (fun r => ⨍ y in closedBall (w.wrap x) r, f y ∂w.μ)
        (Ultrafilter.of (𝓝[>] (0:ℝ))) (𝓝 v) := by
  apply (isCompact_closedBall z b).ultrafilter_le_nhds
    ((Ultrafilter.of (𝓝[>] (0:ℝ))).map (fun r => ⨍ y in closedBall (w.wrap x) r, f y ∂w.μ))
  rw [le_principal_iff]
  apply Ultrafilter.of_le
  obtain ⟨δ, hδ, sub⟩ := nhds_basis_closedBall.mem_iff.mp hs
  filter_upwards [Ioc_mem_nhdsGT hδ] with r hr
  exact (convex_closedBall z b).set_average_mem isClosed_closedBall
    (Cell.pos (closedBall_mem_nhds _ hr.1)).ne' (measure_ne_top _ _)
    ((ae_restrict_iff' measurableSet_closedBall).mpr
      (h.mono fun _ hy hy' => hy (sub (closedBall_subset_closedBall hr.2 hy'))))
    (hf.integrable (by norm_num)).integrableOn

theorem fn₀_cf₀_at {f : Arr X} (hf : MemLp f 2 w.μ) {x}
    (hc : ContinuousAt f (w.wrap x)) :
    w.fn₀ (w.cf₀ f) x = f (w.wrap x) := by
  apply eq_of_forall_dist_le
  intro ε hε
  obtain ⟨v,hv,h⟩ := w.cluster hf
    (hc.preimage_mem_nhds (closedBall_mem_nhds _ hε))
    (.of_forall fun _ hy => mem_closedBall.mp hy)
  rw [w.fn₀_cf₀ hf, smallLim_ultra h]
  exact hv

theorem dist_fn_cf [Fintype I] {f : X → Arr I} (hf : MemLp f 2 w.μ)
    {x s} (hs : s ∈ 𝓝 (w.wrap x)) {z b}
    (h : ∀ᵐ y ∂w.μ, y ∈ s → dist (f y) z ≤ b) :
    dist (w.fn (w.cf f) x) z ≤ b := by
  obtain ⟨v,hv,hl⟩ := w.cluster hf hs h
  suffices w.fn (w.cf f) x = v by rwa [this]
  funext i
  rw [fn_def, pr_cf, w.fn₀_cf₀ (hf.eval i)]
  apply smallLim_ultra
  refine (tendsto_pi_nhds.mp hl i).congr' (.of_forall fun r => ?_)
  dsimp only
  rw [average_eq, average_eq, Pi.smul_apply, eval_integral]
  exact fun j => ((hf.eval j).integrable (by norm_num)).integrableOn

theorem fn_cf_local [Fintype I] {f : X → Arr I} (hf : MemLp f 2 w.μ)
    {x s} (hs : s ∈ 𝓝 (w.wrap x)) {g : X → Arr I}
    (h : ∀ᵐ y ∂w.μ, y ∈ s → f y = g y) (hc : ContinuousAt g (w.wrap x)) :
    w.fn (w.cf f) x = g (w.wrap x) := by
  apply eq_of_forall_dist_le
  intro ε hε
  apply w.dist_fn_cf hf (inter_mem hs (hc.preimage_mem_nhds (closedBall_mem_nhds _ hε)))
  exact h.mono fun y hy hy' => (hy hy'.1).symm ▸ mem_closedBall.mp hy'.2

end

/-! ## Product systems -/

variable {Y L : Type} [MeasurableSpace Y] (v : Modes Y L)

section
variable {E : Type} [NormedAddCommGroup E] {μ : Measure X} {ν : Measure Y}
  [IsFiniteMeasure μ] [IsFiniteMeasure ν] {f : X × Y → E}

theorem memLp_two_right (hf : MemLp f 2 (μ.prod ν)) :
    ∀ᵐ x ∂μ, MemLp (fun y => f (x,y)) 2 ν := by
  filter_upwards [(hf.integrable (by norm_num)).prod_right_ae,
    (integrable_sq hf).prod_right_ae] with x hx hx'
  exact (memLp_two_iff_integrable_sq_norm hx.1).mpr hx'

theorem memLp_top_right (hf : MemLp f ⊤ (μ.prod ν)) :
    ∀ᵐ x ∂μ, MemLp (fun y => f (x,y)) ⊤ ν := by
  filter_upwards [(hf.integrable le_top).prod_right_ae,
    Measure.ae_ae_of_ae_prod (ae_le_lpNorm_exponent_top hf)] with x hx hx'
  exact .of_bound hx.1 _ hx'

end

section
variable {μ : Measure X} [IsFiniteMeasure μ] [v.Basis] {f : Arr (X × Y)}

theorem integrable_cf₀ (hf : Integrable f (μ.prod v.μ)) (l) :
    Integrable (fun x => v.cf₀ (fun y => f (x,y)) l) μ := by
  have h : Integrable (fun p => conj (v.mode l p.2) * f p) (μ.prod v.μ) :=
    (((Basis.bdd l).comp_snd μ).star.integrable_mul (memLp_one_iff_integrable.mpr hf))
  refine h.integral_prod_left.congr (hf.prod_right_ae.mono fun x hx => ?_)
  exact (v.cf₀_apply hx l).symm

theorem memLp_cf₀ (hf : MemLp f 2 (μ.prod v.μ)) (l) :
    MemLp (fun x => v.cf₀ (fun y => f (x,y)) l) 2 μ := by
  have hm := (v.integrable_cf₀ (hf.integrable (by norm_num)) l).1
  refine (memLp_two_iff_integrable_sq_norm hm).mpr ?_
  refine (integrable_sq hf).integral_prod_left.mono' (hm.norm.pow 2) ?_
  filter_upwards [memLp_two_right hf] with x hx
  rw [Real.norm_of_nonneg (sq_nonneg _), ← v.wnorm_cf₀_sq hx]
  exact pow_le_pow_left₀ (norm_nonneg _) (by simpa using (v.fits_cf₀ hx).self.coord l) _

end

/-- Product system. -/
@[expose] def prod : Modes (X × Y) (K × L) :=
  ⟨w.μ.prod v.μ, fun k x => w.mode k.1 x.1 * v.mode k.2 x.2, Prod.map w.wrap v.wrap⟩

section
variable [w.Basis] [v.Basis] {f : Arr (X × Y)}

private theorem prod_top (p) : MemLp ((w.prod v).mode p) ⊤ (w.μ.prod v.μ) :=
  ((Basis.bdd p.1).comp_fst _).mul ((Basis.bdd p.2).comp_snd _)

theorem integral_prod_mode (hf : Integrable f (w.μ.prod v.μ)) (k l) :
    (∫ p, conj (w.mode k p.1 * v.mode l p.2) * f p ∂w.μ.prod v.μ) =
      w.cf₀ (fun x => v.cf₀ (fun y => f (x,y)) l) k := by
  rw [integral_prod, w.cf₀_apply (v.integrable_cf₀ hf l)]
  · refine integral_congr_ae (hf.prod_right_ae.mono fun x hx => ?_)
    simp only [v.cf₀_apply hx, map_mul, mul_assoc, integral_const_mul]
  · exact (w.prod_top v (k,l)).star.integrable_mul (memLp_one_iff_integrable.mpr hf)

private theorem prod_orth (k l k' l') :
    (∫ p, conj ((w.prod v).mode (k,l) p) * (w.prod v).mode (k',l') p ∂(w.prod v).μ)
      = unit (k',l') (k,l) := by
  classical
  simp only [prod, map_mul]
  rw [show (fun p => _ * _) = _ from funext fun _ => mul_mul_mul_comm ..,
    integral_prod_mul (fun x => conj (w.mode k x) * w.mode k' x)
      (fun y => conj (v.mode l y) * v.mode l' y), Basis.orth, Basis.orth]
  by_cases h : l = l' <;> simp [unit_apply, h]

theorem basis_prod [Countable L] : (w.prod v).Basis where
  finite := by unfold prod; dsimp; infer_instance
  bdd := w.prod_top v
  orth := fun (k,l) (k',l') => w.prod_orth v ..
  total := by
    intro f hf h
    change MemLp f 2 (w.μ.prod v.μ) at hf
    have hi := hf.integrable (by norm_num)
    have h₀ (l) : ∀ᵐ x ∂w.μ, v.cf₀ (fun y => f (x,y)) l = 0 := by
      apply Basis.total (v.memLp_cf₀ hf l)
      intro k
      rw [← w.cf₀_apply (v.integrable_cf₀ hi l), ← integral_prod_mode w v hi]
      exact h (k,l)
    suffices (∫ p, ‖f p‖ ∂w.μ.prod v.μ) = 0 from
      ((integral_eq_zero_iff_of_nonneg (fun _ => norm_nonneg _) hi.norm).mp this).mono
        fun _ h' => norm_eq_zero.mp h'
    rw [integral_prod _ hi.norm]
    apply integral_eq_zero_of_ae
    filter_upwards [memLp_two_right hf, ae_all_iff.mpr h₀] with x hx hx'
    apply integral_eq_zero_of_ae
    exact (Basis.total hx fun l => by
      rw [← v.cf₀_apply (hx.integrable (by norm_num)), hx']).mono fun _ h' => norm_eq_zero.mpr h'

theorem integral_prod_mode_swap (hf : Integrable f (w.μ.prod v.μ)) (k l) :
    (∫ p, conj (w.mode k p.1 * v.mode l p.2) * f p ∂w.μ.prod v.μ) =
      v.cf₀ (fun y => w.cf₀ (fun x => f (x,y)) k) l := by
  rw [← integral_prod_swap]
  simp only [Prod.fst_swap, Prod.snd_swap, mul_comm (w.mode k _) (v.mode l _)]
  exact v.integral_prod_mode w hf.swap l k

end

/-! ## Cell properties -/

section
variable [MetricSpace X] [MetricSpace Y] [w.Cell] [v.Cell]

theorem cell_prod [SFinite w.μ] [SFinite v.μ] : (w.prod v).Cell where
  fixed := by
    change Prod.map w.wrap v.wrap =ᵐ[w.μ.prod v.μ] id
    filter_upwards [Measure.quasiMeasurePreserving_fst (μ := w.μ) (ν := v.μ) |>.ae Cell.fixed,
      Measure.quasiMeasurePreserving_snd (μ := w.μ) (ν := v.μ) |>.ae Cell.fixed] with x hx hx'
    exact Prod.ext hx hx'
  pos := by
    rintro ⟨x,y⟩ s hs
    change s ∈ 𝓝 (w.wrap x, v.wrap y) at hs
    rw [nhds_prod_eq] at hs
    obtain ⟨s₁,h₁,s₂,h₂,h⟩ := mem_prod_iff.mp hs
    refine (measure_mono (μ := w.μ.prod v.μ) h).trans_lt' ?_
    rw [Measure.prod_prod]
    exact ENNReal.mul_pos (Cell.pos h₁).ne' (Cell.pos h₂).ne'

end

end Modes
end

namespace Build
open Micro MeasureTheory Set Filter
open scoped ComplexConjugate Topology ContDiff Real

/-! ## Concrete systems for the cylinder -/

private theorem besicovitch {X Y : Type} [MetricSpace X] [MetricSpace Y]
    [HasBesicovitchCovering Y] {f : X → Y} (h : Isometry f) : HasBesicovitchCovering X where
  no_satelliteConfig := by
    obtain ⟨N,τ,hτ,hN⟩ := HasBesicovitchCovering.no_satelliteConfig (α := Y)
    refine ⟨N,τ,hτ,⟨fun c => hN.false ?_⟩⟩
    exact {
      c := fun i => f (c.c i)
      r := c.r
      rpos := c.rpos
      h := by simp only [h.dist_eq]; exact c.h
      hlast := by simp only [h.dist_eq]; exact c.hlast
      inter := by simp only [h.dist_eq]; exact c.inter
    }

scoped instance : HasBesicovitchCovering S3 :=
  besicovitch (f := Subtype.val) (fun _ _ => rfl)

scoped instance : HasBesicovitchCovering ESU :=
  besicovitch (f := Prod.map id Subtype.val) (fun _ _ => rfl)

variable {E : Type} [NormedAddCommGroup E]

theorem compact_lp {X : Type} [TopologicalSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {s} (hc : IsCompact s) (hs : ∀ᵐ x ∂μ, x ∈ s)
    {f : X → E} (hf : Continuous f) {p} : MemLp f p μ := by
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuousOn hf.continuousOn
  exact .of_bound hf.aestronglyMeasurable C (hs.mono hC)

theorem space_lp {f : S3 → E} (hf : Continuous f) {p} : MemLp f p area3 :=
  compact_lp isCompact_univ (.of_forall fun _ => trivial) hf

scoped instance [PeterAPI] : spaceWaves.Basis where
  finite := inferInstanceAs (IsFiniteMeasure area3)
  bdd k := space_lp (PeterAPI.psi_cm k).continuous
  orth := PeterAPI.psi_ortho
  total := PeterAPI.psi_complete

scoped instance : spaceWaves.Cell where
  fixed := .rfl
  pos h := Measure.measure_pos_of_mem_nhds area3 h

section
variable [Period]

theorem time_lp {f : ℝ → E} (hf : Continuous f) {p} : MemLp f p timeVol :=
  compact_lp isCompact_Icc
    ((ae_restrict_mem measurableSet_Ioc).mono fun _ h => Ioc_subset_Icc_self h) hf

theorem time_wrap (x) : timeWrap x ∈ Ioc 0 Period.len := by
  simpa [timeWrap] using toIocMod_mem_Ioc Period.len_pos 0 x

scoped instance : timeWaves.Cell where
  fixed := (ae_restrict_mem measurableSet_Ioc).mono fun _ h =>
    (toIocMod_eq_self Period.len_pos).mpr (by rwa [zero_add])
  pos := by
    intro x s hs
    change 0 < timeVol s
    rw [timeVol, Measure.restrict_apply' measurableSet_Ioc]
    have hx := time_wrap x
    have hh : s ∩ Ioc 0 Period.len ∈ 𝓝[≤] (timeWrap x) :=
      inter_mem (mem_nhdsWithin_of_mem_nhds hs) (Ioc_mem_nhdsLE_of_mem hx)
    obtain ⟨a,ha,hsub⟩ := mem_nhdsLE_iff_exists_Ioc_subset.mp hh
    exact (measure_mono hsub).trans_lt' (by
      rw [Real.volume_Ioc]
      exact ENNReal.ofReal_pos.mpr (sub_pos.mpr ha))

theorem char_smooth (k) : ContDiff ℝ ∞ (tchar k) :=
  (contDiff_const.mul Complex.ofRealCLM.contDiff).cexp

theorem mode_smooth (k) : ContDiff ℝ ∞ (tmode k) :=
  (char_smooth k).div_const _

private theorem fourier_char (k : ℤ) (x : ℝ) :
    fourier k (x : AddCircle Period.len) = tchar k x := by
  rw [fourier_coe_apply, tchar]
  congr 1
  unfold Period.len tau
  have hπ : (π:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have hr : (Period.rad:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Period.rad_pos.ne'
  push_cast
  field_simp

private theorem mode_orth (k l : ℤ) :
    (∫ x, conj (tmode k x) * tmode l x ∂timeVol) = unit l k := by
  have : Fact (0 < Period.len) := ⟨Period.len_pos⟩
  have h := fourierCoeff_eq_intervalIntegral (T := Period.len) (fourier l) k 0
  rw [fourierCoeff_fourier, Pi.single_apply, ← unit_apply, zero_add,
    intervalIntegral.integral_of_le Period.len_pos.le, ← integral_smul] at h
  rw [h, timeVol]
  refine integral_congr_ae (.of_forall fun x => ?_)
  dsimp only
  rw [fourier_char, fourier_char, conj_tmode, tmode, tmode, div_mul_div_comm,
    ← Complex.ofReal_mul, Real.mul_self_sqrt Period.len_pos.le, Complex.real_smul,
    smul_eq_mul, one_div, Complex.ofReal_inv, inv_mul_eq_div]

private theorem mode_total {f : Arr ℝ} (hf : MemLp f 2 timeVol)
    (h : ∀ k, (∫ x, conj (tmode k x) * f x ∂timeVol) = 0) : f =ᵐ[timeVol] 0 := by
  have h₀ (k) : fourierCoeffOn Period.len_pos f k = 0 := by
    specialize h k
    simp_rw [conj_tmode, tmode, div_mul_eq_mul_div, integral_div] at h
    have hn : (√Period.len : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Period.len_pos).ne'
    rw [fourierCoeffOn_eq_integral, intervalIntegral.integral_of_le Period.len_pos.le]
    rw [sub_zero]
    simp only [fourier_char, smul_eq_mul]
    rw [show (∫ x in Ioc 0 Period.len, tchar (-k) x * f x) = 0 from
      (div_eq_zero_iff.mp h).resolve_right hn, smul_zero]
  have h₁ := tsum_sq_fourierCoeffOn Period.len_pos hf
  rw [intervalIntegral.integral_of_le Period.len_pos.le, sub_zero, smul_eq_mul] at h₁
  have h₂ : (∫ x, ‖f x‖ ^ 2 ∂timeVol) = 0 := by
    apply (mul_eq_zero.mp (?_ : Period.len⁻¹ * _ = 0)).resolve_left
      (inv_ne_zero Period.len_pos.ne')
    rw [timeVol, ← h₁]
    simp [h₀]
  filter_upwards
    [(integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) (Modes.integrable_sq hf)).mp h₂]
    with x hx
  simpa using hx

scoped instance : timeWaves.Basis where
  finite := inferInstanceAs (IsFiniteMeasure timeVol)
  bdd k := time_lp (mode_smooth k).continuous
  orth := mode_orth
  total := mode_total

scoped instance [PeterAPI] : cylWaves.Basis :=
  Modes.basis_prod timeWaves spaceWaves

scoped instance : cylWaves.Cell :=
  haveI : SFinite timeWaves.μ := inferInstanceAs (SFinite timeVol)
  haveI : SFinite spaceWaves.μ := inferInstanceAs (SFinite area3)
  Modes.cell_prod timeWaves spaceWaves

/-! ## Periodic cells -/

section
variable {X : Type} [MeasurableSpace X] {μ : Measure X}

private theorem ae_cells {t : X → ℝ} (ht : Measurable t) {p : X → Prop}
    (h : ∀ s, ∀ᵐ x ∂μ.restrict (t ⁻¹' Ioc s (s + Period.len)), p x) :
    ∀ᵐ x ∂μ, p x := by
  have h' (s : ℚ) : ∀ᵐ x ∂μ, t x ∈ Ioc (s : ℝ) (s + Period.len) → p x :=
    (ae_restrict_iff' (ht measurableSet_Ioc)).mp (h s)
  filter_upwards [ae_all_iff.mpr h'] with x hx
  obtain ⟨s,h₁,h₂⟩ := exists_rat_btwn (sub_lt_self (t x) Period.len_pos)
  exact hx s ⟨h₂, (sub_lt_iff_lt_add.mp h₁).le⟩

omit [Period] in
theorem lp_union [SFinite μ] {s t} {f : X → E} {p}
    (h₁ : MemLp f p (μ.restrict s)) (h₂ : MemLp f p (μ.restrict t)) :
    MemLp f p (μ.restrict (s ∪ t)) := by
  rw [← Measure.restrict_toMeasurable_of_sFinite] at h₁ h₂
  let S := toMeasurable μ s
  let T := toMeasurable μ t
  have hs : MeasurableSet S := measurableSet_toMeasurable ..
  have ht : MeasurableSet T := measurableSet_toMeasurable ..
  suffices MemLp f p (μ.restrict (S ∪ T)) from this.mono_measure (Measure.restrict_mono
    (union_subset_union (subset_toMeasurable ..) (subset_toMeasurable ..)) le_rfl)
  rw [← memLp_indicator_iff_restrict (hs.union ht),
    eq_sub_of_add_eq (indicator_union_add_inter f S T)]
  exact (((memLp_indicator_iff_restrict hs).mpr h₁).add
    ((memLp_indicator_iff_restrict ht).mpr h₂)).sub
    ((memLp_indicator_iff_restrict (hs.inter ht)).mpr
      (h₁.mono_measure (Measure.restrict_mono inter_subset_left le_rfl)))

private theorem compact_cells [SFinite μ] [TopologicalSpace X] {t : X → ℝ} (ht : Continuous t)
    {f : X → E} {p} (h : ∀ s, MemLp f p (μ.restrict (t ⁻¹' Ioc s (s + Period.len))))
    {K} (hc : IsCompact K) : MemLp f p (μ.restrict K) := by
  refine hc.induction_on ?_ ?_ ?_ ?_
  · simp
  · exact fun _ _ hs hf => hf.mono_measure (Measure.restrict_mono hs le_rfl)
  · exact fun _ _ => lp_union
  · intro x _
    obtain ⟨s,h₁,h₂⟩ := exists_between (sub_lt_self (t x) Period.len_pos)
    exact ⟨_, ht.continuousWithinAt (Ioc_mem_nhds h₂ (sub_lt_iff_lt_add.mp h₁)), h s⟩

end

theorem time_mp (s) :
    MeasurePreserving timeWrap (volume.restrict (Ioc s (s + Period.len))) timeVol := by
  have : Fact (0 < Period.len) := ⟨Period.len_pos⟩
  rw [timeVol]
  conv_rhs => rw [← zero_add Period.len]
  exact (measurePreserving_subtype_coe measurableSet_Ioc).comp
    ((AddCircle.measurePreserving_equivIoc Period.len).comp
      (AddCircle.measurePreserving_mk Period.len s))

theorem time_offset (x) : ∃ n : ℤ, timeWrap x + n • Period.len = x :=
  ⟨_, toIocMod_add_toIocDiv_zsmul Period.len_pos 0 x⟩

theorem time_comp {T : Type} {f : ℝ → T} (hp : Function.Periodic f Period.len) :
    f ∘ timeWrap = f := by
  funext x
  obtain ⟨n,hn⟩ := time_offset x
  exact (hp.zsmul n _).symm.trans (congrArg f hn)

theorem time_ae_all {P : ℝ → Prop} (hp : Function.Periodic P Period.len)
    (h : ∀ᵐ t ∂timeVol, P t) : ∀ᵐ t ∂volume, P t := by
  rw [← time_comp hp]
  exact ae_cells measurable_id fun s => (time_mp s).quasiMeasurePreserving.ae h

theorem time_lp_all {f : ℝ → E} (hp : Function.Periodic f Period.len) {p}
    (hf : MemLp f p timeVol) (a b : ℝ) : MemLp f p (volume.restrict (Icc a b)) := by
  rw [← time_comp hp]
  exact compact_cells continuous_id (fun s => hf.comp_measurePreserving (time_mp s)) isCompact_Icc

theorem time_integral_all [NormedSpace ℝ E] {f : ℝ → E} (hp : Function.Periodic f Period.len)
    (s : ℝ) : (∫ t in s..s + Period.len, f t) = ∫ t, f t ∂timeVol := by
  rw [hp.intervalIntegral_add_eq s 0, zero_add,
    intervalIntegral.integral_of_le Period.len_pos.le]; rfl

theorem time_shift_mp (s : ℝ) :
    MeasurePreserving (· + s) timeVol (volume.restrict (Ioc s (s + Period.len))) := by
  have h := (measurePreserving_add_right volume s).restrict_preimage
    (measurableSet_Ioc (a := s) (b := s + Period.len))
  rwa [preimage_add_const_Ioc, sub_self, add_sub_cancel_left] at h

private theorem cell_prod (s) :
    cellVol s = (volume.restrict (Ioc s (s + Period.len))).prod area3 := by
  rw [cellVol, volESU, ← Measure.prod_restrict, Measure.restrict_univ]

private theorem cell_fst (s) :
    volESU.restrict (Prod.fst ⁻¹' Ioc s (s + Period.len)) = cellVol s := by
  rw [cellVol, prod_univ]

theorem cyl_mp (s) : MeasurePreserving cylWrap (cellVol s) cylVol := by
  rw [cell_prod]
  exact (time_mp s).prod (MeasurePreserving.id area3)

theorem cyl_shift_mp (s) : MeasurePreserving (ESU.shift s) cylVol (cellVol s) := by
  rw [cell_prod]
  exact (time_shift_mp s).prod (MeasurePreserving.id area3)

theorem cyl_comp {T : Type} {f : ESU → T} (hp : Per f) : f ∘ cylWrap = f :=
  funext fun _ => congrFun (time_comp (hp.periodic _)) _

private theorem ae_wrap {P : ESU → Prop} (h : ∀ᵐ x ∂cylVol, P x) :
    ∀ᵐ x ∂volESU, P (cylWrap x) := by
  apply ae_cells measurable_fst
  intro s
  rw [cell_fst]
  exact (cyl_mp s).quasiMeasurePreserving.ae h

theorem cyl_ae {P : ESU → Prop} (hp : Per P) (h : ∀ᵐ x ∂cylVol, P x) :
    ∀ᵐ x ∂volESU, P x := by
  rw [← cyl_comp hp]
  exact ae_wrap h

theorem cyl_meas {f : ESU → E} (hp : Per f) (h : AEStronglyMeasurable f cylVol) :
    AEStronglyMeasurable f volESU := by
  rw [← cyl_comp hp]
  exact ⟨_, h.stronglyMeasurable_mk.comp_measurable (cyl_mp 0).measurable,
    ae_wrap h.ae_eq_mk⟩

theorem cyl_lp_cell {f : ESU → E} (hp : Per f) {p} (h : MemLp f p cylVol) (s) :
    MemLp f p (cellVol s) := by
  rw [← cyl_comp hp]
  exact h.comp_measurePreserving (cyl_mp s)

theorem cyl_lp_compact {f : ESU → E} (hp : Per f) {p} (h : MemLp f p cylVol)
    {K} (hc : IsCompact K) : MemLp f p (volESU.restrict K) := by
  refine compact_cells continuous_fst ?_ hc
  intro s
  rw [cell_fst]
  exact cyl_lp_cell hp h s

omit [Period] in
theorem integral_mp {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    [NormedSpace ℝ E] {μ : Measure X} {ν : Measure Y} {g} (h : MeasurePreserving g μ ν)
    {f : Y → E} (hf : AEStronglyMeasurable f ν) :
    (∫ x, f (g x) ∂μ) = ∫ y, f y ∂ν := by
  rw [← h.map_eq] at hf ⊢
  exact (integral_map h.measurable.aemeasurable hf).symm

private theorem cyl_in (x : ESU) :
    cylWrap x ∈ Icc 0 Period.len ×ˢ univ :=
  ⟨Ioc_subset_Icc_self (time_wrap x.1), trivial⟩

theorem cyl_lp {f : ESU → E} (hf : Continuous f) {p} : MemLp f p cylVol := by
  refine compact_lp ((isCompact_Icc (a := 0) (b := Period.len)).prod isCompact_univ) ?_ hf
  have : cylWrap =ᵐ[cylVol] id := Modes.Cell.fixed (w := cylWaves)
  exact this.mono fun x hx => (show x = cylWrap x from hx.symm) ▸ cyl_in x

theorem cyl_bdd {f : ESU → E} (hp : Per f) (hf : Continuous f) :
    ∃ C, ∀ x, ‖f x‖ ≤ C := by
  obtain ⟨C,hC⟩ :=
    ((isCompact_Icc (a := 0) (b := Period.len)).prod isCompact_univ).exists_bound_of_continuousOn
      hf.continuousOn
  rw [← cyl_comp hp]
  exact ⟨C, fun x => hC _ (cyl_in x)⟩

omit [Period] in
theorem makePeriodic
    (ederiv : ∀ {E : Type} [Period] [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ESU → E}
      (_ : Per f) (_ : Cm ESU 1 f) (i),
        Per (Ederiv i f))
    (ederivs : ∀ {E : Type} [Period] [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ESU → E}
      (_ : Per f) (l : List (Fin 4)) (_ : Cm ESU l.length f),
        Per (Ederivs l f)) :
    Base.Periodic where
  memLp_cylVol := cyl_lp
  exists_bound := cyl_bdd
  measurable_ae := cyl_meas
  memLp_cell := cyl_lp_cell
  memLp_shift hp _ h s := (cyl_lp_cell hp h s).comp_measurePreserving (cyl_shift_mp s)
  memLp_compact := cyl_lp_compact
  integral_cell hp h s := by
    conv_lhs => rw [← cyl_comp hp]
    exact integral_mp (cyl_mp s) h.1
  integral_shift hp h s := by
    conv_lhs => rw [← cyl_comp hp]
    exact integral_mp ((cyl_mp s).comp (cyl_shift_mp s)) h.1
  ederiv := ederiv
  ederivs := ederivs
  shift hp s x := by
    simpa only [ESU.shift, add_right_comm x.1 _ s] using hp (ESU.shift s x)
  wrap hp x := congrFun (cyl_comp hp) x
  ae := cyl_ae
  mp_cylWrap := cyl_mp
  mp_shift_cell := cyl_shift_mp
  cylWrap_ae := Modes.Cell.fixed (w := cylWaves)

/-! ## Cylinder representative properties at every point

The construction averages near a *wrapped* point, with respect to the cell
measure. To recover bounds from a neighborhood of the original point, use
periodicity to shift a neighborhood of the wrapped point onto one of the
original point. This works even at seams.
-/

variable {I : Type} [PeterAPI]

section
variable [Fintype I] {u : CField I} {f : ESU → Arr I} {x : ESU}

private theorem cyl_dist (hf : CRep u f) {U} (hU : U ∈ 𝓝 x) {z b}
    (h : ∀ᵐ y ∂volESU, y ∈ U → dist (f y) z ≤ b) :
    dist (toFn u x) z ≤ b := by
  obtain ⟨n,hn⟩ := time_offset x.1
  let s := n • Period.len
  have ht : Tendsto (ESU.shift s) (𝓝 (cylWrap x)) (𝓝 x) := by
    have hx : ESU.shift s (cylWrap x) = x := Prod.ext hn rfl
    have hc : Continuous (ESU.shift s) :=
      (continuous_fst.add continuous_const).prodMk continuous_snd
    exact (congrArg 𝓝 hx) ▸ hc.continuousAt
  rw [← hf.coeff_eq]
  apply Modes.dist_fn_cf cylWaves hf.memLp (ht hU)
  have hle : cellVol s ≤ volESU := Measure.restrict_le_self
  exact ((cyl_shift_mp s).quasiMeasurePreserving.ae (ae_mono hle h)).mono
    fun y hy hy' => by rw [← hf.per.zshift n y]; exact hy hy'

private theorem cyl_local (hf : CRep u f) {U} (hU : U ∈ 𝓝 x) {g : ESU → Arr I}
    (h : ∀ᵐ y ∂volESU, y ∈ U → f y = g y) (hc : ContinuousAt g x) :
    toFn u x = g x := by
  apply eq_of_forall_dist_le
  intro ε hε
  apply cyl_dist hf (inter_mem hU (hc.preimage_mem_nhds (Metric.closedBall_mem_nhds _ hε)))
  exact h.mono fun y hy hy' => by rw [hy hy'.1]; exact hy'.2

private theorem cyl_at (hf : CRep u f) (hc : ContinuousAt f x) : toFn u x = f x :=
  cyl_local hf univ_mem (.of_forall fun _ _ => rfl) hc

private theorem cyl_eq (hf : CRep u f) (hc : Continuous f) : toFn u = f :=
  funext fun _ => cyl_at hf hc.continuousAt

private theorem cyl_rep_ae (hf : CRep u f) : toFn u =ᵐ[volESU] f := by
  apply cyl_ae ((toFn_per u).map₂ hf.per Eq)
  rw [← hf.coeff_eq]
  exact cylWaves.fn_cf_ae hf.memLp

end

/-! ## Main analysis results -/

private theorem smooth_cm (k) : Cm ESU ∞ (cmode k) :=
  (((cm_iff_contDiff line).mpr (mode_smooth k.1)).comp (cd_fst reg_line)).mul
    ((PeterAPI.psi_cm k.2).comp (cd_snd (sph.reg _ _)))

private theorem smooth_cw [Fintype I] (p : CIdx × I) : Cm ESU ∞ (cWave p) :=
  (smooth_cm p.1).smul cm_const

private theorem cyl_wave [Fintype I] (p : CIdx × I) : CRep (unit p) (cWave p) :=
  ⟨(cmode_per p.1).map (· • unit p.2), cylWaves.memLp_wave _, cylWaves.cf_wave _⟩

end

variable [PeterAPI] {I : Type}

theorem cAnalysis : Base.CAnalysis where
  cm_cmode := smooth_cm
  coeff_congr := cylWaves.cf_congr
  cm_cWave := smooth_cw
  wave := cyl_wave
  coeff_cWave p := cylWaves.cf_wave p
  toFn_unit p := cyl_eq (cyl_wave p) (smooth_cw p).continuous
  of_continuous hp hc := ⟨hp, cyl_lp hc, rfl⟩
  zero := ⟨Per.zero, MemLp.zero, map_zero _⟩
  to_fn hu := ⟨toFn_per _, (cylWaves.rep hu).1, (cylWaves.rep hu).2⟩
  coeff_toFn hu := (cylWaves.rep hu).2
  coeff_apply := cylWaves.cf_apply
  fits_coeff := cylWaves.fits_cf
  pair_coeff := cylWaves.pair_cf
  wnorm_coeff_sq := cylWaves.wnorm_cf_sq
  lpNorm_le_wnorm_coeff := cylWaves.lpNorm_le_wnorm_cf
  wnorm_coeff_le := cylWaves.wnorm_cf_le
  toFn_coeff_ae := cylWaves.fn_cf_ae
  toFn_coeff hp hc := cyl_eq ⟨hp, cyl_lp hc, rfl⟩ hc
  congr hf _ hp h := ⟨hp, hf.memLp.ae_eq h, (cylWaves.cf_congr h.symm).trans hf.coeff_eq⟩
  add hf _ _ hg := ⟨hf.per.add hg.per, hf.memLp.add hg.memLp, by
    rw [map_add, hf.coeff_eq, hg.coeff_eq]⟩
  neg hf := ⟨hf.per.neg, hf.memLp.neg, by rw [map_neg, hf.coeff_eq]⟩
  sub hf _ _ hg := ⟨hf.per.sub hg.per, hf.memLp.sub hg.memLp, by
    rw [map_sub, hf.coeff_eq, hg.coeff_eq]⟩
  smul hf c := ⟨hf.per.const_smul _, hf.memLp.const_smul c, by rw [map_smul, hf.coeff_eq]⟩
  fits hf := by rw [← hf.coeff_eq]; exact cylWaves.fits_cf hf.memLp
  pair_eq hf _ _ hg := by
    rw [← hf.coeff_eq, ← hg.coeff_eq]
    exact cylWaves.pair_cf hf.memLp hg.memLp
  ball_iff hf A := by rw [← hf.coeff_eq]; exact cylWaves.ball_cf_iff hf.memLp A
  ae_eq hf _ hg := (cyl_rep_ae hf).symm.trans (cyl_rep_ae hg)
  toFn_ae := cyl_rep_ae
  toFn_eq := cyl_eq
  toFn_at hf _ hc := cyl_at hf hc
  toFn_bound hf _ ho _ h _ hx := by
    rw [← dist_zero_right]
    exact cyl_dist hf (ho.mem_nhds hx) (by simpa only [dist_zero_right])
  toFn_local hf _ ho _ _ hx h hc := cyl_local hf (ho.mem_nhds hx) h hc

private theorem smooth_sw [Fintype I] (p : S3.Freq × I) : Cm S3 ∞ (sWave p) :=
  (PeterAPI.psi_cm p.1).smul cm_const

private theorem space_wave [Fintype I] (p : S3.Freq × I) : SRep (unit p) (sWave p) :=
  ⟨spaceWaves.memLp_wave _, spaceWaves.cf_wave _⟩

section
variable [Fintype I] {u : SField I} {f : S3 → Arr I}

private theorem space_at (hf : SRep u f) {x} (hc : ContinuousAt f x) : stoFn u x = f x := by
  rw [← hf.coeff_eq]
  exact spaceWaves.fn_cf_local hf.memLp univ_mem (.of_forall fun _ _ => rfl) hc

private theorem space_eq (hf : SRep u f) (hc : Continuous f) : stoFn u = f :=
  funext fun _ => space_at hf hc.continuousAt

private theorem space_rep_ae (hf : SRep u f) : stoFn u =ᵐ[area3] f := by
  rw [← hf.coeff_eq]
  exact spaceWaves.fn_cf_ae hf.memLp

end

theorem sAnalysis : Base.SAnalysis where
  memLp_area3 := space_lp
  scoeff_congr := spaceWaves.cf_congr
  cm_sWave := smooth_sw
  wave := space_wave
  scoeff_sWave p := spaceWaves.cf_wave p
  stoFn_unit p := space_eq (space_wave p) (smooth_sw p).continuous
  of_continuous hc := ⟨space_lp hc, rfl⟩
  zero := ⟨MemLp.zero, map_zero _⟩
  to_fn hu := ⟨(spaceWaves.rep hu).1, (spaceWaves.rep hu).2⟩
  scoeff_stoFn hu := (spaceWaves.rep hu).2
  scoeff_apply := spaceWaves.cf_apply
  fits_scoeff := spaceWaves.fits_cf
  pair_scoeff := spaceWaves.pair_cf
  wnorm_scoeff_sq := spaceWaves.wnorm_cf_sq
  lpNorm_le_wnorm_scoeff := spaceWaves.lpNorm_le_wnorm_cf
  wnorm_scoeff_le := spaceWaves.wnorm_cf_le
  stoFn_scoeff_ae := spaceWaves.fn_cf_ae
  stoFn_scoeff hc := space_eq ⟨space_lp hc, rfl⟩ hc
  congr hf _ h := ⟨hf.memLp.ae_eq h, (spaceWaves.cf_congr h.symm).trans hf.coeff_eq⟩
  add hf _ _ hg := ⟨hf.memLp.add hg.memLp, by
    rw [map_add, hf.coeff_eq, hg.coeff_eq]⟩
  neg hf := ⟨hf.memLp.neg, by rw [map_neg, hf.coeff_eq]⟩
  sub hf _ _ hg := ⟨hf.memLp.sub hg.memLp, by
    rw [map_sub, hf.coeff_eq, hg.coeff_eq]⟩
  smul hf c := ⟨hf.memLp.const_smul c, by rw [map_smul, hf.coeff_eq]⟩
  fits hf := by rw [← hf.coeff_eq]; exact spaceWaves.fits_cf hf.memLp
  pair_eq hf _ _ hg := by
    rw [← hf.coeff_eq, ← hg.coeff_eq]
    exact spaceWaves.pair_cf hf.memLp hg.memLp
  ball_iff hf A := by rw [← hf.coeff_eq]; exact spaceWaves.ball_cf_iff hf.memLp A
  ae_eq hf _ hg := (space_rep_ae hf).symm.trans (space_rep_ae hg)
  stoFn_ae := space_rep_ae
  stoFn_eq := space_eq
  stoFn_at hf _ hc := space_at hf hc
  stoFn_bound hf _ ho _ h _ hx := by
    rw [← dist_zero_right, ← hf.coeff_eq]
    exact spaceWaves.dist_fn_cf hf.memLp (ho.mem_nhds hx) (by simpa only [dist_zero_right])
  stoFn_local hf _ ho _ _ hx h hc := by
    rw [← hf.coeff_eq]
    exact spaceWaves.fn_cf_local hf.memLp (ho.mem_nhds hx) h hc

end Build

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM
