module

public import OAI.MathematicalPhysics.NavierStokes.LerayHopf.Common
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import OAI.Analysis.VectorCalculus.Solenoidal
import Mathlib.MeasureTheory.Function.Holder

/-!
# Spatial forms and relative energy

We realize the convection trilinear form on H⁰ × H⁰ × H³ via L² and L∞.
Besides giving the weak pairing and continuity, this enables two key moves:

* skew-symmetry on H³: exact integration by parts against compact tests,
  then continuity;
* estimating the same form with two L² factors (one first derivative)
  and one undifferentiated L∞ factor — crucially not a derivative in L∞
  for the relative-energy bound.

The diffusion pairing is immediate from Sobolev inner product formulas
with the Fourier multiplier Laplacian.

We also derive the energy identity for strong trajectories (allowing piecewise
variation in strength of the convection), and give basic integrability and
restart facts for weak solutions.
-/

open OAI.Analysis.Fourier.WeightedSobolev OAI.Analysis.HeatKernel OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
open _root_.MeasureTheory Filter
open scoped RealInnerProductSpace Topology

namespace LerayHopf
open scoped FastVector FastLp FastSob

/-! ## Convection -/

abbrev L2 : Type := Leb 2 R3
abbrev Linf : Type := Leb ⊤ R3

abbrev field : H0 →L[ℝ] L2 := HartleySpace.toL2

def component (i : Fin 3) : R3 →L[ℝ] R3 →L[ℝ] R3 :=
  (ContinuousLinearMap.lsmul ℝ ℝ).comp (EuclideanSpace.proj i)

/-- Multiplying by the i-th component bᵢ, L² × L∞ → L². -/
def flux (i : Fin 3) : H0 →L[ℝ] Linf →L[ℝ] L2 :=
  ((component i).holderL volume 2 ⊤ 2).comp field

def dSup (i : Fin 3) : H3 →L[ℝ] Linf :=
  (HartleySpace.toLp ⊤).comp (HartleySpace.partialDeriv (.polynomial 2) i)

def transport : H0 →L[ℝ] H3 →L[ℝ] L2 :=
  ∑ i, (flux i).bilinearComp (ContinuousLinearMap.id ..) (dSup i)

/-- The trilinear convection form ∫ a · ((b · ∇) c). -/
def T (a b : H0) (c : H3) : ℝ :=
  ⟪field a, transport b c⟫

lemma T_cont {X : Type} [TopologicalSpace X] {a b : X → H0} {c : X → H3}
    (ha : Continuous a) (hb : Continuous b) (hc : Continuous c) :
    Continuous (fun x => T (a x) (b x) (c x)) :=
  (field.continuous.comp ha).inner ((transport.continuous.comp hb).clm_apply hc)

lemma flux_pair (a b : H0) (i : Fin 3) {c : Linf} {f : R3 → R3}
    (hc : c =ᵐ[volume] f) :
    (⟪field a, flux i b c⟫ = ∫ x, b x i * ⟪a x, f x⟫) ∧
    Integrable (fun x => b x i * ⟪a x, f x⟫) := by
  have hp : flux i b c =ᵐ[volume] fun x => field b x i • c x :=
    (component i).coeFn_holder (field b) c
  have h : (fun x => ⟪field a x, flux i b c x⟫) =ᵐ[volume] fun x => b x i * ⟪a x, f x⟫ := by
    filter_upwards [hp, HartleySpace.toL2_ae a, HartleySpace.toL2_ae b, hc] with x hp ha hb hc
    rw [hp, real_inner_smul_right, ha, hb, hc]
  exact ⟨(L2.inner_def ..).trans (integral_congr_ae h), (L2.integrable_inner ..).congr h⟩

lemma smooth (a : H3) : ContDiff ℝ 1 a :=
  HartleySpace.contDiff (k := 1) (by decide) _

lemma dSup_ae (i : Fin 3) (c : H3) :
    dSup i c =ᵐ[volume] partialDeriv i c :=
  (HartleySpace.toLp_ae (by decide) le_top (HartleySpace.partialDeriv (.polynomial 2) i c)).trans
    (.of_forall (HartleySpace.partialDeriv_apply le_rfl _ (smooth _)))

lemma T_sum (a b : H0) (c : H3) :
    T a b c = ∑ i, ∫ x, b x i * ⟪a x, partialDeriv i c x⟫ := by
  unfold T transport
  rw [sum_apply, sum_apply, inner_sum]
  exact Finset.sum_congr rfl fun i _ => (flux_pair a b i (dSup_ae i c)).1

/-- Classical interpretation when all three fields are H³. -/
lemma T_eq (a b c : H3) :
    T (toH0 a) (toH0 b) c = ∫ x, dot (advect b c x) (a x) := by
  rw [T_sum, ← integral_finsetSum _ (fun i _ => (flux_pair _ _ i (dSup_ae i c)).2),
    toH0_coe, toH0_coe]
  refine integral_congr_ae (.of_forall fun x => ?_)
  dsimp only
  rw [dot_eq_inner, real_inner_comm, advect, inner_sum]
  exact Finset.sum_congr rfl fun _ _ => (real_inner_smul_right ..).symm

lemma T_skew (a : H3) {b : H3} (hb : Solenoidal b) (c : H3) :
    T (toH0 a) (toH0 b) c = -T (toH0 c) (toH0 b) a := by
  refine (HartleySpace.dense_compact 3).denseRange_val.induction_on a
    (isClosed_eq (T_cont toH0.continuous continuous_const continuous_const)
      (T_cont continuous_const continuous_const continuous_id).neg) ?_
  rintro ⟨a, -, h⟩
  have hd := (solenoidal_iff_coordDivergence (smooth b)).mp hb
  rw [T_eq, T_eq, ← integral_dot_advect (smooth _) h (smooth _) (smooth _) (congrFun hd)]
  exact integral_congr_ae (.of_forall fun _ => dot_comm ..)

lemma T_zero (a : H3) {b : H3} (hb : Solenoidal b) :
    T (toH0 a) (toH0 b) a = 0 :=
  eq_zero_of_neg_eq (T_skew a hb a).symm

lemma matDiv_pair (v a : H3) :
    ⟪toH0 a, HartleySpace.matrixDivergence (.polynomial 0)
      (HartleySpace.outer v v)⟫ = -T (toH0 v) (toH0 v) a := by
  refine (HartleySpace.dense_compact 3).denseRange_val.induction_on a
    (isClosed_eq (toH0.continuous.inner continuous_const)
      (T_cont continuous_const continuous_const continuous_id).neg) ?_
  rintro ⟨a, -, h⟩
  have hmat := funext (HartleySpace.matrixDivergence_apply (v := .polynomial 0)
    (Weight.polynomial_mono (by decide : 1 ≤ 3))
    (HartleySpace.contDiff (k := 1) (by decide) (HartleySpace.outer v v)))
  rw [inner_eq_integral, toH0_coe, hmat, funext (HartleySpace.outer_apply (by decide) v v), T_eq,
    ← integral_dot_matrixDivergence_outer (smooth _) h (smooth _) (smooth _)]
  exact integral_congr_ae (.of_forall fun _ => (dot_eq_inner ..).symm)

/-! ## Weak pairing and energy -/

abbrev lap0 : H3 →L[ℝ] H0 := HartleySpace.coordLaplacian (.polynomial 0)

lemma diffuse (u v : H3) :
    ⟪toH0 u, lap0 v⟫ = ⟪toH0 u, toH0 v⟫ - ⟪toH1 u, toH1 v⟫ := by
  rw [eq_sub_iff_add_eq, ← eq_sub_iff_add_eq', ← inner_sub_right]
  exact (HartleySpace.inner_shift (v := .polynomial 0)
    (Weight.polynomial_mono (by decide : 2 ≤ 3)) u v).symm

lemma dissipation (u : H3) :
    ⟪toH0 u, lap0 u⟫ = -gradSq (toH1 u) := by
  rw [diffuse, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
    norm_H1_sq, toH0_toH1, sub_add_cancel_left]

lemma weak (ν c : ℝ) (u : H0) (a : H3) :
    weakRhs ν c u a = ν * ⟪u, lap0 a⟫ + c * T u u a := by
  rw [T_sum]
  rfl

public lemma rhs_weak (ν c : ℝ) (v : H3) {a : H3} (ha : Solenoidal a) :
    ⟪rhs ν c v, toH0 a⟫ = weakRhs ν c (toH0 v) a := by
  have hf : HartleySpace.leray (toH0 a) = toH0 a := by
    rw [← HartleySpace.solenoidal_iff, toH0_coe]
    exact ha
  have sym : ⟪toH0 v, lap0 a⟫ = ⟪toH0 a, lap0 v⟫ := by
    rw [diffuse, diffuse, real_inner_comm, real_inner_comm (toH1 v)]
  rw [real_inner_comm, rhs, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
    ← HartleySpace.inner_leray, hf, matDiv_pair, mul_neg, sub_neg_eq_add, weak, sym]

public lemma rhs_self (ν c : ℝ) {v : H3} (hv : Solenoidal v) :
    ⟪rhs ν c v, toH0 v⟫ = -(ν * gradSq (toH1 v)) := by
  rw [rhs_weak ν c v hv, weak, T_zero v hv, dissipation, mul_zero, add_zero, mul_neg]

public lemma weak_cont (ν c : ℝ) : Continuous (Function.uncurry (weakRhs ν c)) := by
  unfold Function.uncurry
  simp only [weak]
  exact (continuous_const.mul
    (continuous_fst.inner (lap0.continuous.comp continuous_snd))).add
    (continuous_const.mul (T_cont continuous_fst continuous_fst continuous_snd))

lemma T_sub (u v : H0) (a b : H3) :
    T u v (a - b) = T u v a - T u v b := by
  unfold T
  rw [map_sub, inner_sub_right]

public lemma weak_sub (ν c : ℝ) (u : H0) (a b : H3) :
    weakRhs ν c u (a - b) = weakRhs ν c u a - weakRhs ν c u b := by
  rw [weak, weak, weak, T_sub, map_sub, inner_sub_right, mul_sub, mul_sub,
    sub_add_sub_comm]

lemma pair_size {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] (c : ℝ)
    {x y : F} {M K r : ℝ} (hx : ‖x‖ ≤ M) (hy : ‖y‖ ≤ K * r) :
    |c * ⟪x, y⟫| ≤ |c| * (M * K) * r := by
  rw [mul_assoc, mul_assoc, abs_mul]
  exact mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm x y).trans
    (mul_le_mul hx hy (norm_nonneg y) ((norm_nonneg x).trans hx))) (abs_nonneg _)

public lemma weak_bound (ν c M : ℝ) :
    ∃ K > 0, ∀ u, ‖u‖ ≤ M → ∀ a, |weakRhs ν c u a| ≤ K * ‖a‖ := by
  refine ⟨(|ν| * (|M| * ‖lap0‖) + |c| * (|M| * (‖transport‖ * |M|))) + 1,
    by positivity, fun u hu a => ?_⟩
  rw [weak, add_mul, add_mul, one_mul]
  have h := hu.trans (le_abs_self M)
  apply (abs_add_le ..).trans
  exact le_add_of_le_of_nonneg (add_le_add (pair_size ν h (lap0.le_opNorm a))
    (pair_size c ((toL2_norm u).le.trans h)
      (transport.le_of_opNorm₂_le_of_le le_rfl h le_rfl))) (norm_nonneg _)

/-! ## Cross testing -/

lemma T_split (a b : H0) (c : H3) :
    T a a c - T b b c = T (a - b) a c + T b (a - b) c := by
  unfold T
  rw [map_sub, map_sub, sub_apply, inner_sub_left, inner_sub_right,
    sub_add_sub_cancel]

/-- Test the equation for u − v against u − v. The transport of u − v
drops out; the only convection left costs no derivatives on v. -/
lemma weak_diff (ν : ℝ) {u : H3} (hu : Solenoidal u) (v : H3) :
    weakRhs ν 1 (toH0 u) (u - v) - weakRhs ν 1 (toH0 v) (u - v) =
      -(ν * gradSq (toH1 (u - v))) + T (toH0 v) (toH0 (u - v)) (u - v) := by
  rw [weak, weak, one_mul, one_mul, add_sub_add_comm, T_split,
    ← mul_sub, ← inner_sub_left, ← map_sub,
    dissipation, mul_neg, T_zero _ hu, zero_add]

-- Fold back to the cross pairing actually needed when adding to the energy inequality.
lemma cross_eq (ν : ℝ) {u v : H3} (hu : Solenoidal u) (hv : Solenoidal v) :
    ⟪toH0 v - toH0 u, rhs ν 1 v⟫ - weakRhs ν 1 (toH0 u) v =
      ν * gradSq (toH1 u) - ν * gradSq (toH1 (u - v)) +
        T (toH0 v) (toH0 (u - v)) (u - v) := by
  have sub := weak_sub ν 1 (toH0 u) u v
  rw [← rhs_weak ν 1 u hu, rhs_self ν 1 hu] at sub
  rw [real_inner_comm, ← neg_sub (toH0 u), inner_neg_right, ← map_sub,
    rhs_weak ν 1 v (solenoidal_sub hu hv)]
  linear_combination weak_diff ν hu v - sub

abbrev part (i : Fin 3) : H1 →L[ℝ] H0 := HartleySpace.partialDeriv (.polynomial 0) i

lemma part_size (i : Fin 3) (w : H1) :
    ‖part i w‖ ≤ gradNorm w :=
  Real.le_sqrt_of_sq_le (Finset.single_le_sum (f := fun j => ‖part j w‖ ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i))

lemma flux_flip (v : H3) (b : H0) (w : H3) (i : Fin 3) :
    ∫ x, b x i * ⟪toH0 v x, partialDeriv i w x⟫ =
      ⟪field (part i (toH1 w)), flux i b (toSup v)⟫ := by
  refine Eq.trans ?_ ((flux_pair _ _ i (HartleySpace.toLp_ae (by decide) le_top v)).1.symm)
  have h : ContDiff ℝ 1 (toH1 w) := (toH1_coe w).symm ▸ smooth w
  have he : (part i (toH1 w) : R3 → R3) = partialDeriv i (toH1 w) :=
    funext (HartleySpace.partialDeriv_apply le_rfl i h)
  rw [he, toH1_coe, toH0_coe]
  exact integral_congr_ae (.of_forall fun x => congrArg _ (real_inner_comm ..))

def cost := ∑ i, ‖flux i‖

/-- Here use v, not ∇w, as the L∞ factor. -/
lemma T_estimate (v : H3) (b : H0) (w : H3) :
    T (toH0 v) b w ≤ gradNorm (toH1 w) * (cost * ‖b‖ * ‖toSup v‖) := by
  rw [cost, T_sum, Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [flux_flip]
  exact (real_inner_le_norm ..).trans
    (mul_le_mul ((toL2_norm _).le.trans (part_size i (toH1 w)))
      ((flux i).le_opNorm₂ b (toSup v)) (norm_nonneg _) (gradNorm_nonneg _))

lemma absorb {ν D g r s C T : ℝ} (hν : 0 < ν) (hT : T ≤ g * (C * r * s)) :
    2 * (ν * D - ν * g ^ 2 + T) ≤
      2 * ν * D - ν * g ^ 2 + (C ^ 2 / ν + 1) * s ^ 2 * r ^ 2 := by
  apply (mul_le_mul_iff_right₀ hν).mp
  have e : ν * (C ^ 2 / ν) = C ^ 2 := mul_div_cancel₀ _ hν.ne'
  linear_combination 2 * ν * hT + (sq_nonneg (ν * g - C * r * s)) +
    ν * (sq_nonneg (s * r)) - r ^ 2 * s ^ 2 * e

public theorem rhs_cross {ν : ℝ} (hν : 0 < ν) :
    ∃ K > 0, ∀ {u : H1} {v : H3}, Solenoidal u → Solenoidal v →
    2 * (⟪toH0 v - toH0 u, rhs ν 1 v⟫ - weakRhs ν 1 (toH0 u) v)
      ≤ 2 * ν * gradSq u - ν * gradSq (u - toH1 v)
        + K * ‖toSup v‖ ^ 2 * ‖toH0 u - toH0 v‖ ^ 2 := by
  refine ⟨cost ^ 2 / ν + 1, by positivity, ?_⟩
  intro u v hu hv
  -- Reduce to u of class H³, by continuity.
  obtain ⟨un, hs, ht⟩ := approx_H3 (by decide) hu
  have hl := toH0.continuous.tendsto u |>.comp ht
  have hw := ((weak_cont ν 1).tendsto (toH0 u, v)).comp (hl.prodMk_nhds tendsto_const_nhds)
  have hg := continuous_gradSq
  have hg₁ := hg.continuousAt.tendsto.comp ht
  have hg₂ := hg.continuousAt.tendsto.comp (ht.sub (tendsto_const_nhds (x := toH1 v)))
  refine le_of_tendsto_of_tendsto'
    (tendsto_const_nhds.mul (((tendsto_const_nhds.sub hl).inner tendsto_const_nhds).sub hw))
    (((tendsto_const_nhds.mul hg₁).sub (tendsto_const_nhds.mul hg₂)).add
      (tendsto_const_nhds.mul ((hl.sub tendsto_const_nhds).norm.pow 2)))
    (fun n => ?_)
  simp only [Function.comp_apply, Function.uncurry, toH0_toH1]
  rw [cross_eq ν (hs n) hv, ← map_sub toH1, ← gradNorm_sq (toH1 (un n - v)), ← map_sub toH0]
  exact absorb hν (T_estimate _ _ _)

public section

open Set
open scoped Topology

/-! ## Energy -/

lemma energy_eq {ν s t : ℝ} {u : ℝ → H3}
    (ht : s ≤ t) (c : ContinuousOn u (Icc s t))
    (step : ∀ r ∈ Ioo s t, Solenoidal (u r) ∧ ∃ a,
      HasDerivWithinAt (fun x => toH0 (u x)) (rhs ν a (u r)) (Ioi r) r) :
    ‖toH0 (u t)‖ ^ 2 + 2 * ν * (∫ r in s..t, gradSq (toH1 (u r))) =
      ‖toH0 (u s)‖ ^ 2 := by
  have d : ContinuousOn (fun r => gradSq (toH1 (u r))) (Icc s t) :=
    (continuous_gradSq.comp toH1.continuous).comp_continuousOn c
  rw [← sub_neg_eq_add, sub_eq_iff_eq_add, ← sub_eq_iff_eq_add', ← neg_mul,
    ← intervalIntegral.integral_const_mul]
  refine (intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le_real ht
    ((toH0.continuous.comp_continuousOn c).norm.pow 2) (fun r hr => ?_)
    (continuousOn_const.mul d).integrableOn_Icc).symm
  obtain ⟨sol, a, hd⟩ := step r hr
  rw [Pi.mul_apply, neg_mul, mul_assoc, ← mul_neg, ← rhs_self ν a sol, real_inner_comm]
  exact hd.norm_sq

theorem kinetic_bound
    {ν : ℝ} (hν : 0 < ν) {f : H3} (hf : Solenoidal f)
    {t : ℝ} (ht : 0 ≤ t) (hl : t < SobolevSolution.lifespan ν 1 f) :
    ‖(SobolevSolution.solution ν 1 f t).toL2‖ ≤ ‖f.toL2‖ := by
  have l := lwp hν 1
  have bal := energy_eq ht (l.continuous hl) (fun r hr =>
    ⟨l.solenoidal hf hr.1.le ((EReal.coe_le_coe hr.2.le).trans_lt hl),
      1, sol_right hν hl ⟨hr.1.le, hr.2⟩⟩)
  rw [l.solution_zero] at bal
  rw [physical, physical]
  exact kinetic_le hν ht (fun _ => gradSq_nonneg _) bal.le

/-! ## Restarts -/

variable {ν : ℝ} {f : H0} {u : ℝ → H0}

namespace EnergySolution

lemma int_wave (hu : EnergySolution ν f u) {T : ℝ} (hT : 0 ≤ T)
    {φ : ℝ → H3} (hφ : ContinuousOn φ (Icc 0 T)) :
    IntervalIntegrable (fun t => weakRhs ν 1 (u t) (φ t)) volume 0 T := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
  obtain ⟨K, -, hk⟩ := weak_bound ν 1 ‖f‖
  apply Integrable.mono' ((hφ.integrableOn_Icc.mono_set Ioc_subset_Icc_self).norm.const_mul K)
  · have hm := hu.meas.mono_set (s := Ioc 0 T) (fun _ ht => ht.1.le)
    have hp := (hφ.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc (μ := volume)
    have h := (weak_cont ν 1).comp_aestronglyMeasurable (hm.prodMk hp)
    exact h
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_eq_abs]
    exact hk _ (hu.bound t ht.1.le) _

lemma int_weak (hu : EnergySolution ν f u) {T : ℝ} (hT : 0 ≤ T) (φ : H3) :
    IntervalIntegrable (fun t => weakRhs ν 1 (u t) φ) volume 0 T :=
  hu.int_wave hT continuousOn_const

end EnergySolution

namespace IsSolution

lemma restart (hu : IsSolution ν f u) {s} (hr : CanRestart ν u s) :
    IsSolution ν (u s) (fun t => u (s + t)) := by
  have hs := hr.1
  have pos {t : ℝ} (ht : 0 ≤ t) : 0 ≤ s + t := add_nonneg hs ht
  have ae {P : ℝ → Prop} (h : ∀ᵐ t ∂(volume.restrict (Ioi 0)), P t) :
      ∀ᵐ t ∂(volume.restrict (Ioi 0)), P (s + t) := by
    rw [ae_restrict_iff' measurableSet_Ioi] at *
    exact ((measurePreserving_add_left volume s).quasiMeasurePreserving.ae h).mono
      (fun _ ht hpos => ht (add_pos_of_nonneg_of_pos hs hpos))
  have rest {r : ℝ} (nr : 0 ≤ r) (h : CanRestart ν u (s + r)) :
      CanRestart ν (fun t => u (s + t)) r := by
    refine ⟨nr, fun t ht => ?_⟩
    rw [intervalIntegral.integral_comp_add_left (fun t => diss (u t))]
    exact h.2 _ (by gcongr)
  refine ⟨⟨hu.pos, by rw [add_zero], fun _ ht => hu.sol _ (pos ht),
    fun g => ?_, ae hu.lifted, fun t ht => ?_, rest le_rfl (by rwa [add_zero]),
    fun φ sm cp sol t ht => ?_⟩, ?_⟩
  · exact (hu.weak g).comp (f := fun t => s + t) (by fun_prop) (fun _ => pos)
  · have hi := (hu.int_diss _ hs).symm.trans (hu.int_diss _ (pos ht))
    simpa only [sub_self, add_sub_cancel_left] using hi.comp_add_left s
  · rw [intervalIntegral.integral_comp_add_left (fun t => weakRhs ν 1 (u t) φ), add_zero,
      ← intervalIntegral.integral_interval_sub_left (hu.int_weak (pos ht) φ) (hu.int_weak hs φ),
      ← hu.pde φ sm cp sol _ (pos ht), ← hu.pde φ sm cp sol _ hs, sub_sub_sub_cancel_right]
  · filter_upwards [ae hu.ae_restart, ae_restrict_mem measurableSet_Ioi]
      with r rr nr using rest (le_of_lt nr) rr

lemma restart_in (hu : IsSolution ν f u) {a b : ℝ} (ha : 0 ≤ a) (h : a < b) :
    ∃ s ∈ Ioc a b, CanRestart ν u s := by
  have : NeZero (volume.restrict (Ioc a b)) := ⟨by
    rw [Ne, Measure.restrict_eq_zero, Real.volume_Ioc]
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr h)).ne'⟩
  have hr := (ae_restrict_iff' measurableSet_Ioi).mp hu.ae_restart
  apply Eventually.exists (f := ae (volume.restrict (Ioc a b)))
  filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hr] with s hs hs'
  exact ⟨hs, hs' (ha.trans_lt hs.1)⟩

end IsSolution

end

end LerayHopf

end

end OAI.MathematicalPhysics.NavierStokes
