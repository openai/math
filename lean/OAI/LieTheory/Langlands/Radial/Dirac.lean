module

public import OAI.LieTheory.Langlands.Radial
public import OAI.LieTheory.Langlands.IBP
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import OAI.NumberTheory.Langlands.CompactLieBasic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Decomposition of Dirac via Cᵐ kernels

Test against a kernel on Lie algebra dilated by t, applied to a
left derivative of f. This class of tests is stable under t-derivative
(up to linear combinations). Hence a Taylor/IBP argument expresses
Dirac by

* tests evaluated at t = 1 and
* tests integrated against t^(m+d) from t = 0 to 1.

But tests of the latter form are also tests of the former form, by
the radial kernel formula.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ContDiff

namespace OAI.LieTheory.Langlands.Radial

open NumberTheory.Langlands

open LieAlg

variable {G : Type*} [Group G] [TopologicalSpace G] [IsMatrixLie G]
  (vol : Measure (LieAlg G)) [vol.IsAddHaarMeasure]

abbrev Test (G : Type*) [Group G] [TopologicalSpace G] [IsMatrixLie G] :=
  {f : G → ℂ // Smooth f}

variable (xs : List (LieAlg G)) (k : LieAlg G → ℝ) (f : Test G)

def J (t : ℝ) : ℂ := ∫ X, k X • leftItr xs f.val (exp (t • X)) ∂vol

def J' (t : ℝ) : ℂ := ∫ X, k X • leftD (leftItr xs f.val) (exp (t • X)) X ∂vol

variable {m : ℕ} {R : ℝ} {k}

lemma intJ (hk : Kernel m R k) (t : ℝ) :
    Integrable (fun X => k X • leftItr xs f.val (exp (t • X))) vol := by
  have h := (f.property.smooth_leftItr xs).continuous.comp (continuous_exp.comp
    ((continuous_const (y := t)).smul continuous_id))
  exact (hk.diff.continuous.smul h).integrable_of_hasCompactSupport hk.compact.smul_right

lemma derivJ (hk : Kernel m R k) (t : ℝ) :
    HasDerivAt (J vol xs k f) (J' vol xs k f t) t := by
  let A := fun (r : ℝ) (X : LieAlg G) => leftD (leftItr xs f.val) (exp (r • X)) X
  have hf := f.property.smooth_leftItr xs
  have hA : Continuous (Function.uncurry A) :=
    ((hf.leftD (m := ∞) (by simp)).continuous.comp
      (continuous_exp.comp (continuous_fst.smul continuous_snd))).clm_apply continuous_snd
  obtain ⟨B, hB, hBc⟩ := exists_compact_mem_nhds t
  obtain ⟨C, hC⟩ := (hB.prod hk.compact).exists_bound_of_continuousOn hA.continuousOn
  have hkd := hk.diff.continuous
  have hki : Integrable (fun X => ‖k X‖ * C) vol :=
    (hkd.integrable_of_hasCompactSupport hk.compact).norm.mul_const _
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F' := fun r X => k X • A r X) hBc
    (.of_forall fun r => (intJ vol xs f hk r).aestronglyMeasurable)
    (intJ vol xs f hk t) ?_ (.of_forall fun X r hr => ?_) hki
    (.of_forall fun X r _ => ?_)).2
  · exact (hkd.smul (hA.comp (continuous_const.prodMk continuous_id))).aestronglyMeasurable
  · rw [norm_smul]
    by_cases hx : k X = 0
    · simp [hx]
    exact mul_le_mul_of_nonneg_left (hC (r, X) ⟨hr, subset_tsupport _ hx⟩) (norm_nonneg _)
  · simpa only [one_mul] using! (hf.hasDerivAt_exp (by simp) X 1 r).const_smul (k X)

lemma continuous_J (hk : Kernel m R k) : Continuous (J vol xs k f) :=
  continuous_iff_continuousAt.mpr fun t => (derivJ vol xs f hk t).continuousAt

section basis

variable {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ (LieAlg G))

omit [IsMatrixLie G] [Fintype ι] in
lemma kmul (hk : Kernel m R k) (i : ι) :
    Kernel m R (fun X => k X * b.coord i X) :=
  ⟨hk.diff.mul (b.coord i).toContinuousLinearMap.contDiff, fun X h => by
    rw [hk.supp X h, zero_mul]⟩

lemma expand (hk : Kernel m R k) (t : ℝ) :
    J' vol xs k f t =
      ∑ i, J vol (b i :: xs) (fun X => k X * b.coord i X) f t := by
  unfold J' J
  rw [← integral_finsetSum _ (fun i _ => intJ vol (_ :: xs) f (kmul b hk i) t)]
  refine integral_congr_ae (.of_forall fun X => ?_)
  let L := leftD (leftItr xs f.val) (exp (t • X))
  change k X • L X = ∑ i, (k X * b.repr X i) • L (b i)
  simp_rw [mul_smul, ← Finset.smul_sum, ← map_smul, ← map_sum, b.sum_repr]
  exact map_smul L _ _

end basis

lemma continuous_J' (hk : Kernel m R k) : Continuous (J' vol xs k f) := by
  let b := Module.finBasis ℝ (LieAlg G)
  rw [funext (expand vol xs f b hk)]
  exact continuous_finsetSum _ fun i _ => continuous_J vol _ f (kmul b hk i)

/-- Generators: order-finite derivatives against Cᵐ kernels. -/
def gens (vol : Measure (LieAlg G)) (m : ℕ) (R : ℝ) : Set (Test G → ℂ) :=
  {ℓ | ∃ xs k, Kernel m R k ∧ ℓ = fun f => J vol xs k f 1}

def space (vol : Measure (LieAlg G)) (m : ℕ) (R : ℝ) :=
  Submodule.span ℝ (gens vol m R)

omit [vol.IsAddHaarMeasure] in
lemma J_mem (hk : Kernel m R k) : (fun f => J vol xs k f 1) ∈ space vol m R :=
  Submodule.subset_span ⟨xs, k, hk, rfl⟩

variable (k) in
def H (i : ℕ) : Test G → ℂ := fun f => ∫ t in (0 : ℝ)..1, t^i • J vol xs k f t

variable (k) in
def H' (i : ℕ) : Test G → ℂ := fun f => ∫ t in (0 : ℝ)..1, t^i • J' vol xs k f t

lemma ibp (hk : Kernel m R k) (i : ℕ) :
    (0 : ℝ)^i • (fun f => J vol xs k f 0) + (i : ℝ) • H vol xs k (i - 1) =
      (fun f => J vol xs k f 1) - H' vol xs k i := by
  funext g
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, H, H']
  have hu' : Continuous (fun t : ℝ => i * t ^ (i - 1)) := by fun_prop
  rw [intervalIntegral.integral_smul_deriv_eq_deriv_smul_of_hasDerivAt (u := fun t => t^i)
    (continuous_id'.pow i).continuousOn (continuous_J vol xs g hk).continuousOn
    (fun x _ => hasDerivAt_pow i x) (fun x _ => derivJ vol xs g hk x)
    (hu'.intervalIntegrable ..) ((continuous_J' vol xs g hk).intervalIntegrable ..),
    one_pow, one_smul]
  simp_rw [mul_smul, intervalIntegral.integral_smul]
  abel

def Step (vol : Measure (LieAlg G)) (m : ℕ) (R : ℝ) (i : ℕ) : Prop :=
  ∀ xs k, Kernel m R k → H vol xs k i ∈ space vol m R

lemma Step.deriv {i : ℕ} (ih : Step vol m R i) (hk : Kernel m R k) :
    H' vol xs k i ∈ space vol m R := by
  let b := Module.finBasis ℝ (LieAlg G)
  let k' := fun j X => k X * b.coord j X
  have he : H' vol xs k i = ∑ j, H vol (b j :: xs) (k' j) i := by
    funext g
    simp_rw [H', Finset.sum_apply, H, expand vol xs g b hk, Finset.smul_sum]
    exact intervalIntegral.integral_finsetSum fun j _ =>
      ((continuous_id'.pow i).smul
        (continuous_J vol (_ :: xs) g (kmul b hk j))).intervalIntegrable ..
  rw [he]
  exact Submodule.sum_mem _ fun j _ => ih _ _ (kmul b hk j)

lemma step (i : ℕ) (hi : i ≤ m + Module.finrank ℝ (LieAlg G)) :
    Step vol m R i := by
  induction hi using Nat.decreasingInduction with
  | self =>
    intro xs k hk
    have he : H vol xs k (m + Module.finrank ℝ (LieAlg G)) =
        fun f => J vol xs (radial m k) f 1 := by
      funext g
      rw [H, intervalIntegral.integral_of_le zero_le_one]
      unfold J
      simp_rw [one_smul]
      exact radial_formula vol hk ((g.property.smooth_leftItr xs).continuous.comp continuous_exp)
    rw [he]
    exact J_mem vol xs hk.radial
  | @of_succ i _ ih =>
    intro xs k hk
    have h := (space vol m R).sub_mem (J_mem vol xs hk) (ih.deriv vol xs hk)
    rw [← ibp vol xs hk, zero_pow i.succ_ne_zero, zero_smul, zero_add] at h
    exact (Submodule.smul_mem_iff _ (by positivity : (i.succ : ℝ) ≠ 0)).mp h

lemma dirac_mem (m : ℕ) (hR : 0 < R) :
    (fun f : Test G => f.val 1) ∈ space vol m R := by
  let b : ContDiffBump (0 : LieAlg G) := ⟨R / 2, R, by positivity, half_lt_self hR⟩
  have hk : Kernel m R (b.normed vol) := by
    refine ⟨?_, fun X hx => ?_⟩
    · simpa using b.contDiff_normed (μ := vol) (n := m)
    · by_contra h
      change X ∈ Function.support _ at h
      rw [b.support_normed_eq, Metric.mem_ball, dist_zero_right] at h
      exact lt_asymm h hx
  have h := (space vol m R).sub_mem (J_mem vol [] hk)
    ((step vol 0 (Nat.zero_le _)).deriv vol [] hk)
  rw [← ibp vol [] hk, pow_zero, one_smul, Nat.cast_zero, zero_smul, add_zero] at h
  simp only [J, zero_smul, exp_zero, leftItr_nil, integral_smul_const, b.integral_normed,
    one_smul] at h
  exact h

/-- Decomposition proved in exponential coordinates, additive Haar. -/
lemma decomp (m : ℕ) (hR : 0 < R) :
    ∃ (r : ℕ) (k : Fin r → LieAlg G → ℝ) (xs : Fin r → List (LieAlg G)),
      (∀ i, Kernel m R (k i)) ∧
      ∀ f : G → ℂ, Smooth f →
        f 1 = ∑ i, ∫ X, k i X • leftItr (xs i) f (exp X) ∂vol := by
  obtain ⟨r, a, g, he⟩ := Submodule.mem_span_set'.mp (dirac_mem vol m hR)
  choose xs k hk hk' using fun i => (g i).property

  refine ⟨r, fun i X => a i * k i X, xs, fun i => ?_, fun f hf => ?_⟩
  · refine ⟨contDiff_const.mul (hk i).diff, ?_⟩
    intro X hx
    simp only [(hk i).supp X hx, mul_zero]
  · simpa only [Finset.sum_apply, Pi.smul_apply, hk', J, one_smul, mul_smul, integral_smul]
      using congrFun he.symm ⟨f, hf⟩

end OAI.LieTheory.Langlands.Radial
