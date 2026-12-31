module

public import OAI.MathematicalPhysics.NewtonianGravity.FastNormed.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Wave functions and mixed states

* `Wave X`: complex L²; `mult`: multiplication operators; `sqLaw`: squared amplitude law
* `Ensemble`: states in purification form; measurement weights and probabilities.
  See `Observable` for the relation to density operators.
* `LP`: the purified Hilbert space, also letting us work with unnormalized vectors
-/

public section

noncomputable section

open MeasureTheory Filter
open scoped Topology ENNReal ComplexConjugate InnerProductSpace

namespace OAI.MathematicalPhysics.NewtonianGravity.Five

/-- The Hilbert space of (complex scalar) wave functions. -/
abbrev Wave (X : Type*) [MeasureSpace X] : Type _ := Lp (α := X) ℂ 2

/-!
## Optional instance cache for the wave-function Hilbert space

`open scoped OAI.MathematicalPhysics.NewtonianGravity.Five.FastWave` can be used to speed up elaboration; like the cache
in the common library for Euclidean spaces, it routes various instances through
common ancestors. With the usual assumption that we're working with canonical
structures, these instances are definitionally equal to the standard ones.
-/

namespace FastWave

@[expose] public section

variable (α : Type*) [MeasureSpace α]
local notation "X" => Wave α

scoped instance (priority := 1001) additive : AddCommGroup X := inferInstance
scoped instance (priority := 1001) : AddCommMonoid X := (additive α).toAddCommMonoid
scoped instance (priority := 1001) : Add X := (additive α).toAdd
scoped instance (priority := 1001) : Zero X := (additive α).toZero
scoped instance (priority := 1001) : Neg X := (additive α).toNeg
scoped instance (priority := 1001) : Sub X := (additive α).toSub

scoped instance (priority := 1001) uniform : UniformSpace X := inferInstance
scoped instance (priority := 1001) : TopologicalSpace X := (uniform α).toTopologicalSpace
scoped instance (priority := 1001) pseudo : PseudoMetricSpace X :=
  { (inferInstance : PseudoMetricSpace X) with
    toUniformSpace := inferInstance }
scoped instance (priority := 1001) : Dist X := (pseudo α).toDist
scoped instance (priority := 1001) : MetricSpace X :=
  { (inferInstance : MetricSpace X) with
    toPseudoMetricSpace := inferInstance }
scoped instance (priority := 1001) : Norm X := inferInstance
scoped instance (priority := 1001) normed : NormedAddCommGroup X :=
  { (inferInstance : NormedAddCommGroup X) with
    toAddCommGroup := inferInstance
    toMetricSpace := inferInstance
    toNorm := inferInstance }
scoped instance (priority := 1001) : SeminormedAddCommGroup X :=
  (normed α).toSeminormedAddCommGroup

scoped instance (priority := 1001) moduleC : Module ℂ X := inferInstance
scoped instance (priority := 1001) : SMul ℂ X := (moduleC α).toSMul
scoped instance (priority := 1001) : NormedSpace ℂ X :=
  { (inferInstance : NormedSpace ℂ X) with
    toModule := inferInstance }
scoped instance (priority := 1001) ipsC : InnerProductSpace ℂ X :=
  { (inferInstance : InnerProductSpace ℂ X) with
    toNormedSpace := inferInstance }
scoped instance (priority := 1001) : Inner ℂ X := (ipsC α).toInner

scoped instance (priority := 1001) moduleR : Module ℝ X := inferInstance
scoped instance (priority := 1001) : SMul ℝ X := (moduleR α).toSMul
scoped instance (priority := 1001) : NormedSpace ℝ X :=
  { (inferInstance : NormedSpace ℝ X) with
    toModule := inferInstance }
scoped instance (priority := 1001) ipsR : InnerProductSpace ℝ X :=
  { (inferInstance : InnerProductSpace ℝ X) with
    toNormedSpace := inferInstance }
scoped instance (priority := 1001) : Inner ℝ X := (ipsR α).toInner

scoped instance (priority := 1001) : CompleteSpace X := inferInstance
scoped instance (priority := 1001) : IsTopologicalAddGroup X := inferInstance
scoped instance (priority := 1001) : IsUniformAddGroup X := inferInstance
scoped instance (priority := 1001) : ContinuousAdd X := inferInstance
scoped instance (priority := 1001) : ContinuousSMul ℂ X := inferInstance
scoped instance (priority := 1001) : ContinuousSMul ℝ X := inferInstance
scoped instance (priority := 1001) : ContinuousConstSMul ℂ X := inferInstance
scoped instance (priority := 1001) : ContinuousConstSMul ℝ X := inferInstance

end
end FastWave

open scoped FastWave OAI.MathematicalPhysics.NewtonianGravity.FastNormed

/-! ## Multipliers -/

section

variable {X : Type*} [MeasureSpace X]

open Classical in
/-- Multiplication operator (returns zero if `f` isn't L∞). -/
def mult (f : X → ℂ) : Wave X →L[ℂ] Wave X :=
  if hf : MemLp f ∞ then
    (ContinuousLinearMap.mul ℂ ℂ).holderL volume ∞ 2 2 (hf.toLp f)
  else 0

variable {f g : X → ℂ}

theorem mult_ae (hf : MemLp f ∞) (v : Wave X) :
    mult f v =ᵐ[volume] fun x => f x * v x := by
  rw [mult, dite_eq_left hf]
  refine ((ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (r := 2) (hf.toLp f) v).trans ?_
  filter_upwards [hf.coeFn_toLp] with x hx
  change (hf.toLp f) x * v x = _
  rw [hx]

theorem norm_mult_apply_le (hf : MemLp f ∞) {C : ℝ} (h : ∀ᵐ x ∂volume, ‖f x‖ ≤ C)
    (v : Wave X) : ‖mult f v‖ ≤ C * ‖v‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [mult_ae hf v, h] with x hx hfx
  rw [hx, norm_mul]
  exact mul_le_mul_of_nonneg_right hfx (norm_nonneg _)

theorem norm_mult_le {C : ℝ} (hC : 0 ≤ C) (h : ∀ᵐ x ∂volume, ‖f x‖ ≤ C) :
    ‖mult f‖ ≤ C := by
  by_cases hf : MemLp f ∞
  · exact (mult f).opNorm_le_bound hC (norm_mult_apply_le hf h)
  · rw [mult, dite_eq_right hf, norm_zero]
    exact hC

@[simp] theorem mult_const (c : ℂ) (v : Wave X) :
    mult (fun _ => c) v = c • v :=
  Lp.ext ((mult_ae (memLp_top_const c) v).trans (Lp.coeFn_smul c v).symm)

theorem mult_add (hf : MemLp f ∞) (hg : MemLp g ∞) (v : Wave X) :
    mult (fun x => f x + g x) v = mult f v + mult g v := by
  apply Lp.ext
  change mult (f + g) v =ᵐ[volume] _
  filter_upwards [mult_ae (hf.add hg) v, Lp.coeFn_add (mult f v) (mult g v),
    mult_ae hf v, mult_ae hg v] with x h h' hf' hg'
  rw [h, h', Pi.add_apply, Pi.add_apply, hf', hg', add_mul]

theorem mult_sub (hf : MemLp f ∞) (hg : MemLp g ∞) (v : Wave X) :
    mult (fun x => f x - g x) v = mult f v - mult g v := by
  rw [eq_sub_iff_add_eq]
  change mult (f - g) v + _ = _
  rw [← mult_add (hf.sub hg) hg]
  simp

theorem mult_mul (hf : MemLp f ∞) (hg : MemLp g ∞) (v : Wave X) :
    mult (fun x => f x * g x) v = mult f (mult g v) := by
  apply Lp.ext
  change mult (f * g) v =ᵐ[volume] _
  filter_upwards [mult_ae (hf.mul hg) v, mult_ae hf (mult g v), mult_ae hg v] with x h hf' hg'
  rw [h, hf', hg', Pi.mul_apply, mul_assoc]

theorem Wave.inner_eq (u v : Wave X) :
    ⟪u, v⟫_ℂ = ∫ x, conj (u x) * v x := by
  rw [L2.inner_def]
  simp only [RCLike.inner_apply, mul_comm]

theorem inner_mult (hf : MemLp f ∞) (u v : Wave X) :
    ⟪u, mult f v⟫_ℂ = ∫ x, conj (u x) * (f x * v x) := by
  rw [Wave.inner_eq]
  apply integral_congr_ae
  filter_upwards [mult_ae hf v] with x hx using congrArg _ hx

theorem mult_inner (hf : MemLp f ∞) (u v : Wave X) :
    ⟪mult f u, v⟫_ℂ = ⟪u, mult (fun x => conj (f x)) v⟫_ℂ := by
  have hc : MemLp (fun x => conj (f x)) ∞ := hf.star
  rw [Wave.inner_eq, inner_mult hc u v]
  apply integral_congr_ae
  filter_upwards [mult_ae hf u] with x hx
  rw [hx, map_mul, mul_comm (conj (f x)), mul_assoc]

theorem Wave.measurable (v : Wave X) : Measurable (fun x => v x) :=
  (Lp.stronglyMeasurable v).measurable

theorem Wave.integrable_sq (v : Wave X) : Integrable (fun x => ‖v x‖ ^ 2) :=
  (Lp.memLp v).norm.integrable_sq

theorem Wave.norm_sq (v : Wave X) : ‖v‖ ^ 2 = ∫ x, ‖v x‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp only [real_inner_self_eq_norm_sq]

theorem Wave.norm_sq_of_ae (v : Wave X) (hf : v =ᵐ[volume] f) :
    ‖v‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 := by
  rw [v.norm_sq]
  apply integral_congr_ae
  filter_upwards [hf] with x hx
  rw [hx]

theorem Wave.lintegral_sq (v : Wave X) :
    (∫⁻ x, ENNReal.ofReal (‖v x‖ ^ 2)) = ENNReal.ofReal (‖v‖ ^ 2) := by
  rw [v.norm_sq]
  exact (ofReal_integral_eq_lintegral_ofReal v.integrable_sq
    (.of_forall fun x => sq_nonneg _)).symm

theorem norm_mult_sq (hf : MemLp f ∞) (v : Wave X) :
    ‖mult f v‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 * ‖v x‖ ^ 2 := by
  rw [Wave.norm_sq_of_ae _ (mult_ae hf v)]
  simp only [norm_mul, mul_pow]

variable {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]

/-- Dominated convergence in L², applicable to a chosen family of representatives `g`. -/
theorem Wave.tendsto_zero {v : ι → Wave X} (g : ι → X → ℂ)
    (hrep : ∀ᶠ i in l, v i =ᵐ[volume] g i)
    {B : X → ℝ} (hB : MemLp B 2)
    (hle : ∀ᶠ i in l, ∀ᵐ x ∂volume, ‖g i x‖ ≤ B x)
    (ht : ∀ᵐ x ∂volume, Tendsto (fun i => g i x) l (𝓝 0)) :
    Tendsto v l (𝓝 0) := by
  have h : Tendsto (fun i => ‖v i‖ ^ 2) l (𝓝 0) := by
    rw [← integral_zero X ℝ]
    refine (tendsto_integral_filter_of_dominated_convergence
      (F := fun i x => ‖g i x‖ ^ 2) _ ?_ ?_ hB.integrable_sq ?_).congr' ?_
    · exact hrep.mono fun i hi =>
        ((Lp.aestronglyMeasurable (v i)).congr hi).norm.pow 2
    · filter_upwards [hle] with i hi
      filter_upwards [hi] with x hx
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) hx 2
    · filter_upwards [ht] with x hx
      simpa only [norm_zero, sq, mul_zero] using hx.norm.pow 2
    · filter_upwards [hrep] with i hi using ((v i).norm_sq_of_ae hi).symm
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simpa only [Real.sqrt_zero, Real.sqrt_sq_eq_abs, abs_norm] using h.sqrt

theorem tendsto_mult (hf : MemLp f ∞) {g : ι → X → ℂ}
    (hg : ∀ᶠ i in l, MemLp (g i) ∞)
    {C : ℝ} (hle : ∀ᶠ i in l, ∀ᵐ x ∂volume, ‖g i x‖ ≤ C)
    (ht : ∀ᵐ x ∂volume, Tendsto (fun i => g i x) l (𝓝 (f x))) (v : Wave X) :
    Tendsto (fun i => mult (g i) v) l (𝓝 (mult f v)) := by
  rw [← tendsto_sub_nhds_zero_iff]
  refine Wave.tendsto_zero (fun i x => (g i x - f x) * v x) ?_
    (B := fun x => (C + ‖f x‖) * ‖v x‖) ?_ ?_ ?_
  · filter_upwards [hg] with i hi
    rw [← mult_sub hi hf]
    exact mult_ae (hi.sub hf) v
  · exact ((memLp_top_const C).add hf.norm).mul (Lp.memLp v).norm
  · filter_upwards [hle] with i hi
    filter_upwards [hi] with x hx
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right
      ((norm_sub_le _ _).trans (add_le_add_left hx _)) (norm_nonneg _)
  · filter_upwards [ht] with x hx
    simpa using (hx.sub_const (f x)).mul_const (v x)

/-! ## Squared amplitude measure -/

/-- Position law on `X` (or, e.g., phase law when `X` is phase space). -/
@[expose]
def sqLaw (v : Wave X) : Measure X :=
  volume.withDensity fun x => ENNReal.ofReal (‖v x‖ ^ 2)

theorem sqLaw_apply (v : Wave X) {s : Set X} (hs : MeasurableSet s) :
    sqLaw v s = ∫⁻ x in s, ENNReal.ofReal (‖v x‖ ^ 2) := withDensity_apply _ hs

theorem sqLaw_univ (v : Wave X) :
    sqLaw v Set.univ = ENNReal.ofReal (‖v‖ ^ 2) := by
  rw [sqLaw_apply v MeasurableSet.univ, setLIntegral_univ, v.lintegral_sq]

instance (v : Wave X) : IsFiniteMeasure (sqLaw v) where
  measure_univ_lt_top := by rw [sqLaw_univ]; exact ENNReal.ofReal_lt_top

theorem isProbabilityMeasure_sqLaw {v : Wave X} (hv : ‖v‖ = 1) :
    IsProbabilityMeasure (sqLaw v) :=
  ⟨by rw [sqLaw_univ, hv, one_pow, ENNReal.ofReal_one]⟩

theorem integral_sqLaw {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (v : Wave X) (f : X → Y) :
    ∫ x, f x ∂sqLaw v = ∫ x, (‖v x‖ ^ 2) • f x := by
  have hm := (v.measurable.norm.pow_const 2).ennreal_ofReal
  rw [sqLaw, integral_withDensity_eq_integral_toReal_smul hm
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (sq_nonneg _)]

theorem integral_sqLaw_eq_inner (hf : MemLp f ∞) (v : Wave X) :
    ∫ x, f x ∂sqLaw v = ⟪v, mult f v⟫_ℂ := by
  rw [integral_sqLaw, inner_mult hf]
  apply integral_congr_ae
  filter_upwards with x
  rw [Complex.real_smul, mul_comm (f x), ← mul_assoc, Complex.conj_mul', Complex.ofReal_pow]

theorem norm_mult_sq_eq_integral (hf : MemLp f ∞) (v : Wave X) :
    ‖mult f v‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂sqLaw v := by
  rw [integral_sqLaw, norm_mult_sq hf]
  simp only [smul_eq_mul, mul_comm]

/-! ## Sharp localization -/

variable {s t : Set X}

theorem memLp_indicator_one (hs : MeasurableSet s) : MemLp (s.indicator (1 : X → ℂ)) ∞ :=
  (memLp_top_const (1 : ℂ)).indicator hs

omit [MeasureSpace X] in
theorem norm_indicator_one_le (s : Set X) (x : X) : ‖s.indicator (1 : X → ℂ) x‖ ≤ 1 :=
  (norm_indicator_le_norm_self ..).trans norm_one.le

/-- Localization projector associated to a measurable set. -/
@[expose] def onSet (s : Set X) : Wave X →L[ℂ] Wave X := mult (s.indicator 1)

theorem onSet_ae (hs : MeasurableSet s) (u : Wave X) :
    onSet s u =ᵐ[volume] s.indicator (fun x => u x) := by
  simpa only [onSet, ← Set.indicator_mul_left, Pi.one_apply, one_mul] using
    mult_ae (memLp_indicator_one hs) u

theorem norm_onSet (s : Set X) : ‖onSet s‖ ≤ 1 :=
  norm_mult_le zero_le_one (.of_forall (norm_indicator_one_le s))

theorem norm_onSet_le (s : Set X) (u : Wave X) : ‖onSet s u‖ ≤ ‖u‖ :=
  ((onSet s).le_of_opNorm_le (norm_onSet s) u).trans_eq (one_mul _)

theorem norm_onSet_sq (hs : MeasurableSet s) (u : Wave X) :
    ‖onSet s u‖ ^ 2 = (sqLaw u).real s := by
  rw [onSet, norm_mult_sq_eq_integral (memLp_indicator_one hs), ← integral_indicator_one hs]
  simp only [← Complex.normSq_eq_norm_sq, map_indicator, Function.comp_def, Pi.one_def, map_one]

theorem onSet_compl (hs : MeasurableSet s) (u : Wave X) :
    onSet sᶜ u = u - onSet s u := by
  rw [onSet, onSet, Set.indicator_compl]
  change mult (fun x => 1 - s.indicator 1 x) u = _
  rw [mult_sub (memLp_top_const _) (memLp_indicator_one hs), mult_const, one_smul]

theorem onSet_inner (hs : MeasurableSet s) (u v : Wave X) :
    ⟪onSet s u, v⟫_ℂ = ⟪u, onSet s v⟫_ℂ := by
  rw [onSet, mult_inner (memLp_indicator_one hs)]
  simp only [map_indicator, Function.comp_def, Pi.one_def, map_one]

theorem onSet_inter (hs : MeasurableSet s) (ht : MeasurableSet t) (u : Wave X) :
    onSet s (onSet t u) = onSet (s ∩ t) u := by
  rw [onSet, onSet, onSet, ← mult_mul (memLp_indicator_one hs) (memLp_indicator_one ht)]
  simp only [← Set.indicator_mul_left, Pi.one_apply, one_mul, Set.indicator_indicator]

theorem onSet_mono (hs : MeasurableSet s) (ht : MeasurableSet t) (h : s ⊆ t) (u : Wave X) :
    onSet s (onSet t u) = onSet s u := by
  rw [onSet_inter hs ht, Set.inter_eq_self_of_subset_left h]

theorem onSet_add (hs : MeasurableSet s) (u : Wave X) :
    onSet s u + onSet sᶜ u = u := by
  rw [onSet_compl hs, add_sub_cancel]

theorem onSet_univ (u : Wave X) : onSet Set.univ u = u := by
  rw [onSet, Set.indicator_univ, Pi.one_def, mult_const, one_smul]

end

/-!
## Mixed states

We use the purification convention of §2: a general mixed state is
represented by a sequence of (subnormalized) vectors with sum of squared
norms one, i.e. a unit vector in the countable Hilbertian direct sum. The
density operator is the sum of the rank-one operators `|vₙ⟩⟨vₙ|`. Evolution to
a new ensemble is just termwise application of the unitary. Measurement
probabilities are sums over the ensemble. Pure states are included by using
a single unit vector (remaining entries zero).
We need not choose a diagonalizing representation.
-/

@[expose] public section

/-- Mixed state in purification form. -/
structure Ensemble (H : Type*) [Norm H] where
  vec : ℕ → H
  mass_one : HasSum (fun n => ‖vec n‖ ^ 2) 1

/-- (Possibly mixed) state on the space of wavefunctions. -/
abbrev State (X : Type*) [MeasureSpace X] := Ensemble (Wave X)

namespace Ensemble

@[ext] theorem ext {H : Type*} [Norm H] {ψ φ : Ensemble H}
    (h : ∀ n, ψ.vec n = φ.vec n) : ψ = φ := by
  cases ψ; cases φ; exact Ensemble.mk.injEq .. |>.mpr (funext h)

variable {H K : Type*} [NormedAddCommGroup H] [NormedAddCommGroup K]

/-- Pure states included as mixed states. -/
def pure (v : H) (hv : ‖v‖ = 1) : Ensemble H where
  vec n := if n = 0 then v else 0
  mass_one := by
    simpa [hv] using hasSum_single (f := fun n : ℕ => ‖if n = 0 then v else 0‖ ^ (2 : ℕ)) 0
      (fun n hn => by simp [hn])

theorem vec_pure (v : H) (hv : ‖v‖ = 1) (n : ℕ) :
    (pure v hv).vec n = if n = 0 then v else 0 := rfl

variable [NormedSpace ℂ H] [NormedSpace ℂ K]

/-- Applying an isometry (e.g. the Schrödinger evolution). -/
def map (ψ : Ensemble H) (L : H →ₗᵢ[ℂ] K) : Ensemble K where
  vec n := L (ψ.vec n)
  mass_one := by simpa only [L.norm_map] using ψ.mass_one

theorem vec_map (ψ : Ensemble H) (L : H →ₗᵢ[ℂ] K) (n : ℕ) :
    (ψ.map L).vec n = L (ψ.vec n) := rfl

theorem map_pure (v : H) (hv : ‖v‖ = 1) (L : H →ₗᵢ[ℂ] K) :
    (pure v hv).map L = pure (L v) (by rw [L.norm_map, hv]) := by
  ext n; rw [vec_map, vec_pure, vec_pure]
  split <;> simp

/-- Squared amplitude through an operator (e.g. a string of projections). -/
def weight (ψ : Ensemble H) (B : H →L[ℂ] K) : ℝ := ∑' n, ‖B (ψ.vec n)‖ ^ 2

theorem hasSum_weight (ψ : Ensemble H) (B : H →L[ℂ] K) :
    HasSum (fun n => ‖B (ψ.vec n)‖ ^ 2) (ψ.weight B) :=
  Summable.hasSum <| .of_nonneg_of_le (fun _ => sq_nonneg _)
    (fun _ => (pow_le_pow_left₀ (norm_nonneg _) (B.le_opNorm _) 2).trans_eq (mul_pow ..))
    (ψ.mass_one.summable.mul_left _)

theorem weight_pure (v : H) (hv : ‖v‖ = 1) (B : H →L[ℂ] K) :
    (pure v hv).weight B = ‖B v‖ ^ 2 := by
  simp [weight, vec_pure, apply_ite]

variable {X : Type*} [MeasureSpace X]

/-- Probability measure of a purified wave function. -/
def law (ψ : State X) : ProbabilityMeasure X :=
  ⟨Measure.sum (fun n => sqLaw (ψ.vec n)), ⟨by
    simp only [Measure.sum_apply _ MeasurableSet.univ, sqLaw_univ]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) ψ.mass_one.summable,
      ψ.mass_one.tsum_eq, ENNReal.ofReal_one]⟩⟩

theorem hasSum_integral (ψ : State X) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : X → E} (hf : Integrable f ψ.law) :
    HasSum (fun n => ∫ x, f x ∂sqLaw (ψ.vec n)) (∫ x, f x ∂ψ.law) :=
  hasSum_integral_measure hf

theorem hasSum_measure_real (ψ : State X) {s : Set X} (hs : MeasurableSet s) :
    HasSum (fun n => (sqLaw (ψ.vec n)).real s) ((ψ.law : Measure X).real s) := by
  simpa only [integral_indicator_one hs] using
    ψ.hasSum_integral (f := s.indicator (1 : X → ℝ)) ((integrable_const (1 : ℝ)).indicator hs)

theorem weight_onSet (ψ : State X) {s : Set X} (hs : MeasurableSet s) :
    ψ.weight (onSet s) = (ψ.law : Measure X).real s := by
  simp only [weight, norm_onSet_sq hs]
  exact (ψ.hasSum_measure_real hs).tsum_eq

theorem law_pure (v : Wave X) (hv : ‖v‖ = 1) :
    ((pure v hv).law : Measure X) = sqLaw v := by
  ext s hs
  have h := (pure v hv).weight_onSet hs
  rw [weight_pure, norm_onSet_sq hs] at h
  exact ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _) |>.mp h.symm

end Ensemble

/-! ## Purified Hilbert space

The countable direct sum and componentwise action, for working with
possibly unnormalized vectors.
-/

open scoped lp

/-- Hilbert space for purifications. -/
def LP (H : Type*) [NormedAddCommGroup H] : Type _ := ℓ²(ℕ, H)

variable {H G J : Type*} [NormedAddCommGroup H] [NormedAddCommGroup G]
  [NormedAddCommGroup J]

namespace LP

instance : NormedAddCommGroup (LP H) :=
  inferInstanceAs (NormedAddCommGroup ℓ²(ℕ, H))

instance [InnerProductSpace ℂ H] : InnerProductSpace ℂ (LP H) :=
  inferInstanceAs (InnerProductSpace ℂ ℓ²(ℕ, H))

instance [CompleteSpace H] : CompleteSpace (LP H) :=
  inferInstanceAs (CompleteSpace ℓ²(ℕ, H))

instance : CoeFun (LP H) (fun _ => ℕ → H) := ⟨Subtype.val⟩

@[ext] theorem ext {u v : LP H} (h : ∀ n, u n = v n) : u = v :=
  Subtype.ext (funext h)

end LP

def LP.of (v : ℕ → H) (hv : Summable fun n => ‖v n‖ ^ 2) : LP H :=
  ⟨v, memℓp_gen (by simpa using hv)⟩

theorem LP.hasSum_sq (v : LP H) : HasSum (fun n => ‖v n‖ ^ 2) (‖v‖ ^ 2) := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_ofNat] using! lp.hasSum_norm (by simp) v

/-- Regard an ensemble as a unit vector in the purified space. -/
def Ensemble.purify (ψ : Ensemble H) : LP H :=
  LP.of ψ.vec ψ.mass_one.summable

/-- Regard a unit vector in the purified space as an ensemble. -/
def LP.state (v : LP H) (hv : ‖v‖ = 1) : Ensemble H where
  vec := v
  mass_one := by simpa only [hv, one_pow] using v.hasSum_sq

theorem Ensemble.norm_purify (ψ : Ensemble H) : ‖ψ.purify‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow]
  exact ψ.purify.hasSum_sq.unique ψ.mass_one

variable [InnerProductSpace ℂ H] [InnerProductSpace ℂ G] [InnerProductSpace ℂ J]

/-- Abbreviation avoiding bundled-equivalence elaboration. -/
abbrev dag [CompleteSpace H] [CompleteSpace G] (T : H →L[ℂ] G) : G →L[ℂ] H :=
  T.adjoint

theorem norm_dag [CompleteSpace H] [CompleteSpace G] (T : H →L[ℂ] G) : ‖dag T‖ = ‖T‖ :=
  ContinuousLinearMap.adjoint.norm_map T

namespace LP

theorem hasSum_inner (u v : LP H) : HasSum (fun n => ⟪u n, v n⟫_ℂ) ⟪u, v⟫_ℂ :=
  lp.hasSum_inner u v

omit [InnerProductSpace ℂ H] [InnerProductSpace ℂ G] in
theorem norm_le (u : LP G) (v : LP H) {C : ℝ} (hC : 0 ≤ C) (h : ∀ n, ‖u n‖ ≤ C * ‖v n‖) :
    ‖u‖ ≤ C * ‖v‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow]
  refine hasSum_le ?_ u.hasSum_sq (v.hasSum_sq.mul_left _)
  intro n
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (h n) 2

/-- Lift an operator componentwise. -/
def lift (L : H →L[ℂ] G) : LP H →L[ℂ] LP G :=
  let h (v : LP H) (n : ℕ) : ‖L (v n)‖ ^ 2 ≤ ‖L‖ ^ 2 * ‖v n‖ ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (L.le_opNorm _) 2
  let f : LP H →ₗ[ℂ] LP G :=
    { toFun := fun v => LP.of (fun n => L (v n)) <|
        .of_nonneg_of_le (fun _ => sq_nonneg _) (h v) (v.hasSum_sq.summable.mul_left _)
      map_add' := fun _ _ => LP.ext fun _ => map_add L _ _
      map_smul' := fun _ _ => LP.ext fun _ => map_smul L _ _ }
  f.mkContinuous ‖L‖ fun v =>
    norm_le _ v (norm_nonneg _) fun _ => L.le_opNorm _

theorem norm_lift (L : H →L[ℂ] G) : ‖lift L‖ ≤ ‖L‖ :=
  (lift L).opNorm_le_bound (norm_nonneg _) fun v =>
    norm_le _ v (norm_nonneg _) fun _ => L.le_opNorm _

theorem norm_lift_apply_le (L : H →L[ℂ] G) (v : LP H) : ‖lift L v‖ ≤ ‖L‖ * ‖v‖ :=
  (lift L).le_of_opNorm_le (norm_lift L) v

theorem lift_apply (L : H →L[ℂ] G) (v : LP H) (n : ℕ) : lift L v n = L (v n) := rfl

theorem lift_comp (A : G →L[ℂ] J) (B : H →L[ℂ] G) (v : LP H) :
    lift (A ∘L B) v = lift A (lift B v) := rfl

theorem lift_add (A B : H →L[ℂ] G) (v : LP H) :
    lift (A + B) v = lift A v + lift B v := rfl

theorem lift_sub (A B : H →L[ℂ] G) (v : LP H) :
    lift (A - B) v = lift A v - lift B v := rfl

theorem lift_adjoint [CompleteSpace H] [CompleteSpace G] (L : H →L[ℂ] G) :
    lift L.adjoint = (lift L).adjoint := by
  refine ContinuousLinearMap.ext fun y => ext_inner_right ℂ fun x => ?_
  rw [ContinuousLinearMap.adjoint_inner_left]
  refine (hasSum_inner ..).unique ((hasSum_inner ..).congr_fun fun n => ?_)
  exact L.adjoint_inner_left _ _

/-- Lift an isometry. -/
def iso (L : H →ₗᵢ[ℂ] G) : LP H →ₗᵢ[ℂ] LP G where
  toLinearMap := (lift L.toContinuousLinearMap).toLinearMap
  norm_map' v := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
    exact (hasSum_sq _).unique (v.hasSum_sq.congr_fun fun n => congrArg (· ^ 2) (L.norm_map _))

theorem iso_eq (L : H →ₗᵢ[ℂ] G) (v : LP H) :
    iso L v = lift L.toContinuousLinearMap v := rfl

end LP

open LP

theorem Ensemble.purify_map (ψ : Ensemble H) (L : H →ₗᵢ[ℂ] G) :
    (ψ.map L).purify = iso L ψ.purify := rfl

theorem Ensemble.weight_eq (ψ : Ensemble H) (L : H →L[ℂ] G) :
    ψ.weight L = ‖lift L ψ.purify‖ ^ 2 :=
  (ψ.hasSum_weight L).unique (hasSum_sq (lift L ψ.purify))

theorem Ensemble.integral_eq_inner {X : Type*} [MeasureSpace X]
    (ψ : State X) {f : X → ℂ} (hf : Measurable f)
    {B : ℝ} (hb : ∀ x, ‖f x‖ ≤ B) :
    ∫ x, f x ∂ψ.law = ⟪ψ.purify, lift (mult f) ψ.purify⟫_ℂ := by
  have hi : Integrable f ψ.law :=
    Integrable.of_bound hf.aestronglyMeasurable B (.of_forall hb)
  have hm := memLp_top_of_bound (hf.aestronglyMeasurable (μ := volume)) B (.of_forall hb)
  exact (ψ.hasSum_integral hi).unique
    ((hasSum_inner ..).congr_fun fun _ => integral_sqLaw_eq_inner hm _)

end
end OAI.MathematicalPhysics.NewtonianGravity.Five
