module

public import OAI.NumberTheory.Langlands.FundamentalCurve.FrameBridge.Input
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DeviationAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DeviationPeak
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.DeviationBasic
import OAI.NumberTheory.Langlands.Meter.Law

/-!
# Unary scores and deviations

Paper 2, attainment argument.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.FrameBridge

open ArithmeticIntersections Arith ED Spec Filter _root_.MeasureTheory
open scoped Ac Analysis.Langlands.Frobenius Topology


/-- Parameter of a unary theta width. -/
def param (W : Width Unit) : ℚ :=
  (W.val () ()).re

@[simp] theorem param_zero : param 0 = 0 := rfl

theorem complex_param (W : Width Unit) :
    W.complex.val () () = param W := by
  change GaussRat.toComplex _ = _
  apply Complex.ext
  · simp [param]
  · have h := W.complex.hermitian.apply () ()
    simp only [Complex.star_def] at h
    change (W.complex.val () ()).im = _
    rw [Complex.ratCast_im]
    have := congr_arg Complex.im h
    rw [Complex.conj_im] at this
    linarith

theorem theta_param (W : Width Unit) : theta (param W) (fun _ => 1) = W := by
  apply Subtype.ext
  apply Matrix.ext
  rintro ⟨⟩ ⟨⟩
  apply GaussRat.toComplex.injective
  rw [show GaussRat.toComplex (W.val () ()) = _ from complex_param W]
  simp [theta]

variable {S : Arith} [Coherent S] [DeviationAPI]

private theorem exists_small_dNeg (A : S.Bundle) {ε : ℝ} (hε : 0 < ε) :
    ∃ t, A.dNeg t < ε := by
  by_contra! h
  have hi : Integrable (fun x => max (0 - x) 0) A.slope := by
    by_contra k
    specialize h 0
    rw [DeviationAPI.dNeg_integral, integral_undef k] at h
    exact hε.not_ge h
  have lim : Tendsto A.dNeg atBot (𝓝 0) := by
    simp_rw [show A.dNeg = _ from funext (DeviationAPI.dNeg_integral A)]
    conv_rhs => rw [← integral_zero ℝ ℝ (μ := A.slope)]
    refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ hi ?_
    · exact .of_forall (fun _ => by fun_prop)
    · filter_upwards [eventually_le_atBot 0] with t ht
      exact .of_forall (fun x => by
        rw [Real.norm_eq_abs,abs_of_nonneg (le_max_right _ _)]
        exact max_le_max (sub_le_sub_right ht x) le_rfl)
    · exact .of_forall (fun x => tendsto_const_nhds.congr'
        ((eventually_le_atBot x).mono fun t ht => (max_eq_right (sub_nonpos.mpr ht)).symm))
  exact hε.not_ge (ge_of_tendsto' lim h)

theorem dAbs_le (A : S.Bundle)
    {Y : Type*} [MeasurableSpace Y] (μ : Measure Y) [IsProbabilityMeasure μ]
    {f : Y → ℝ} (hf : Measurable f) {x δ : ℝ}
    (h : ∀ᵐ y ∂μ, |f y - x| ≤ δ)
    (hc : ∀ t, A.dPlus t = A.rank * ∫ y, max (f y - t) 0 ∂μ) :
    A.dAbs x ≤ A.rank * δ := by
  have hi : Integrable f μ := by
    have : Integrable (fun y => f y - x) μ :=
      (integrable_const δ).mono' (by fun_prop)
        (by simpa only [Real.norm_eq_abs] using h)
    exact (this.add (integrable_const x)).congr (.of_forall fun y => sub_add_cancel _ _)
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨t,ht⟩ := exists_small_dNeg A hε
  have hint : (∫ y, max (f y - x) 0 ∂μ) + (∫ y, max (f y - x) 0 ∂μ) -
      (∫ y, max (f y - t) 0 ∂μ) ≤ δ - (x-t) := by
    have i (x : ℝ) : Integrable (fun y => max (f y - x) 0) μ :=
      (hi.sub (integrable_const x)).sup (integrable_const 0)
    rw [← integral_add' (i x) (i x), ← integral_sub ((i x).add (i x)) (i t)]
    calc
      _ ≤ ∫ _ : Y, δ - (x-t) ∂μ := integral_mono_ae (((i x).add (i x)).sub (i t))
        (integrable_const _) (by
          filter_upwards [h] with y hy
          dsimp
          rw [abs_le] at hy
          grind)
      _ = _ := by simp
  unfold Bundle.dAbs Bundle.dNeg at *
  linarith [hc x, hc t, mul_le_mul_of_nonneg_left hint (show 0 ≤ A.rank from S.rank_nonneg _)]

variable [Division] {Q : S.B}
variable {G : Type} [Group G] [TopologicalSpace G]
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
variable {q : TimeMode G} {d : Type} [Fintype d] {M : Model q d V}

def column (j : d) (t : TimeGroup G) (y : Columns q d V) (_ : Unit) : V :=
  y j (q.S t)

omit [DeviationAPI] [Division] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [Fintype d] in
theorem continuous_column (j : d) (t : TimeGroup G) :
    Continuous (column (q := q) (V := V) j t) := by
  unfold column
  fun_prop

def partner (A : FramedList Q Unit (Columns q d V)) (j : d) (t : TimeGroup G) :
    Test Q Unit V :=
  A.map (column j t) (continuous_column j t).measurable

def rate (M : Model q d V) (j : d) (W : Width Unit) : ℝ :=
  param W * M.c j

structure Narrow (M : Model q d V) (j : d) (ε : ℝ) (t : TimeGroup G)
    (A : Diagram Unit S.B) : Prop where
  rank (W) : brank (A W) = 1
  spread (W) : Bundle.dAbs (A W) (t.scale * rate M j W) ≤ |(param W : ℝ)| * (ε * t.scale)

theorem narrow {A : FramedList Q Unit (Columns q d V)}
    [IsProbabilityMeasure A.m.law]
    {j : d} {ε : ℝ} {t : TimeGroup G}
    (hQ : 0 < brank Q) (hn : Bundle.Neutral Q) (hr : ∀ W, brank (A.A W) = 1)
    (h : ∀ᵐ y ∂A.m.law, M.Near ε y)
    (hf : Firm (partner A j t)) :
    Narrow M j ε t A.A := by
  refine ⟨hr, fun W => ?_⟩
  let p := param W
  let f := Spec.score p (fun _ : Unit => 1) (V := V)
  have fm : Measurable f := by
    unfold f Spec.score combo
    fun_prop
  have rk (W) : Bundle.rank (A.full W) = brank Q :=
    calc _ = brank (A.A W) * brank Q := S.rank_tensor ..
         _ = _ := by rw [hr, one_mul]
  have cmp := Bundle.dAbs_tensor_ge (A.A W) Q (t.scale * rate M j W)
  rw [show Bundle.avg Q = 0 by simp [Bundle.avg,hn.deg], add_zero] at cmp
  apply le_of_mul_le_mul_left _ hQ
  refine cmp.trans ?_
  change Bundle.dAbs (A.full W) _ ≤ brank Q * _
  rw [← rk W]
  have cm := (continuous_column (q := q) (V := V) j t).measurable
  refine dAbs_le _ A.m.law (fm.comp cm) ?_ ?_
  · filter_upwards [h] with y hy
    simp only [Function.comp_apply,f,Spec.score,combo,column,Fintype.sum_unique,one_smul]
    rw [rate, mul_left_comm t.scale p, ← mul_sub, abs_mul]
    exact mul_le_mul_of_nonneg_left (hy.2 j t) (abs_nonneg _)
  · intro x
    have hb := hf p (fun _ => 1) x
    rw [theta_param] at hb
    change Bundle.dPlus (A.full W) x = Bundle.rank (A.full 0) *
      ∫ y, max (f y - x) 0 ∂(A.m.map _ cm).law at hb
    rw [hb, rk, rk, Meter.law_map, integral_map cm.aemeasurable (by fun_prop)]
    rfl

omit [DeviationAPI] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Fintype d]
variable {j : d}

theorem Narrow.firm {t} {A : Diagram Unit S.B} (h : Narrow M j 0 t A) (W) :
    Bundle.Firm (A W) (t.scale * rate M j W) where
  rank := h.rank W
  dAbs := le_antisymm (by simpa using h.spread W) (Bundle.dAbs_nonneg _ _)

theorem Narrow.peaks {I : Type} {l : Filter I} {ε : I → ℝ}
    (he : Tendsto ε l (𝓝 0))
    {z : I → TimeGroup G} {t} (hz : Tendsto z l (𝓝 t))
    {A : I → Diagram Unit S.B} (h : ∀ i, Narrow M j (ε i) (z i) (A i)) (W) :
    Peaks l (fun i => A i W) (fun _ => t.scale * rate M j W) where
  rank := tendsto_const_nhds.congr fun i => ((h i).rank W).symm
  dAbs := by
    have hz := TimeGroup.continuous_scale.continuousAt.tendsto.comp hz
    refine squeeze_zero (fun i => Bundle.dAbs_nonneg _ _)
      (g := fun i => |(param W : ℝ)| * (ε i * (z i).scale) +
        |t.scale * rate M j W - (z i).scale * rate M j W| * 1)
      (fun i => ?_) ?_
    · rw [← (h i).rank W]
      exact le_add_of_sub_left_le ((sub_le_sub_left ((h i).spread W) _).trans
        ((le_abs_self _).trans (Bundle.dAbs_lipschitz ..)))
    · simpa using (((he.mul hz).const_mul |(param W : ℝ)|).add
        (((hz.mul_const (rate M j W)).const_sub (t.scale * rate M j W)).abs.mul_const 1))
end OAI.NumberTheory.Langlands.FundamentalCurve.FrameBridge
