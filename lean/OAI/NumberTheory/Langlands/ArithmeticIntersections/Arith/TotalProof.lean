module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TotalOn
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalProfileTrace
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.EvalAverage
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Coprime
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Fiber
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SizeBasic
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral

/-! ## Total contributions by integration -/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
namespace TotalWork

open MeasureTheory Filter
open scoped Ac ENNReal Topology

attribute [local instance] TraceKit.proved

variable {R : Arith} (v : Place R)

theorem trace (X t) :
    R.deg (v.reduce (-t) 0 X) = v.weight * ∫ e, e.trace X t ∂v.law := by
  simp only [Place.Eval.trace, v.integral_len (v.isLocal_reduce ..), v.weight_mul_len]

theorem mono (X) : Monotone (fun t => R.deg (v.reduce (-t) 0 X)) := by
  intro t u h
  dsimp only
  rw [trace, trace]
  exact mul_le_mul_of_nonneg_left (integral_mono (v.integrable_len _) (v.integrable_len _)
    (fun e => e.trace_mono X h)) v.weight_pos.le

theorem bounded (X) [IsTorsion X] : BddAbove (Set.range fun t => R.deg (v.reduce (-t) 0 X)) :=
  ⟨_, Set.forall_mem_range.mpr fun _ => v.deg_reduce_le_deg _ _ _⟩

theorem tendsto (X) [IsTorsion X] :
    Tendsto (fun t => R.deg (v.reduce (-t) 0 X)) atTop (𝓝 (v.total X)) :=
  tendsto_atTop_ciSup (mono v X) (bounded v X)
theorem red (a b X) [IsTorsion X] : R.deg (v.reduce a b X) ≤ v.total X := by
  refine le_trans ?_ (le_ciSup (bounded v X) (b-a))
  rw [trace, ← v.weight_mul_len, ← v.integral_len (v.isLocal_reduce ..)]
  simp only [TraceKit.len_reduce, le_refl]

theorem zero (X) [IsTorsion X] : 0 ≤ v.total X :=
  le_trans (R.deg_nonneg _) (red v 0 0 X)

theorem le (X) [IsTorsion X] : v.total X ≤ R.deg X :=
  ciSup_le fun _ => v.deg_reduce_le_deg _ _ _

theorem loc {X} (hx : v.IsLocal X) : v.total X = R.deg X := by
  have := hx.isTorsion
  obtain ⟨a,⟨i⟩⟩ := hx.exists_reduce_iso
  exact (le v X).antisymm ((R.deg_iso i).trans_le (red v a 0 X))

theorem lsc (X) : LowerSemicontinuous (fun e : v.Eval => e.loss X) :=
  lowerSemicontinuous_iSup fun _ =>
    (ENNReal.continuous_ofReal.comp (Place.Eval.continuous_trace ..)).lowerSemicontinuous

theorem integ (X) [IsTorsion X] :
    ENNReal.ofReal v.weight * ∫⁻ e, e.loss X ∂v.law = ENNReal.ofReal (v.total X) := by
  have m (e : v.Eval) : Monotone (fun t => ENNReal.ofReal (e.trace X t)) :=
    ENNReal.ofReal_mono.comp (e.trace_mono X)
  have L : Tendsto (fun n : ℕ => ∫⁻ e, ENNReal.ofReal (e.trace X n) ∂v.law) atTop
      (𝓝 (∫⁻ e, e.loss X ∂v.law)) :=
    lintegral_tendsto_of_tendsto_of_monotone
      (fun n => (ENNReal.continuous_ofReal.comp (Place.Eval.continuous_trace ..)).aemeasurable)
      (.of_forall fun e => (m e).comp Nat.mono_cast)
      (.of_forall fun e => (tendsto_atTop_iSup (m e)).comp tendsto_natCast_atTop_atTop)
  refine tendsto_nhds_unique (ENNReal.Tendsto.const_mul L (.inr ENNReal.ofReal_ne_top)) ?_
  refine ((ENNReal.continuous_ofReal.continuousAt.tendsto.comp (tendsto v X)).comp tendsto_natCast_atTop_atTop).congr fun n => ?_
  dsimp only [Function.comp_apply]
  rw [trace, ENNReal.ofReal_mul v.weight_pos.le, ofReal_integral_eq_lintegral_ofReal]
  · exact v.integrable_len _
  · exact .of_forall fun e => e.trace_nonneg ..

theorem weight : ENNReal.ofReal v.weight ≠ 0 := (ENNReal.ofReal_pos.mpr v.weight_pos).ne'

theorem fin (X) [IsTorsion X] : ∫⁻ e, e.loss X ∂v.law ≠ ∞ := by
  intro h
  have := integ v X
  rw [h, ENNReal.mul_top (weight v)] at this
  exact ENNReal.ofReal_ne_top this.symm

theorem aeFin (X) [IsTorsion X] : ∀ᵐ e ∂v.law, e.loss X < ∞ :=
  ae_lt_top (lsc v X).measurable (fin v X)

theorem integrable (X) [IsTorsion X] : Integrable (fun e => (e.loss X).toReal) v.law :=
  integrable_toReal_of_lintegral_ne_top (lsc v X).measurable.aemeasurable (fin v X)

theorem on (s X) [IsTorsion X] :
    ENNReal.ofReal v.weight * ∫⁻ e in s, e.loss X ∂v.law = ENNReal.ofReal (v.totalOn s X) := by
  rw [Place.totalOn, integral_toReal (lsc v X).measurable.aemeasurable
    (ae_restrict_of_ae (aeFin v X)), ENNReal.ofReal_mul v.weight_pos.le]
  rw [ENNReal.ofReal_toReal]
  exact ((setLIntegral_le_lintegral s _).trans_lt (lt_top_iff_ne_top.mpr (fin v X))).ne

theorem nonneg (s X) : 0 ≤ v.totalOn s X :=
  mul_nonneg v.weight_pos.le (integral_nonneg fun _ => ENNReal.toReal_nonneg)

theorem onLe (s X) [IsTorsion X] : v.totalOn s X ≤ v.total X := by
  rw [← ENNReal.ofReal_le_ofReal_iff (zero v X), ← on, ← integ]
  exact mul_le_mul_right (setLIntegral_le_lintegral s _) _

theorem univ (X) [IsTorsion X] : v.totalOn Set.univ X = v.total X := by
  rw [← ENNReal.ofReal_eq_ofReal_iff (nonneg ..) (zero ..), ← on, ← integ, Measure.restrict_univ]

theorem size (s) : IsBoundedSize (v.totalOn s) where
  nonneg X _ := nonneg ..
  le_deg X _ := (onLe v s X).trans (le v X)
  add {X Y Z _ _} _ h := by
    have := IsTorsion.of_monic h.monic
    have := IsTorsion.of_epic h.epic
    rw [← ENNReal.ofReal_eq_ofReal_iff (nonneg ..) (add_nonneg (nonneg ..) (nonneg ..)),
      ENNReal.ofReal_add (nonneg ..) (nonneg ..), ← on, ← on, ← on, ← mul_add,
      ← lintegral_add_left (lsc v X).measurable]
    simp_rw [TraceKit.loss_short _ h]
  tensor A X _ := by
    have hr : 0 ≤ A.rank := A.rank_eq_rk ▸ R.rk_nonneg _
    rw [← ENNReal.ofReal_eq_ofReal_iff (nonneg ..) (mul_nonneg hr (nonneg ..)),
      ENNReal.ofReal_mul hr, ← on, ← on, mul_left_comm (ENNReal.ofReal A.rank),
      ← lintegral_const_mul _ (lsc v X).measurable]
    simp_rw [TraceKit.loss_tensor_bundle]

theorem total : IsBoundedSize v.total where
  nonneg := zero v
  le_deg := le v
  add h := by
    have := IsTorsion.of_monic h.monic
    have := IsTorsion.of_epic h.epic
    rw [← univ, ← univ, ← univ]
    exact (size v _).add h
  tensor A X _ := by rw [← univ, ← univ]; exact (size v _).tensor A X

theorem aeEq {X Y} [IsTorsion X] [IsTorsion Y] {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ s, v.totalOn s X = r * v.totalOn s Y) :
    ∀ᵐ e ∂v.law, e.loss X = ENNReal.ofReal r * e.loss Y := by
  refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite (lsc v X).measurable
    (measurable_const.mul (lsc v Y).measurable) fun s _ _ => ?_
  rw [lintegral_const_mul _ (lsc v Y).measurable]
  apply (ENNReal.mul_right_inj (weight v) ENNReal.ofReal_ne_top).mp
  rw [mul_left_comm, on, on, h, ENNReal.ofReal_mul hr]
theorem tensor [SlopeTensor R] {X} (Y) [IsTorsion Y] {s} {r : ℝ}
    (h : ∀ᵐ e ∂(v.law.restrict s), e.slope X 0 ≤ r) :
    v.totalOn s (X ⊗ₒ Y) ≤ r * v.totalOn s Y := by
  rw [Place.totalOn, Place.totalOn, mul_left_comm, ← integral_const_mul r]
  apply mul_le_mul_of_nonneg_left _ v.weight_pos.le
  apply integral_mono_ae (integrable v _).restrict ((integrable v Y).restrict.const_mul _)
  filter_upwards [h, ae_restrict_of_ae (aeFin v Y)] with e he hf
  have := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf.ne) (e.loss_le_slope_mul X Y)
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (e.slope_nonneg ..)] at this
  exact this.trans (mul_le_mul_of_nonneg_right he ENNReal.toReal_nonneg)

variable {ι : Type} {p : ι → R.Place} (h : Pairwise (fun i j => (p i).Coprime (p j)))
include h

theorem sum (s : Finset ι) (X) [IsTorsion X] : ∑ i ∈ s, (p i).total X ≤ R.deg X :=
  le_of_tendsto' (tendsto_finsetSum s fun i _ => tendsto (p i) X)
    (fun t => Place.sum_deg_reduce_le h s (fun _ => -t) (fun _ => 0) X)

theorem summable (X) [IsTorsion X] : Summable (fun i => (p i).total X) :=
  summable_of_sum_le (fun i => zero (p i) X) (fun s => sum h s X)
theorem remainder : IsBoundedSize (residual p) := by
  refine (IsBoundedSize.degree R).sub (r := fun X => ∑' i, (p i).total X) ?_
    (fun X _ => (summable h X).tsum_le_of_sum_le (fun s => sum h s X))
  exact {
    nonneg := fun X _ => tsum_nonneg (fun i => zero (p i) X)
    add := fun {X Y Z _ _} _ e => by
      have := IsTorsion.of_monic e.monic
      have := IsTorsion.of_epic e.epic
      rw [← (summable h X).tsum_add (summable h Z)]
      exact tsum_congr fun i => (total _).add e
    tensor := fun A X _ => by
      rw [← (summable h X).tsum_mul_left]
      exact tsum_congr fun i => (total _).tensor A X
  }

omit h

theorem pair {v w : Place R} (c : v.Coprime w) (X) [IsTorsion X] :
    v.total X + w.total X ≤ R.deg X := by
  let f : Bool → R.Place := fun b => if b then v else w
  have d : Pairwise (fun i j => (f i).Coprime (f j)) := by
    rintro (_|_) (_|_) h
    · exact (h rfl).elim
    · exact c.symm
    · exact c
    · exact (h rfl).elim
  simpa only [Finset.sum_pair (by decide : true ≠ false), show f true = v from rfl, show f false = w from rfl] using sum d {true,false} X

public theorem _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TotalKit.proved (R : Arith) : TotalKit R where
  isBoundedSize_deg := IsBoundedSize.degree R
  isBoundedSize_total := total
  deg_reduce_le := red
  total_eq_deg := loc
  total_add_le_deg := pair
  summable_total := summable
  isBoundedSize_residual := remainder
public theorem _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TotalOnKit.proved (R : Arith) : TotalOnKit R where
  toTraceKit := TraceKit.proved R
  toTotalKit := TotalKit.proved R
  isBoundedSize_totalOn := size
  totalOn_le := onLe
  totalOn_univ := univ
  lintegral_loss := on
  lowerSemicontinuous_loss := lsc
  loss_lt_top_ae := aeFin
  integrable_loss := integrable
  loss_eq_of_totalOn_eq := aeEq
  totalOn_tensor_le v := tensor v

end TotalWork
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
