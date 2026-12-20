module

public import OAI.NumberTheory.BSD.C02.Mark.Canvas
public import Mathlib.Analysis.SpecialFunctions.Log.ERealExp
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import OAI.NumberTheory.HeckeWeil.T.Norm.Mixed

/-!
# Soft maximum on internal costs

Temperature is a sequence, assumed eventually nonnegative. The operation
is well-defined even for unbounded values or temperature.
-/

public noncomputable section

open Filter
open scoped Topology

namespace OAI.NumberTheory.BSD.C02.Cost

variable {I : Type*} {U : Ultrafilter I} {J : Type} [Fintype J]
variable {w v : I → ℝ} {x y : WithBot (Cost U)}

@[simp]
theorem mkB_zero (U : Ultrafilter I) : mkB U (fun _ => 0) = 0 := by
  simpa using mkB_coe U (fun _ => 0)

theorem mkB_surj : Function.Surjective (mkB U) :=
  fun x => ⟨reprB x, mkB_reprB x⟩

theorem mkB_sum (U : Ultrafilter I) {J' : Type*} (s : Finset J') (f : J' → I → WithBot ℝ) :
    mkB U (fun i => ∑ j ∈ s, f j i) = ∑ j ∈ s, mkB U (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    rw [mkB_add, ih]

private theorem mkB_soft_le (hw : ∀ᶠ i in U, 0 ≤ w i)
    {f g : J → I → WithBot ℝ} (h : ∀ j, mkB U (f j) ≤ mkB U (g j)) :
    mkB U (fun i => ExtendedRiemannHypothesis.soft (w i) (fun j => f j i)) ≤
      mkB U (fun i => ExtendedRiemannHypothesis.soft (w i) (fun j => g j i)) := by
  refine mkB_le_mkB.mpr fun ε hε => ?_
  have e : ∀ᶠ i in U, ∀ j, f j i ≤ g j i + ↑ε :=
    eventually_all.mpr fun j => mkB_le_mkB.mp (h j) ε hε
  filter_upwards [hw, e] with i hi he
  rw [← ExtendedRiemannHypothesis.soft_add_const]
  exact ExtendedRiemannHypothesis.soft_mono hi he

theorem mkB_soft (hw : ∀ᶠ i in U, 0 ≤ w i) (f : J → I → WithBot ℝ) :
    mkB U (fun i => ExtendedRiemannHypothesis.soft (w i) (fun j => f j i)) =
      soft w (fun j => mkB U (f j)) := by
  unfold soft
  exact le_antisymm
    (mkB_soft_le hw fun j => (mkB_reprB _).ge)
    (mkB_soft_le hw fun j => (mkB_reprB _).le)

theorem soft_mono (hw : ∀ᶠ i in U, 0 ≤ w i)
    {f g : J → WithBot (Cost U)} (h : ∀ j, f j ≤ g j) :
    soft w f ≤ soft w g :=
  mkB_soft_le hw fun j => by simpa using h j

theorem le_soft (hw : ∀ᶠ i in U, 0 ≤ w i)
    (f : J → WithBot (Cost U)) (j : J) :
    f j ≤ soft w f := by
  rw [← mkB_reprB (f j)]
  exact mkB_mono (hw.mono fun i hi => ExtendedRiemannHypothesis.le_soft hi (fun j => reprB (f j) i) j)

theorem soft_add_const (hw : ∀ᶠ i in U, 0 ≤ w i)
    (f : J → WithBot (Cost U)) (x : WithBot (Cost U)) :
    soft w (fun j => f j + x) = soft w f + x := by
  have h := mkB_soft hw (fun j i => reprB (f j) i + reprB x i)
  simp only [ExtendedRiemannHypothesis.soft_add_const, mkB_add, mkB_reprB] at h
  exact h.symm

private theorem soft_width_le (hw : ∀ᶠ i in U, 0 ≤ w i) (hv : ∀ᶠ i in U, 0 ≤ v i)
    (e : mk U w = mk U v)
    (f : J → WithBot (Cost U)) :
    soft w f ≤ soft v f := by
  cases isEmpty_or_nonempty J
  · simp [soft, mkB_bot]
  let d i := |w i - v i|
  let p i := d i * Real.log (Fintype.card J)
  have zp : mk U p = 0 := mk_eq_zero.mpr (by
    simpa using (mk_eq_mk.mp e).abs.mul_const (Real.log (Fintype.card J)))
  rw [← add_zero (soft v f), ← WithBot.coe_zero, ← zp, ← mkB_coe, soft, soft, ← mkB_add]
  apply mkB_mono
  filter_upwards [hw, hv] with i hw hv
  let g j := reprB (f j) i
  have hle : w i ≤ v i + d i := sub_le_iff_le_add'.mp (le_abs_self _)
  refine (HeckeWeil.T.soft_mono_width hw hle g).trans ?_
  simpa only [add_zero, ExtendedRiemannHypothesis.soft_const, zero_add] using
    HeckeWeil.T.soft_subadditive hv (show 0 ≤ d i from abs_nonneg _) g (fun _ => 0)

theorem soft_congr_width (hw : ∀ᶠ i in U, 0 ≤ w i) (hv : ∀ᶠ i in U, 0 ≤ v i)
    (e : mk U w = mk U v) (f : J → WithBot (Cost U)) :
    soft w f = soft v f :=
  le_antisymm (soft_width_le hw hv e f) (soft_width_le hv hw e.symm f)

theorem soft2_congr_width (hw : ∀ᶠ i in U, 0 ≤ w i) (hv : ∀ᶠ i in U, 0 ≤ v i)
    (e : mk U w = mk U v) (x y : WithBot (Cost U)) :
    soft2 w x y = soft2 v x y :=
  soft_congr_width hw hv e _

theorem mkB_soft2 (hw : ∀ᶠ i in U, 0 ≤ w i) (f g : I → WithBot ℝ) :
    mkB U (fun i => ExtendedRiemannHypothesis.soft (w i) (fun b : Bool => if b then g i else f i)) =
      soft2 w (mkB U f) (mkB U g) := by
  rw [mkB_soft hw (fun b : Bool => fun i => if b then g i else f i), soft2]
  congr 1; ext b; cases b <;> rfl

theorem soft2_add_const (hw : ∀ᶠ i in U, 0 ≤ w i) (x y z : WithBot (Cost U)) :
    soft2 w (x + z) (y + z) = soft2 w x y + z := by
  unfold soft2
  rw [← soft_add_const hw]
  congr 1; ext b; cases b <;> rfl

private theorem tendsto_exp_ofReal {c : ℝ} (hc : 0 < c) (U : Ultrafilter I)
    (f : I → WithBot ℝ) :
    Tendsto (fun i => ENNReal.ofReal (ExtendedRiemannHypothesis.expBot (ExtendedRiemannHypothesis.scaleBot c⁻¹ (f i)))) U
      (𝓝 (EReal.exp (stB (mkB U f) / c))) := by
  have hn : (↑(c⁻¹) : EReal) ≠ 0 := (EReal.coe_pos.mpr (inv_pos.mpr hc)).ne'
  have ht : Tendsto (fun i => toE (f i) / c) U
      (𝓝 (stB (mkB U f) / c)) := by
    change Tendsto (fun i => toE (f i) * (↑c : EReal)⁻¹) U
      (𝓝 (stB (mkB U f) * (↑c : EReal)⁻¹))
    rw [← EReal.coe_inv]
    exact (EReal.tendsto_mul (by simp) (by simp) (.inr hn) (.inr hn)).comp
      ((tendsto_stB_mkB U f).prodMk_nhds tendsto_const_nhds)
  refine ((ENNReal.continuous_exp.tendsto _).comp ht).congr (fun i => ?_)
  dsimp
  cases f i with
  | bot =>
    rw [toE_bot, EReal.bot_div_of_pos_ne_top (EReal.coe_pos.mpr hc) (by simp)]
    simp
  | coe x =>
    rw [toE_coe, ← EReal.coe_div, EReal.exp_coe, div_eq_inv_mul]
    rfl

theorem exp_stB_soft {c : ℝ} (hc : 0 < c) (f : J → WithBot (Cost U)) :
    EReal.exp (stB (soft (fun _ => c) f) / c) = ∑ j, EReal.exp (stB (f j) / c) := by
  refine tendsto_nhds_unique (tendsto_exp_ofReal hc U _) ?_
  simp only [ExtendedRiemannHypothesis.expBot_soft hc.ne', ENNReal.ofReal_sum_of_nonneg (fun _ _ => ExtendedRiemannHypothesis.expBot_nonneg _)]
  refine tendsto_finsetSum _ fun j _ => ?_
  simpa using tendsto_exp_ofReal hc U (reprB (f j))

theorem exp_stB_soft2 {c : ℝ} (hc : 0 < c) (x y : WithBot (Cost U)) :
    EReal.exp (stB (soft2 (fun _ => c) x y) / c) =
      EReal.exp (stB x / c) + EReal.exp (stB y / c) := by
  rw [soft2, exp_stB_soft hc, Fintype.sum_bool, add_comm]
  rfl

end OAI.NumberTheory.BSD.C02.Cost
