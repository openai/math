module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalDisp
import Mathlib.MeasureTheory.Integral.Prod
import OAI.NumberTheory.Langlands.SatTensor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Lat.LatOperations
import Mathlib.MeasureTheory.Integral.Layercake

/-!
# Meet of tensor lattices via expected minimum of displacements
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place

open scoped Ac

variable {R : Arith}

open _root_.MeasureTheory

namespace Eval

open Probability.Langlands

section
variable {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

private theorem conv_neg :
    μ ∗ (ν.map Neg.neg) = (μ.prod ν).map (fun z => z.1 - z.2) := by
  have e := Measure.map_prod_map μ ν measurable_id measurable_neg
  rw [Measure.map_id] at e
  rw [Measure.conv, e, Measure.map_map measurable_add (measurable_id.prodMap measurable_neg)]
  simp only [sub_eq_add_neg]
  rfl

private theorem min_via_call (hm : Integrable id μ) (hn : Integrable id ν) :
    (∫ z, min z.1 z.2 ∂(μ.prod ν)) =
      ν.real Set.univ * (∫ x, x ∂μ) - callPayoff (μ ∗ (ν.map Neg.neg)) 0 := by
  rw [conv_neg, callPayoff, integral_map (by fun_prop) (by fun_prop),
    ← smul_eq_mul, ← integral_fun_fst (fun x => x)]
  have h₁ : Integrable (fun z => z.1) (μ.prod ν) := hm.comp_fst ν
  have h₂ : Integrable (fun z => max (z.1 - z.2) 0) (μ.prod ν) :=
    (h₁.sub (hn.comp_snd μ)).sup (integrable_const _)
  simp only [sub_zero]
  rw [← integral_sub h₁ h₂]
  congr 1
  ext z
  rcases le_total z.1 z.2 with h|h
  · rw [min_eq_left h, max_eq_right (sub_nonpos.mpr h), sub_zero]
  · rw [min_eq_right h, max_eq_left (sub_nonneg.mpr h), sub_sub_cancel]

private theorem prod_le_min (hm : Integrable id μ) (hn : Integrable id ν)
    {h : ℝ} (bm : ∀ᵐ t ∂μ, 0 ≤ t ∧ t ≤ h) (bn : ∀ᵐ t ∂ν, 0 ≤ t ∧ t ≤ h) :
    (∫ x, x ∂μ) * (∫ y, y ∂ν) ≤ (∫ z, min z.1 z.2 ∂(μ.prod ν)) * h := by
  rw [← integral_prod_mul (fun x => x) (fun y => y), ← integral_mul_const]
  refine integral_mono_ae (hm.mul_prod hn)
    (((hm.comp_fst ν).inf (hn.comp_snd μ)).mul_const h) ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae bm,
    Measure.quasiMeasurePreserving_snd.ae bn] with z hx hy
  change z.1 * z.2 ≤ min z.1 z.2 * h
  rcases le_total z.1 z.2 with e|e
  · rw [min_eq_left e]
    exact mul_le_mul_of_nonneg_left hy.2 hx.1
  · rw [min_eq_right e, mul_comm]
    exact mul_le_mul_of_nonneg_left hx.2 hy.1

end

variable [EvalSimplex] {v : R.Place} (e : v.Eval) {A B : R.Bundle}
  (x y : v.Lat A) (p q : v.Lat B)

theorem tensor_inf_value :
    e.value (x.tensor q ⊓ y.tensor p) - e.value (x.tensor p) =
      ∫ z, min z.1 z.2 ∂((e.disp x y).prod (e.disp p q)) := by
  rw [min_via_call (e.integrable_disp ..) (e.integrable_disp ..), e.disp_univ, e.integral_disp,
    e.map_neg_disp, ← e.disp_tensor, e.call_disp, BT.shift_zero, e.value_tensor, e.value_tensor]
  ring

theorem tensor_sup_value :
    e.value (y.tensor q) - e.value (x.tensor q ⊔ y.tensor p) =
      ∫ z, min z.1 z.2 ∂((e.disp x y).prod (e.disp p q)) := by
  have k := e.value_modular (x.tensor q) (y.tensor p)
  rw [e.value_tensor, e.value_tensor] at k
  rw [← e.tensor_inf_value, e.value_tensor, e.value_tensor]
  linear_combination -k

theorem mul_le_tensor_inf_value {h : ℝ} (hx : x ≤ y) (hy : y ≤ BT.shift x h)
    (hp : p ≤ q) (hq : q ≤ BT.shift p h) :
    (e.value y - e.value x) * (e.value q - e.value p) ≤
      (e.value (x.tensor q ⊓ y.tensor p) - e.value (x.tensor p)) * h := by
  rw [e.tensor_inf_value, ← e.integral_disp, ← e.integral_disp]
  exact prod_le_min (e.integrable_disp ..) (e.integrable_disp ..)
    ((e.ae_disp_nonneg _ _ hx).and (e.ae_disp_le _ _ hy))
    ((e.ae_disp_nonneg _ _ hp).and (e.ae_disp_le _ _ hq))

end Eval

variable {v : R.Place} {A B : R.Bundle} {x y : v.Lat A} {p q : v.Lat B} {X Y : R.C}

namespace Lat

private theorem tensor_difference (h : x ≤ y) (k : p ≤ q) :
    (x.tensor q ⊔ y.tensor p).Edge (y.tensor q) (x.difference y ⊗ₒ p.difference q) := by
  let C := y.form.rep
  let D := q.form.rep
  have ec : C.form = y.form := Form.form_rep _
  have ed : D.form = q.form := Form.form_rep _
  have e : (C.tensor D).form = (y.tensor q).form := by
    rw [form_tensor, ← Bundle.tensor_form, ec, ed]
  have h₁ : (x.tensor q).form ≤ (C.tensor D).form := by rw [e]; exact tensor_mono h le_rfl
  have h₂ : (y.tensor p).form ≤ (C.tensor D).form := by rw [e]; exact tensor_mono le_rfl k
  have u := isLUB_form (x.tensor q) (y.tensor p)
  rw [Edge, ← e]
  refine Form.Edge.of_shadow _ (u.2 (by rintro _ (rfl|rfl); exact h₁; exact h₂))
    ((C.shadow x.form).proj ⊗ₐ (D.shadow p.form).proj)
    ((C.shadow _).proj_epic.tensor (D.shadow _).proj_epic) ?_
  have hx : x.form ≤ C.form := by rw [ec]; exact h
  have hp : p.form ≤ D.form := by rw [ed]; exact k
  change ((C.shadow x.form).proj ⊗ₐ (D.shadow p.form).proj).ker = _
  rw [Sb.ker_tensor_proj, (C.tensor D).shadow_lub h₁ h₂ u,
    form_tensor, form_tensor, ← ec, ← ed, C.shadow_tensor D hx le_rfl,
    C.shadow_tensor D le_rfl hp, C.shadow_self, D.shadow_self]

theorem Edge.tensor (h : x.Edge y X) (k : p.Edge q Y) :
    (x.tensor q ⊔ y.tensor p).Edge (y.tensor q) (X ⊗ₒ Y) :=
  (tensor_difference h.le k.le).iso
    (((edge_difference h.le).unique h).some.tensor ((edge_difference k.le).unique k).some)

end Lat

theorem Eval.tensor_len_min [EvalSimplex] (e : v.Eval) (h : x.Edge y X) (k : p.Edge q Y) :
    e.len (X ⊗ₒ Y) = ∫ z, min z.1 z.2 ∂((e.disp x y).prod (e.disp p q)) :=
  (e.value_sub (h.tensor k)).symm.trans (e.tensor_sup_value x y p q)
theorem Eval.tensor_len_tail [EvalSimplex] (e : v.Eval) (h : x.Edge y X) (k : p.Edge q Y) :
    e.len (X ⊗ₒ Y) = ∫ t in Set.Ioi 0,
      (e.disp x y).real (Set.Ioi t) * (e.disp p q).real (Set.Ioi t) := by
  have hi : Integrable (fun z => min z.1 z.2) ((e.disp x y).prod (e.disp p q)) :=
    ((e.integrable_disp ..).comp_fst _).inf ((e.integrable_disp ..).comp_snd _)
  rw [e.tensor_len_min h k, hi.integral_eq_integral_meas_lt]
  · refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    have u : {z : ℝ × ℝ | t < min z.1 z.2} = Set.Ioi t ×ˢ Set.Ioi t :=
      Set.ext fun z => show t < min z.1 z.2 ↔ _ from lt_min_iff
    simp only [u, measureReal_def, Measure.prod_prod, ENNReal.toReal_mul]
  · filter_upwards [Measure.quasiMeasurePreserving_fst.ae (e.ae_disp_nonneg _ _ h.le),
      Measure.quasiMeasurePreserving_snd.ae (e.ae_disp_nonneg _ _ k.le)]
      with _ hl hr using le_min hl hr

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place
