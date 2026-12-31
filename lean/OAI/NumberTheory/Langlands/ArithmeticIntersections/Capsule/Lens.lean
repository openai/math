module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Capsule.Common
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalDisp
import OAI.Probability.Langlands.Call

/-!
# Direct criterion for evaluated lengths
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Capsule

open Probability.Langlands

open Arith Arith.Place _root_.MeasureTheory Set
open scoped Ac

variable {R : Arith} {v : R.Place} {A : R.Bundle} {f : R.C → ℝ}

lemma shiftLaw (hf : v.IsState f) (x y : v.Lat A) :
    ShiftLaw f x y (hf.disp x y) where
  finite := inferInstance
  integrable := hf.integrable_disp ..
  mass := hf.disp_univ ..
  call t := by
    let a := x.move t
    have h : a ≤ a ⊔ y := le_sup_left
    refine ⟨a ⊔ y, isLUB_pair,Form.toUpper h,Form.map_toUpper h, ?_⟩
    rw [Form.range_toUpper]
    exact (hf.call_disp x y t).trans (hf.value_sub (Lat.edge_difference h).perspective)

lemma ShiftLaw.unique {x y : v.Lat A} {μ ν} (h : ShiftLaw f x y μ) (k : ShiftLaw f x y ν) :
    μ = ν := by
  have := h.finite
  have := k.finite
  refine measure_ext_of_callPayoff h.integrable k.integrable fun t => ?_
  obtain ⟨z,hz,i,hi,ci⟩ := h.call t
  obtain ⟨w,hw,j,hj,cj⟩ := k.call t
  obtain rfl := hz.unique hw
  obtain rfl := Bundle.map_injective _ _ (hi.trans hj.symm)
  exact ci.trans cj.symm

variable [EvalSimplex]

theorem expected_valid (v : R.Place) : (expected v).Valid where
  state := Eval.isState
  continuous := Eval.continuous_len v
  integral _ := v.integral_len
  conv e _ _ x y u w _ _ _ h k l := by
    change v.Eval at e
    rw [h.unique (shiftLaw e.isState x y), k.unique (shiftLaw e.isState u w),
      l.unique (shiftLaw e.isState _ _)]
    exact e.disp_tensor ..

lemma Lens.Valid.induce {D : Lens v} (h : D.Valid) :
    ∃ g : D.Ω → v.Eval, Continuous g ∧ Function.Surjective g ∧
      MeasurePreserving g D.law v.law ∧ ∀ e, (g e).len = D.len e := by
  have he (e) : v.IsExtremeState (D.len e) := by
    rw [EvalSimplex.extreme_iff (h.state e)]
    exact fun x y u w => h.conv e x y u w _ _ _
      (shiftLaw _ _ _) (shiftLaw _ _ _) (shiftLaw _ _ _)
  obtain ⟨g,c,m,f⟩ := EvalSimplex.unique v D.law D.len (continuous_pi h.continuous) he
    (fun _ h' => h.integral h')
  refine ⟨g,c,?_,m,f⟩
  intro e
  by_contra hn
  have o := (isCompact_range c).isClosed.isOpen_compl
  have p := o.measure_pos v.law ⟨e,hn⟩
  rw [← m.measure_preimage o.measurableSet.nullMeasurableSet] at p
  simp at p

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Capsule
