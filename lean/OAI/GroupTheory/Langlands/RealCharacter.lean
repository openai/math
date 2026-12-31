module

public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Homotopy.Lifting

/-! Characters of the additive real line. -/

public section

namespace OAI.GroupTheory.Langlands

theorem real_character (f : ℝ → ℂ) (hc : Continuous f) (h0 : f 0 = 1)
    (hm : ∀ x y, f (x+y) = f x * f y) :
    ∃ s : ℂ, ∀ x : ℝ, f x = Complex.exp (s * x) := by
  have hn x : f x ≠ 0 := left_ne_zero_of_mul_eq_one
    (show f x * f (-x) = 1 from by rw [← hm, add_neg_cancel, h0])
  let f' : C(ℝ, {z : ℂ // z ≠ 0}) := ⟨_, hc.subtype_mk hn⟩
  obtain ⟨L, ⟨hL0, hL⟩, -⟩ := Complex.isCoveringMap_exp.existsUnique_continuousMap_lifts
    f' 0 0 (Subtype.ext (Complex.exp_zero.trans h0.symm))
  have h x : Complex.exp (L x) = f x := congrArg Subtype.val (congrFun hL x)
  have hadd x y : L (x + y) = L x + L y := by
    have eq : (fun z ↦ L (x + z)) = fun z ↦ L x + L z := by
      refine Complex.isCoveringMap_exp.eq_of_comp_eq (by fun_prop) (by fun_prop) ?_ 0 (by simp [hL0])
      funext z
      exact Subtype.ext (show Complex.exp (L (x + z)) = Complex.exp (L x + L z) from
        by rw [Complex.exp_add, h, h, h, hm])
    exact congrFun eq y
  refine ⟨L 1, fun x ↦ ?_⟩
  let g : ℝ →+ ℂ := ⟨⟨L, hL0⟩, hadd⟩
  have hlin : L x = x • L 1 := by
    change g x = x • g 1
    simpa using map_real_smul g L.continuous x 1
  rw [← h, hlin, Complex.real_smul, mul_comm]

theorem real_character_inj {s t : ℂ}
    (h : ∀ x : ℝ, Complex.exp (s * x) = Complex.exp (t * x)) : s = t := by
  have eq : (fun x : ℝ ↦ s * x) = fun x : ℝ ↦ t * x :=
    Complex.isCoveringMap_exp.eq_of_comp_eq (by fun_prop) (by fun_prop)
      (funext fun x ↦ Subtype.ext (h x)) 0 (by simp)
  simpa using congrFun eq 1

end OAI.GroupTheory.Langlands
