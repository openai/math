module
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.LinearCombination

/-!
# Roots used in the descent and the period estimate
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Three89

lemma real_roots : ∃ a b c : ℝ,
    a < -2 ∧ -2.1 < a ∧ a < b ∧ b < c ∧ 1/2 < c ∧ c < 0.905 ∧
    a+b+c = -1 ∧ ∀ x, x^3+x^2-2*x+1/4 = (x-a)*(x-b)*(x-c) := by
  let f (x : ℝ) := x^3+x^2-2*x+1/4
  have cf : Continuous f := by fun_prop
  obtain ⟨a,⟨ha,ha'⟩,e⟩ := intermediate_value_Ioo (by norm_num : (-2.1:ℝ) ≤ -2)
    cf.continuousOn (show 0 ∈ _ from ⟨by norm_num [f], by norm_num [f]⟩)
  obtain ⟨c,⟨hc,hc'⟩,g⟩ := intermediate_value_Ioo (by norm_num : (0.9:ℝ) ≤ 0.905)
    cf.continuousOn (show 0 ∈ _ from ⟨by norm_num [f], by norm_num [f]⟩)
  refine ⟨a,-1-a-c,c,ha',ha,by linarith,by linarith,by linarith,hc',by ring,fun x => ?_⟩
  apply mul_right_cancel₀ (show c-a ≠ 0 by linarith)
  unfold f at e g
  linear_combination (x-a)*g - (x-c)*e

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Three89
