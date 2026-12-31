module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.RAIN.Mosaic.Bus
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Literal.Cluster

/-!
# Grid from equally spaced p-adic nodes

The available `Cluster` bound uses p-adic factorial estimates.
Tight constants are immaterial.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.RAIN.Mosaic

open ArithmeticIntersections.Literal
open Filter

set_option autoImplicit false
variable (p : ℕ) [Fact p.Prime]

public theorem exists_grid : Nonempty (Grid p) := by
  let nodes {n} : Fin n → Cp p := Cluster.node 0 1
  have nodes_eq {n} (j : Fin n) : nodes j = j.val := by simp [nodes, Cluster.node]
  have inj {n} : Function.Injective (@nodes n) :=
    Cluster.node_inj (by simp)
  let pol {n} (j : Fin n) := cardPoly nodes j
  let E : IntermediateField ℚ_[p] (QpBar p) := ⊥
  have rat {n} (j : Fin n) (h : ℕ) :
      ∃ z ∈ E, algebraMap _ (Cp p) z = (pol j).coeff h :=
    cardPoly_mem (v := nodes) (E := E.toSubfield.map (algebraMap (QpBar p) (Cp p)))
      (fun i => by rw [nodes_eq]; apply natCast_mem) j h
  choose lag mem eqn using @rat
  obtain ⟨c, hc⟩ := exists_nat_gt (Cluster.rate (1 : Cp p))
  refine ⟨⟨c, fun j => j.val, lag, ?_, ?_, ?_, ?_⟩⟩
  · intro n j k
    apply (algebraMap _ (Cp p)).injective
    have deg : (pol j).natDegree < n+1 :=
      Nat.lt_succ_of_le (by simpa using cardPoly_degree inj j)
    rw [finsum_eq_sum_of_fintype, Fin.sum_univ_eq_sum_range
      (fun h => lag j h * (k.val : QpBar p) ^ h)]
    simp only [map_sum, map_mul, eqn, map_pow, map_natCast, ← nodes_eq, apply_ite
      (algebraMap (QpBar p) (Cp p)), map_one, map_zero]
    rw [← Polynomial.eval_eq_sum_range' deg]
    exact cardPoly_eval inj j k
  · intro n j
    change ‖_‖ ≤ Real.exp _
    rw [neg_zero, Real.exp_zero]
    exact IsUltrametricDist.norm_natCast_le_one _ _
  · intro n j h
    change ‖_‖ ≤ Real.exp _
    rw [← norm_algebraMap' (Cp p), eqn, neg_mul, neg_neg, mul_comm, Real.exp_nat_mul]
    refine polyBound_of_circle (fun x hx => ?_) h
    exact (Cluster.node_bound (by simp) (by simp) (by simp) j hx.le).trans
      (pow_le_pow_left₀ (zero_le_one.trans (Cluster.one_le_rate (by simp) (by simp)))
        (hc.le.trans (Real.add_one_le_exp _ |>.trans' (le_add_of_nonneg_right zero_le_one))) _)
  · exact .of_forall fun F _ j =>
      ⟨natCast_mem F _, fun h => (show E ≤ F from bot_le) (mem j h)⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.RAIN.Mosaic
