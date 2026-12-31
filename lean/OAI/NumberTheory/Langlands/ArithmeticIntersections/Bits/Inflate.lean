module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Bits.Vault
public import OAI.NumberTheory.Langlands.LMS.AggregateAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Bits.StockBridge
import OAI.NumberTheory.Langlands.LMS.Score
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration

/-!
# Extension with a stock
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Bits
open Filter MeasureTheory
open scoped Topology ENNReal

open LMS ProbabilityTheory

variable {C : Ac.{0}} [Tensor C] [Rows C]

lemma inflate [HaveAggregation.{0,0}] (S : LMS C) (J : Type) :
    ∃ T, Nonempty (S.Embedding T) ∧ Vault T J := by
  let ν : Measure Bool := (2 : ℝ≥0∞)⁻¹ • (Measure.dirac true + Measure.dirac false)
  have : IsProbabilityMeasure ν := ⟨by
    simp [ν]
    rw [← two_mul]; exact ENNReal.mul_inv_cancel (by norm_num) (by simp)⟩
  let μ := Measure.infinitePi (fun _ : J => ν)
  let g (b : Bool) : ℝ := if b then 1 else -1
  have gm : Measurable g := measurable_of_finite _
  have gz : ∫ b, g b ∂ν = 0 := by
    rw [integral_smul_measure, integral_add_measure (integrable_dirac (by simp)) (integrable_dirac (by simp))]
    simp [g]
  let s (j : J) (i : J → Bool) := g (i j)
  have sm (j) : Measurable (s j) := gm.comp (measurable_pi_apply j)
  have ind : iIndepFun s μ := iIndepFun_infinitePi (fun _ => gm)
  have sz (j) : ∫ i, s j i ∂μ = 0 := by
    unfold s
    have m : AEMeasurable (fun i => i j) μ := (measurable_pi_apply j).aemeasurable
    rw [← integral_map m gm.aestronglyMeasurable,
      Measure.infinitePi_map_eval]
    exact gz
  have hs : Stock μ s := by
    refine ⟨sm, fun j i => ?_, fun {j k} hjk => ?_⟩
    · unfold s g
      split <;> norm_num
    · exact ((ind.indepFun hjk).integral_mul_eq_mul_integral
        (sm _).aestronglyMeasurable (sm _).aestronglyMeasurable).trans (by rw [sz, zero_mul])
  let d : Disintegration S μ (fun _ => S) := {
    rep x _ := x
    integrable_dist_sq _ _ := integrable_const _
    integral_dist_sq _ _ := by simp
    rep_zero _ := by simp
    rep_shift _ _ := by simp
    rep_act _ _ := by simp
    rep_sum _ _ _ := by simp
    rep_mul _ _ := by simp
    rep_sup _ _ := by simp
    rep_inf _ _ := by simp }
  obtain ⟨T,q,h⟩ := exists_aggregate d.step_inputs
  obtain ⟨e,_⟩ := d.exists_embedding q fun x => h (.basic (d.rel_rep x).represents)
  refine ⟨T, ⟨e⟩, vault_of_stock hs (d := q) fun j => h ?_⟩
  simp_rw [s,g,apply_ite (shift _)]
  exact .ite (e := {i : J → Bool | i j = true}) (
    measurableSet_eq_fun (measurable_pi_apply j) measurable_const)
    (.basic (d.scalar_const _)) (.basic (d.scalar_const _))

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Bits
