module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval.Platen.Sampling

/-!
# Empty platen
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval

open ED ED.Code ED.Torsion ArithmeticGeometry.Langlands.Script Generic Sea
open scoped Ac Scalar

variable {C : Ac.{0}} [Tensor C] [Scalar C] [Sea C]
variable [Division] [TorsionData] [TorsionLaws]

namespace Platen

private def post (L : Type) [Field L] [Algebra K0 L] : Framed L Empty L where
  eval a := algebraMap K0 L (arEval a 0)
  eval_id _ := by rw [TorsionLaws.eval_id, Pi.one_apply, map_one]
  eval_add _ _ := by rw [map_add, Pi.add_apply, map_add]
  eval_smul _ _ := by rw [map_smul, Pi.smul_apply, smul_eq_mul, map_mul, smul_eq_mul]
  eval_comp _ _ := by rw [TorsionLaws.eval_comp, Pi.mul_apply, map_mul]
  coprime W v := by
    apply IsCoprime.map _ (algebraMap K0 L)
    rw [← emit_rowPair_true, ← emit_rowPair_false, eval_emit, eval_emit]
    · simp only [rowPair,pull,Pattern.col,dotProduct_zero]
      rcases TorsionLaws.nonvanishing 0 with h|h
      · exact ⟨(thetaFn 0 ^ 2)⁻¹,0, by rw [zero_mul,add_zero]; exact inv_mul_cancel₀ (pow_ne_zero 2 h)⟩
      · exact ⟨0,_, by rw [zero_mul,zero_add]; exact inv_mul_cancel₀ h⟩
    all_goals rw [add_sub_cancel_left]; exact rowPair_mem ..

private def vacuum (D : C) : Still Empty D :=
  let t : Tide D := Tide.basin ∅ (by simp)
  ⟨t,(post _).map (Algebra.ofId _ _)⟩

private def blankUnit : Platen Empty (tUnit C) where
  D := tUnit C
  J := Unit
  B _ := tUnit C
  cut := ⟨fun _ => aid _,fun _ => aid _, by simp, by simp, fun h => by simpa using h ()⟩
  first _ := aid _
  x _ := vacuum _
  y _ := vacuum _

lemma Stock.unit [Abel C] [Measured C] [TensorMeasured C] :
    Stock (fun _ : Platen Empty (tUnit C) => True) := by
  intro F I _ S
  refine ⟨blankUnit, ?_, ?_, trivial, fun i j => ?_⟩
  · simp [blankUnit]
  · simp [blankUnit]
  · simp [blankUnit]
    exact le_rfl

end Platen

end OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval
