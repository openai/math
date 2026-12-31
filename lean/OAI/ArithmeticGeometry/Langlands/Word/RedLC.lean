module

public import OAI.ArithmeticGeometry.Langlands.Word.Red
public import Mathlib.Topology.LocallyConstant.Basic

@[expose] public section
namespace OAI.ArithmeticGeometry.Langlands.Word

open NumberTheory.Langlands
open Filter

variable (K : Type) [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]

lemma isLocallyConstant_red (n : ℕ) : IsLocallyConstant (red (K := K) n) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  by_cases hx : ‖x‖ ≤ 1
  · have hp : 0 < ((resChar K).val : ℝ) := by exact_mod_cast (resChar K).prop.pos
    filter_upwards [(integers.isOpen K).mem_nhds hx,
      Metric.ball_mem_nhds x (inv_pos.mpr (pow_pos hp n))] with y hy hxy
    apply (red_eq hy hx).mpr
    rw [← dist_eq_norm]
    exact le_of_lt hxy
  · filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds (lt_of_not_ge hx)]
      with y hy
    rw [red, red, dite_eq_right (not_le.mpr hy), dite_eq_right hx]

lemma isLocallyConstant_redVec (ι : Type*) [Finite ι] (n : ℕ) :
    IsLocallyConstant (redVec (K := K) (ι := ι) n) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  apply Eventually.mono (eventually_all.mpr
    (fun i => ((isLocallyConstant_red K n).comp_continuous (continuous_apply i)).eventually_eq x))
  exact fun _ => funext

end OAI.ArithmeticGeometry.Langlands.Word
