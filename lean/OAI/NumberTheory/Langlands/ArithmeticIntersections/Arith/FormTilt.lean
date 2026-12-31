module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TiltBonus
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form.FormMetricDegree

/-!
# Continuity of tilted suprema in the form
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped NNReal Ac
open Filter Topology

variable {R : Arith} {P : R.G} {L M : Form P} (J : List (ℝ≥0 × Sb P)) (x : ℝ)

theorem Bundle.tiltSup_form (A : R.Bundle) (I : List (ℝ≥0 × A.Cut)) :
    A.form.rep.tiltSup I x = A.tiltSup I x := by
  rw [tiltSup_eq_bonus, tiltSup_eq_bonus]
  exact iSup_congr fun _ => congrArg (· + _) (A.d_form _)

namespace Form

theorem tiltSup_le_add (h : edist L M < ⊤) :
    L.rep.tiltSup J x ≤ M.rep.tiltSup J x + (edist L M).toReal := by
  rw [Bundle.tiltSup_eq_bonus, Bundle.tiltSup_eq_bonus]
  refine iSup_le fun U => ?_
  calc
    _ ≤ M.d U + (L.pole M (aid P)).toReal + (L.rep.bonus J x U) :=
          add_le_add (d_le_add_pole h _) le_rfl
    _ ≤ _ := by
      rw [add_right_comm]
      exact add_le_add (le_iSup (fun U => M.d U + L.rep.bonus J x U) U)
        (EReal.coe_le_coe_iff.mpr (ENNReal.toReal_mono h.ne (pole_aid_le_edist ..)))



theorem continuous_tiltSup : Continuous (fun L : Form P => L.rep.tiltSup J x) := by
  rw [continuous_iff_continuousAt]
  intro L
  let y := L.rep.tiltSup J x
  have he : Tendsto (fun M => edist M L) (𝓝 L) (𝓝 0) := by
    simpa using (continuous_id.edist (continuous_const (y := L))).tendsto L
  have he' : Tendsto (fun M => ((edist M L).toReal : EReal)) (𝓝 L) (𝓝 0) := by
    simpa using EReal.tendsto_coe.mpr ((ENNReal.continuousAt_toReal (by simp)).tendsto.comp he)
  have ht {f : Form P → EReal} (hf : Tendsto f (𝓝 L) (𝓝 0)) :
      Tendsto (fun M => y + f M) (𝓝 L) (𝓝 y) := by
    simpa [Function.comp_def] using (EReal.continuousAt_add (p := (y,0)) (by simp) (by simp)).tendsto.comp
      (tendsto_const_nhds.prodMk_nhds hf)
  have hm := he'.neg
  rw [neg_zero] at hm
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (ht hm) (ht he') ?_ ?_ <;>
    filter_upwards [he.eventually (gt_mem_nhds (by simp : (0 : ENNReal) < ⊤))] with M h
  · apply EReal.sub_le_of_le_add
    rw [edist_comm] at *
    exact tiltSup_le_add J x h
  · exact tiltSup_le_add J x h

end Form
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
