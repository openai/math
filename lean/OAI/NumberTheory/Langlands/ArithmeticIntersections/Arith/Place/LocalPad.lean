module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.LocalSystem
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormScales
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DescentForm
public import OAI.NumberTheory.Langlands.PadDefs
import OAI.NumberTheory.Langlands.GenericPad
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form.FormMetric
import OAI.NumberTheory.Langlands.LMS.PadChop

/-! # Descent through neutral padding at a place -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place

variable {R : Arith} {v : R.Place}

private theorem finite_near {X : R.G} {M N : Form X} (h : v.Near M N) :
    edist N M < ⊤ := by
  obtain ⟨_,b,_,hb⟩ := h
  refine Form.edist_lt_of_common_upper
    (hb.trans (Form.shift_mono v le_rfl (le_max_left b 0))) ?_
  simpa using Form.shift_mono v (L := M) le_rfl (le_max_right b 0)

private theorem near_descend [FormScales R] {A B : Row R.B} (x : v.Lat (A * B).bdl)
    {M : Form A.bdl.gen} (hm : M.tensor B.bdl.form = x.form) :
    v.Near A.bdl.form M := by
  obtain ⟨a,b,ha,hb⟩ := x.near
  refine ⟨a,b, ?_, ?_⟩ <;>
    rw [← Form.le_tRight_iff B.dim_pos _ _ B.bdl.form, hm, Form.shift_tensor,Bundle.tensor_form]
  · exact ha
  · exact hb

theorem system_pad [FormScales R] [LMS.CompletionTheory.{0}] [Complete R]
    (h : R.DescendsForms) (v : R.Place) (A B : Row R.B) (hb : B.bdl.Neutral) :
    v.system.Pad A B := by
  apply LMS.pad_of_bounded
  intro x hx e
  obtain ⟨x,rfl⟩ := (exists_pt_iff x).mpr hx
  have he : ReplicaForm (P := A.bdl.gen) B.bdl.form x.form := by
    rw [← Lat.pt_zero,Lat.mul_pt,Lat.act_pt,Lat.pt_inj] at e
    rw [ReplicaForm,← padFlip_gen]
    exact congrArg Lat.form e
  have hf : edist x.form (A.bdl.form.tensor B.bdl.form) < ⊤ := by
    rw [Bundle.tensor_form]
    exact finite_near x.near
  obtain ⟨M,_,hm⟩ := h A.bdl B.bdl hb B.dim_pos _ hf he
  let y : v.Lat A.bdl := ⟨M, near_descend x hm⟩
  refine ⟨y.pt,?_⟩
  rw [← Lat.pt_zero,Lat.mul_pt,Lat.pt_inj]
  exact Lat.form_injective hm.symm

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place
