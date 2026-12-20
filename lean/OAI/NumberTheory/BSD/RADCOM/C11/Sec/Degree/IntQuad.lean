module

import OAI.NumberTheory.BSD.RADCOM.C05.EI.IntProbe
public import OAI.NumberTheory.BSD.RADCOM.C05.EI.Unary
public import OAI.NumberTheory.BSD.RADCOM.C05.EI.FormPos

/-! Integral probe density for the one-block EI setting. -/

public section
namespace OAI.NumberTheory.BSD.RADCOM.C11.QuadInt
open Energy

variable {I : Type} [Fintype I] [DecidableEq I] {β : Beta}

lemma le_of_sq {F G : β.Form I}
    (h : ∀ x : I → ℤ, (β.sq (fun i ↦ x i)).dot F ≤ (β.sq (fun i ↦ x i)).dot G) :
    F ≤ G :=
  Form.le_iff_quad_int.mpr (by simpa only [Beta.sq_dot] using h)

lemma eq_of_sq {F G : β.Form I}
    (h : ∀ x : I → ℤ, (β.sq (fun i ↦ x i)).dot F = (β.sq (fun i ↦ x i)).dot G) :
    F = G :=
  Form.ext_quad_int (by simpa only [Beta.sq_dot] using h)

end OAI.NumberTheory.BSD.RADCOM.C11.QuadInt
