module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Columns
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.ElementOver
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Over

/-! Support of the unit and Betti marking columns. -/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD
open P4 P4.Wide P4.Ribbon

namespace P4.Ribbon

variable {C : Context} {X : Ribbon}

lemma unitIn_over (hx : X.Valid C) (q : ℝ) :
    (res C (X.tag 1) (X.prim .unit q)).Over (C.inBlock (X.axes C)) :=
  unary_over hx (unitIn_unary q) (unit_eqv _)

lemma unitOut_over (hx : X.Valid C) (q : ℝ) :
    (res C (X.prim .unit q) (X.tag 1)).Over (C.inBlock (X.axes C)) :=
  unary_over hx (unitOut_unary q) (unit_eqv _)
end P4.Ribbon

namespace P3.Raw.Sheet
variable {C : Context} {X : Ribbon}

private lemma scalar_over (D : Sheet C) (hx : X.Valid C) (e : X.base = D) :
    (D.spark (X.tag 1)).Over (C.inBlock (X.axes C)) := by
  obtain ⟨a,h,h'⟩ := ((X.tag 1).wide C).exists_high_ge 0
  exact .of_one_app (Ribbon.Valid.frame_over (C := C) (hx.tag 1)) h ((D.spark_bound _).mono h')
    (spark_over (grants_tag hx e) h h')

lemma white_over (D : Sheet C) (hx : X.Valid C) (e : X.base = D) (q : ℝ) :
    (D.white X q).Over (C.inBlock (X.axes C)) :=
  (scalar_over D hx e).map (unitIn_over hx q) (Ribbon.Valid.frame_over (C := C) (hx.tag _))

end P3.Raw.Sheet

namespace P4.Marking
open P3.Raw
variable {C : Context} {X : Ribbon}
variable {Y : Primary} (B : Marking Y)

lemma s_over (hx : X.Valid C) :
    (arrow C (X.tag 1) (X.betti B.E.obj) B.s).Over (C.inBlock (X.axes C)) :=
  unary_arrow_over hx (.kIn (B := .template B.E.obj) B.E.obj.kTrivial_template 0 .one B.s)
    B.equivariant_s

lemma globalInk_over (D : Sheet C) (hx : X.Valid C) (e : X.base = D) :
    (B.globalInk D X).Over (C.inBlock (X.axes C)) :=
  (Sheet.scalar_over D hx e).map (B.s_over hx) (Ribbon.Valid.frame_over (C := C) (hx.tag _))

lemma ink_over (D : Sheet C) (hx : X.Valid C) (e : X.base = D) :
    (B.ink D X).Over (C.inBlock (X.axes C)) :=
  (B.globalInk_over D hx e).view (Ribbon.Valid.frame_over (C := C) (hx.tag _)) _

lemma inkAt_over (D : Sheet C) (hx : X.Valid C) (e : X.base = D) (q : ℝ) :
    (B.inkAt D X q).Over (C.inBlock (X.axes C)) :=
  (B.ink_over D hx e).map (bettiIn_over hx B.E q) ((Ribbon.Valid.frame_over (C := C) (hx.tag _)).band _)

end P4.Marking
end OAI.NumberTheory.BirchSwinnertonDyer.BSD
