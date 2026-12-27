module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Betti
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Frame
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Band.BandMapTame
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Haven

/-!
# Support of star moves

Supported on spread of union of axes. Mirrors Fits API.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory

namespace BSD.P4.Ribbon

variable {C : Context} {X Y : Ribbon} {v : Place ℚ}

lemma Switch.over (h : Switch X Y) (hx : X.Valid C) (hy : Y.Valid C) :
    (res C X Y).Over (C.inBlock (X.axes C ∪ Y.axes C)) := by
  exact h.haven hx hy

lemma Restrict.over (h : Restrict X Y) (hx : X.Valid C) (hy : Y.Valid C) :
    (res C X Y).Over (C.inBlock (X.axes C ∪ Y.axes C)) :=
  h.switch.over hx hy

lemma Reset.over (h : Reset X Y v) (hx : X.Valid C) (hy : Y.Valid C) :
    (res C X Y).Over (C.inBlock (X.axes C ∪ Y.axes C)) := by
  exact h.haven hx hy

lemma scalar_over (hx : X.Valid C) (hy : Y.Valid C)
    (le : X.star ≤ Y.star) (base : X.base ≤ Y.base) :
    (res C (X.tag 1) (Y.tag 1)).Over (C.inBlock (X.axes C ∪ Y.axes C)) :=
  (Switch.scalar le base).over (hx.tag _) (hy.tag _)

lemma switch_over (hx : X.Valid C) (hy : Y.Valid C)
    (le : X.star ≤ Y.star) (base : X.base ≤ Y.base) {x y}
    (sw : X.star.Switch Y.star x y) :
    (res C (X.tag x) (Y.tag y)).Over (C.inBlock (X.axes C ∪ Y.axes C)) :=
  (Switch.tag le base sw).over (hx.tag _) (hy.tag _)

lemma primary_over (hx : X.Valid C) (hy : Y.Valid C)
    (le : X.star ≤ Y.star) (base : X.base ≤ Y.base)
    {a b} (c : X.star.CanSwitch Y.star a b) (A) :
    (res C (X.prim A a) (Y.prim A b)).Over (C.inBlock (X.axes C ∪ Y.axes C)) :=
  (Switch.primary le base c A).over (hx.tag _) (hy.tag _)

lemma rise_over (hx : X.Valid C) {x y} (r : Wrd.Rise x y) :
    (res C (X.tag x) (X.tag y)).Over (C.inBlock (X.axes C)) :=
  ((Switch.rise X r).over (hx.tag _) (hx.tag _)).mono (C.inBlock_mono (Set.union_subset le_rfl le_rfl))

lemma primary_le_over (hx : X.Valid C) {a b} (le : a ≤ b) (A) :
    (res C (X.prim A a) (X.prim A b)).Over (C.inBlock (X.axes C)) :=
  ((Switch.primary_le X le A).over (hx.tag _) (hx.tag _)).mono (C.inBlock_mono (Set.union_subset le_rfl le_rfl))

lemma unary_paint_over (hx : X.Valid C) {x y : Wrd Unit} {f} (h : Wrd.Unary x y f) :
    (paint C (X.tag x) (X.tag y) f).Over (C.inBlock (X.axes C)) := by
  exact unary_paint_haven hx h

variable {A : Primary}

lemma unary_arrow_over (hx : X.Valid C) {x y : Wrd Unit}
    {f} (h : Wrd.Unary x y f) (e : x.coeff.IsEquivariant y.coeff f) :
    (arrow C (X.tag x) (X.tag y) f).Over (C.inBlock (X.axes C)) := by
  rw [← paint_eq_arrow (X := X.tag x) (Y := X.tag y) rfl e]
  exact unary_paint_over hx h

lemma unary_over (hx : X.Valid C) {x y : Wrd Unit}
    (h : Wrd.Unary x y (align _ _))
    (e : x.coeff.IsEquivariant y.coeff (align _ _)) :
    (res C (X.tag x) (X.tag y)).Over (C.inBlock (X.axes C)) :=
  unary_arrow_over hx h e

lemma primary_arrow_over (hx : X.Valid C) {A B : Primary}
    (f : A.obj ⟶ B.obj) (c) :
    (arrow C (X.prim A c) (X.prim B c) f.matrix).Over (C.inBlock (X.axes C)) :=
  unary_arrow_over hx (.primary f c) f.isEquivariant

lemma base_arrow_over (hx : X.Valid C) {a b : Shape} (f : Matrix b a ℤ) :
    (arrow C (X.tag (.base a)) (X.tag (.base b)) f).Over (C.inBlock (X.axes C)) :=
  unary_arrow_over hx (.base f) fun _ _ => (Matrix.one_mul _).trans (Matrix.mul_one _).symm

lemma ktrivial_over (hx : X.Valid C) (k : A.obj.KTrivial) (a b) :
    (res C (X.prim A a) (X.prim A b)).Over (C.inBlock (X.axes C)) :=
  unary_over hx (.kTrivial k k a b _)
    (by
      change A.obj.IsEquivariant A.obj (align _ _)
      rw [align_self]; exact Coeff.Hom.isEquivariant (𝟙 A.obj))

lemma ktrivial_switch_over (hx : X.Valid C) (hy : Y.Valid C)
    (le : X.star ≤ Y.star) (base : X.base ≤ Y.base) (k : A.obj.KTrivial) (a b) :
    (res C (X.prim A a) (Y.prim A b)).Over (C.inBlock (X.axes C ∪ Y.axes C)) := by
  obtain ⟨c,hc⟩ := (hy.arithmetic.switch_eventually le a).exists
  rw [← (primary_link hx hy le base hc A).comp (ktrivial_link hy k c b)]
  exact (primary_over hx hy le base hc A).comp
    ((ktrivial_over hy k c b).mono (C.inBlock_mono Set.subset_union_right))
    ((Valid.frame_over (C := C) (hx.tag _)).mono (C.inBlock_mono Set.subset_union_left))
    ((Valid.frame_over (C := C) (hy.tag _)).mono (C.inBlock_mono Set.subset_union_right))

lemma betti_over (hx : X.Valid C) (hy : Y.Valid C)
    (le : X.star ≤ Y.star) (base : X.base ≤ Y.base) (A : Coeff) :
    (res C (X.betti A) (Y.betti A)).Over (C.inBlock (X.axes C ∪ Y.axes C)) :=
  ktrivial_switch_over hx hy le base A.kTrivial_template 0 0

lemma betti_arrow_over (hx : X.Valid C) (A B : Coeff) {f : Matrix B.ι A.ι ℤ}
    (e : B.conj * f = f * A.conj) :
    (arrow C (X.betti A) (X.betti B) f).Over (C.inBlock (X.axes C)) :=
  unary_arrow_over hx (.kTrivial (A := .template A) (B := .template B)
    A.kTrivial_template B.kTrivial_template 0 0 f)
    (A.kTrivial_template.isEquivariant B.kTrivial_template e)

lemma bettiRow_over (hx : X.Valid C) (A i) : (bettiRow C X A i).Over (C.inBlock (X.axes C)) :=
  unary_paint_over hx (.kOut (A := .template A) A.kTrivial_template 0 .one _)

lemma bettiCol_over (hx : X.Valid C) (A i) : (bettiCol C X A i).Over (C.inBlock (X.axes C)) :=
  unary_paint_over hx (.kIn (B := .template A) A.kTrivial_template 0 .one _)

lemma bettiOut_over (hx : X.Valid C) (A c) :
    (bres C (X.prim A c) (X.betti A.obj)).Over (C.inBlock (X.axes C)) := by
  exact (betti_haven hx A c).1

lemma bettiIn_over (hx : X.Valid C) (A : Primary) (c) :
    (bres C (X.betti A.obj) (X.prim A c)).Over (C.inBlock (X.axes C)) := by
  exact (betti_haven hx A c).2

private lemma bcomp_over (hx : X.Valid C) {x y z : Wrd Unit}
    {f : (X.tag x).arch C ⟶ (X.tag y).arch C}
    {g : (X.tag y).arch C ⟶ (X.tag z).arch C}
    (hf : f.Over (C.inBlock (X.axes C))) (hg : g.Over (C.inBlock (X.axes C)))
    (ef : f.Fits 1) (eg : g.Fits 1) :
    Wide.Band.Hom.Over (f ≫ g) (C.inBlock (X.axes C)) := by
  let H u : (((X.tag u).frame C).band (.infinite ratInf)).Over (C.inBlock (X.axes C)) :=
    (Valid.frame_over (C := C) (hx.tag u)).band _
  exact (hf.tame.comp hg.tame (H x).tame (H z).tame (.one (fun _ : Unit => 0)) (.one _)
    (fun _ => ef) (fun _ => eg)).over ()

lemma betaRow_over (hx : X.Valid C) (A c i) : (betaRow C X A c i).Over (C.inBlock (X.axes C)) :=
  bcomp_over hx (bettiOut_over hx A c) ((bettiRow_over hx A.obj i).localMap _)
    (bettiOut_fits hx A c) (bettiRow_fits hx A.obj i _)

lemma betaCol_over (hx : X.Valid C) (A c i) : (betaCol C X A c i).Over (C.inBlock (X.axes C)) :=
  bcomp_over hx ((bettiCol_over hx A.obj i).localMap _) (bettiIn_over hx A c)
    (bettiCol_fits hx A.obj i _) (bettiIn_fits hx A c)

end BSD.P4.Ribbon

end OAI.NumberTheory.BirchSwinnertonDyer
