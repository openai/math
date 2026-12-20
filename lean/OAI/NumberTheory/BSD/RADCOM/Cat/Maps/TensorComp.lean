module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Tensor
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Sub

/-!
# Composition and rectangles for symmetric monoidal maps

Inclusion of a tensor domain; composite structure, strictness
instances. Also rectangle product transport and automatic
compatibility in regular source with domain closed under subobjects.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet

open Arr Ob
variable {C D E : Sheet} [C.Tensor] [D.Tensor] [E.Tensor]

/-- Predicate closed under tensor unit and product. -/
class TensorDomain (P : C.Ob → Prop) : Prop where
  one : P 1
  mul {X Y} : P X → P Y → P (X * Y)

instance : TensorDomain (C := C) (fun _ => True) := ⟨trivial, fun _ _ => trivial⟩
instance (F : C.Map D) [F.Sym] : TensorDomain F.Dom := ⟨F.dom_one, F.dom_mul⟩

namespace Map

section
variable (P : C.Ob → Prop) [AdditiveDomain P] [TensorDomain P]

instance : (inclusion P).Sym where
  dom_one := TensorDomain.one (P := P)
  dom_mul := TensorDomain.mul (P := P)
  unit := 1
  split X Y := (X * Y).id
  unit_on := by wt
  split_on _ _ := by wt
  unit_iso := by wt
  split_iso _ _ _ _ := by wt
  split_one_mul _ _ := by simp
  split_mul_one _ _ := by simp
  split_assoc _ _ _ _ _ _ := by simp [← id_mul, mul_assoc]
  natural _ _ _ _ _ _ := by simp
  swap _ _ _ _ := by simp

@[simp] theorem inclusion_unit : (inclusion P).unit = 1 := rfl
@[simp] theorem inclusion_split (X Y) : (inclusion P).split X Y = (X * Y).id := rfl

instance : (inclusion P).StrictMul where
  unit_one := rfl
  split_id _ _ _ _ := rfl

omit [TensorDomain P] in
instance [C.Tag] : (inclusion P).StrictTag where
  enter _ _ _ := rfl

instance [C.Tag] [C.Ab] : (inclusion P).Strict where

instance [C.Rectangle] : (inclusion P).Rect where
  split_cut _ _ _ _ _ _ _ _ := by
    simp only [inclusion_split, inclusion_cut]
    rwₒ [map_id, inf_eq_left.mpr]

end

variable {X Y : C.Ob}

section
variable (G : D.Map E) (F : C.Map D) [F.Sym] [G.Sym]

@[local wt] private theorem dom_ob_one : G.Dom (F.ob 1) := by
  simpa using (G.dom_iso_iff F.iso_unit).mpr (by wt)

@[local wt] private theorem dom_ob_mul (d : (G.comp F).Dom X) (e : (G.comp F).Dom Y) :
    G.Dom (F.ob (X * Y)) := by
  simpa using (G.dom_iso_iff (F.iso_split d.1 e.1)).mpr (by wt)

private theorem unit_link :
    G.unit ⊚ G.arr F.unit = (G.link (F.ob 1)).arr 1 F.unit := by
  symm
  apply Link.arr_eq _ _ (by wt) (by wt)
  rwₒ [iso_link, comp_id, Link.iso_one]

private theorem split_link (d : (G.comp F).Dom X) (e : (G.comp F).Dom Y) :
    G.split (F.ob X) (F.ob Y) ⊚ G.arr (F.split X Y) =
    (G.link (F.ob (X * Y))).arr (G.link (F.ob X) * G.link (F.ob Y)) (F.split X Y) := by
  symm
  apply Link.arr_eq _ _ (by wt) (by wt)
  rwₒ [iso_link, comp_id, iso_mul_link]

omit [C.Tensor] [D.Tensor] [E.Tensor] [F.Sym] [G.Sym] in
private theorem comp_id_link_aux (d : (G.comp F).Dom X) :
    ((G.comp F).ob X).id = (G.link (F.ob X)).arr (G.link (F.ob X)) (F.ob X).id := by
  rwₒ [Link.arr_id_of, tgt_link, comp_ob]

instance : (G.comp F).Sym where
  dom_one := by wt
  dom_mul _ _ := by wt
  unit := G.unit ⊚ G.arr F.unit
  split X Y := G.split (F.ob X) (F.ob Y) ⊚ G.arr (F.split X Y)
  unit_on := by wt
  split_on _ _ := by wt
  unit_iso := by wt
  split_iso _ _ _ _ := by wt
  split_one_mul _ _ := by
    rwₒ [unit_link, comp_id_link_aux, ← Link.arr_mul, split_link, ← Link.arr_comp,
      split_one_mul, one_mul, one_mul]
  split_mul_one _ _ := by
    rwₒ [unit_link, comp_id_link_aux, ← Link.arr_mul, split_link, ← Link.arr_comp,
      split_mul_one, mul_one, mul_one]
  split_assoc _ _ _ _ _ _ := by
    rwₒ [split_link, split_link, split_link, split_link, comp_id_link_aux, comp_id_link_aux,
      ← Link.arr_mul, ← Link.arr_mul, ← Link.arr_comp, ← Link.arr_comp,
      split_assoc, mul_assoc, mul_assoc]
  natural _ _ _ _ _ _ := by
    rwₒ [comp_arr, comp_arr, comp_arr, ← comp_assoc, G.split_nat_src, tgt_arr, tgt_arr,
      comp_assoc, comp_assoc, ← G.arr_comp, ← G.arr_comp, F.split_nat]
  swap _ _ _ _ := by
    rwₒ [comp_ob, comp_ob, comp_arr, ← comp_assoc, G.split_swap, comp_assoc, comp_assoc,
      ← G.arr_comp, ← G.arr_comp, F.split_swap]

theorem comp_unit : (G.comp F).unit = G.unit ⊚ G.arr F.unit := rfl
theorem comp_split (X Y) :
    (G.comp F).split X Y = G.split (F.ob X) (F.ob Y) ⊚ G.arr (F.split X Y) := rfl

instance [F.StrictMul] [G.StrictMul] : (G.comp F).StrictMul where
  unit_one := by rwₒ [comp_unit, unit_eq_one, unit_eq_one, arr_one, comp_one]
  split_id _ _ d e := by
    rw [comp_split, F.split_id d.1 e.1, G.split_id d.2 e.2,
      G.arr_id (G.dom_mul d.2 e.2), G.ob_mul d.2 e.2, id_comp (tgt_id _)]
    rfl

omit [F.Sym] [G.Sym] in
instance [C.Tag] [D.Tag] [E.Tag] [F.StrictTag] [G.StrictTag] :
    (G.comp F).StrictTag where
  enter _ _ _ := by rwₒ [comp_arr, F.arr_enter, G.arr_enter, comp_ob]

instance [C.Tag] [D.Tag] [E.Tag] [C.Ab] [D.Ab] [E.Ab]
    [F.PP] [G.PP] [F.Strict] [G.Strict] : (G.comp F).Strict where

end

/-! ## Rectangle compatibility -/

variable [C.Rectangle] [D.Rectangle] (F : C.Map D) [F.Sym] [F.PP] {U V : C.Cut}

theorem split_cut [F.Rect] (d : F.Dom X) (e : F.Dom Y)
    (u : U ≤ X.full) (v : V ≤ Y.full) :
    (F.split X Y).map (F.cut (U * V)) = F.cut U * F.cut V :=
  Rect.split_cut _ _ d e _ _ u v

theorem unit_cut : F.unit.map (F.cut 1) = 1 := by
  rwₒ [← full_one, cut_full, map_full, Epi.im, tgt_unit, full_one]

namespace Link
variable {F}

theorem cut_one : (1 : F.Link).cut 1 = 1 := by
  rwₒ [cut_eq, iso_one, unit_cut]

theorem cut_mul [F.Rect] (l m : F.Link) (u : U ≤ l.src.full) (v : V ≤ m.src.full) :
    (l * m).cut (U * V) = l.cut U * m.cut V := by
  rwₒ [cut_eq, cut_eq, cut_eq, iso_mul, map_comp, split_cut, map_mul_cut]

end Link

theorem cut_one [F.StrictMul] : F.cut 1 = 1 := by
  rwₒ [← full_one, cut_full, ob_one, full_one]

theorem cut_mul_of [F.StrictMul] [F.Rect] (d : F.Dom X) (e : F.Dom Y)
    (u : U ≤ X.full) (v : V ≤ Y.full) :
    F.cut (U * V) = F.cut U * F.cut V := by
  rwₒ [← F.split_cut d e, split_id, ← F.ob_mul, map_id, inf_eq_left.mpr]

/-- For strict total maps, rectangle compatibility holds globally. -/
theorem cut_mul [F.StrictMul] [F.Rect] [F.Total] (U V : C.Cut) :
    F.cut (U * V) = F.cut U * F.cut V := by
  induction U using Cut.induction_sup with
  | sup _ _ h k => rw [Cut.sup_mul_cut, cut_sup, h, k, cut_sup, Cut.sup_mul_cut]
  | single X U u =>
    induction V using Cut.induction_sup with
    | sup _ _ h k => rw [Cut.mul_sup_cut, cut_sup, h, k, cut_sup, Cut.mul_sup_cut]
    | single Y V v => exact F.cut_mul_of (F.dom_all X) (F.dom_all Y) u v

theorem split_cut_im {f g : C.Arr}
    (d : F.Dom f.src) (e : F.Dom f.tgt) (k : F.Dom g.src) (v : F.Dom g.tgt) :
    (F.split f.tgt g.tgt).map (F.cut (f.im * g.im)) = F.cut f.im * F.cut g.im := by
  rwₒ [← im_mul, cut_im, ← im_comp, ← split_nat, Epi.im_comp, im_mul, cut_im, cut_im]

instance (priority := 100) [C.Reg] [F.ClosedSub] : F.Rect where
  split_cut X Y _ _ U V u v := by
    rw [← im_incl u, ← im_incl v]
    simpa only [tgt_incl] using F.split_cut_im (f := X.incl U) (g := Y.incl V)
      (by wt) (by wt) (by wt) (by wt)

instance [E.Rectangle] (G : D.Map E) [G.Sym] [G.PP] [F.Rect] [G.Rect] :
    (G.comp F).Rect where
  split_cut X Y d e U V u v := by
    have k : G.Dom (F.ob (X * Y)) := ((G.comp F).dom_mul d e).2
    have t : F.cut (U * V) ≤ (F.split X Y).src.full := by rw [src_split]; wt
    rwₒ [comp_split, map_comp, comp_cut, ← G.cut_map, F.split_cut, G.split_cut, comp_cut,
      comp_cut]

end Map

end OAI.NumberTheory.BSD.RADCOM.Sheet
