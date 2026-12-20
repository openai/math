module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Abel.MonoCheck

/-!
# Comparison between splitting and extension on generators

Given a strict PP extension H of F along j, we want to put a
compatible symmetric monoidal structure on H. The value of
its splitting is forced on generators by a triangle.
-/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Abel
open Ob Arr Slice

lemma ratio_spec {E : Sheet} {A B C : E.Ob} {a b : E.Arr}
    (ha : a :ₒ A ⟶ B) (hb : b :ₒ A ⟶ C) (ia : a.Iso) (ib : b.Iso) :
    let r := b ⊚ a.inv
    (r :ₒ B ⟶ C) ∧ r.Iso ∧ r ⊚ a = b := by
  have hai := Presentation.on_inv ha
  refine ⟨hb.comp hai, ib.comp ia.inv (hai.tgt.trans hb.src.symm), ?_⟩
  rw [comp_assoc, ia.inv_comp, comp_id (hb.src.trans ha.src.symm)]

variable {C D E : Sheet} [C.Tensor] [D.Tensor] [E.Tensor]
variable {j : C.Map D} [j.PP] [j.Sym]
variable {F : C.Map E} [F.PP] [F.Sym]
variable {H : D.Map E} [H.Total] [H.PP]
variable (h : H.ExtendsAlong j F)

omit [H.Total] in
def cmp (_h : H.ExtendsAlong j F) (X Y : C.Ob) : E.Arr :=
  F.split X Y ⊚ (H.arr (j.split X Y)).inv

lemma cmp_spec {X Y} (dx : j.Dom X) (dy : j.Dom Y) :
    (cmp h X Y :ₒ H.ob (j.ob X * j.ob Y) ⟶ H.ob (j.ob X) * H.ob (j.ob Y)) ∧
    (cmp h X Y).Iso ∧
    cmp h X Y ⊚ H.arr (j.split X Y) = F.split X Y := by
  rw [h.ob _ dx, h.ob _ dy]
  have hh := H.arr_on (j.split_on X Y)
  rw [h.ob _ (j.dom_mul dx dy)] at hh
  exact ratio_spec hh (F.split_on X Y)
    (H.iso_arrT (j.iso_split dx dy)) (F.iso_split (h.dom dx) (h.dom dy))

include h in
lemma unit_choice :
    ∃ u, (u :ₒ H.ob 1 ⟶ 1) ∧ u.Iso ∧ u ⊚ H.arr j.unit = F.unit := by
  have hh := H.arr_on j.unit_on
  rw [h.ob _ j.dom_one] at hh
  exact ⟨_, ratio_spec hh F.unit_on (H.iso_arrT j.iso_unit) F.iso_unit⟩

lemma cmp_nat {a b : C.Arr} (d : j.Dom a.src) (e : j.Dom a.tgt)
    (d' : j.Dom b.src) (e' : j.Dom b.tgt) :
    H.arr (j.arr a) * H.arr (j.arr b) ⊚ cmp h a.src b.src =
    cmp h a.tgt b.tgt ⊚ H.arr (j.arr a * j.arr b) := by
  obtain ⟨on,_,eq⟩ := cmp_spec h d d'
  obtain ⟨_,_,eq'⟩ := cmp_spec h e e'
  apply (H.iso_arrT (j.iso_split d d')).epi.cancel (by wt) (by wt)
  rwₒ [comp_assoc, eq, h.arr _ d e, h.arr _ d' e', comp_assoc, ← H.arr_compT,
    j.split_nat d e d' e', H.arr_compT, ← comp_assoc (cmp h a.tgt b.tgt), eq',
    h.arr (a*b)]
  exact F.split_nat (h.dom d) (h.dom e) (h.dom d') (h.dom e')

section
variable [F.FlatImage] (P : Presentation j)
include h

omit [C.Tensor] [D.Tensor] [j.Sym] [F.Sym]

omit [H.Total] in
lemma image_host_flat : (H.slice P.toSlice).host.Flat := by
  rw [H.host_slice, P.host_eq, h.ob _ P.dom]
  exact flat_ob F (h.dom P.dom)

lemma image_mid_flat : (H.slice P.toSlice).mid.Flat :=
  Map.FlatImage.flat_sub (h.dom P.dom) (by
    rw [← h.ob _ P.dom, ← P.host_eq]
    exact (P.valid.map H).i) (P.valid.map H).mono

lemma image_mul_valid [E.RightExact] (Q : Presentation j) :
    (H.slice P.toSlice * H.slice Q.toSlice).Valid :=
  (P.valid.map H).mul_flat (Q.valid.map H) (image_host_flat h P) (image_mid_flat h Q)

end

variable [C.Rectangle] [D.Rectangle] [E.Rectangle] [j.CutSurj] [j.Rect] [F.Rect]

lemma cmp_cut {X Y} (dx : j.Dom X) (dy : j.Dom Y) {A B}
    (ha : A ≤ (j.ob X).full) (hb : B ≤ (j.ob Y).full) :
    (cmp h X Y).map (H.cut (A * B)) = H.cut A * H.cut B := by
  obtain ⟨U,hu,rfl⟩ := Map.CutSurj.cut_surj X dx A ha
  obtain ⟨V,hv,rfl⟩ := Map.CutSurj.cut_surj Y dy B hb
  rwₒ [← Map.Rect.split_cut X Y dx dy U V hu hv, H.cut_mapT, ← map_comp,
    (cmp_spec h dx dy).2.2, h.cut _ (j.dom_mul dx dy), h.cut _ dx, h.cut _ dy]
  exact Map.Rect.split_cut X Y (h.dom dx) (h.dom dy) U V hu hv

end OAI.NumberTheory.BSD.RADCOM.Sheet.Abel
