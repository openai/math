module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.TensorComp
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Reflection
public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.RectTemplate

/-!
# Reflection for tensor structures

A total reflecting symmetric monoidal map (e.g. embedding)
transfers exactness hypotheses; likewise for rectangle laws.
Also lifts the rectangle structure itself provided the rectangle
products lift (e.g. embedding). Can be applied after TensorLift.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Map

open Arr Ob
variable {C D : Sheet} [C.Tensor] [D.Tensor] (F : C.Map D)
variable [F.PP] [F.Sym] [F.Total]

section
variable [F.Reflects]

theorem Link.flat_of_tgt {F : C.Map D} [F.PP] [F.Sym] [F.Total] [F.Reflects]
    (l : F.Link) (h : l.tgt.Flat) : l.src.Flat := by
  intro f g ex
  have m := ex.mid
  rwₒ [← Link.exact_arr_iff (F.link f.src * l) (F.link f.tgt * l) (F.link g.tgt * l),
    Link.arr_mul, Link.arr_mul, Link.arr_id]
  exact h (Link.exact_arr _ _ _ (by wt) (by wt) ex)

theorem flat_of_ob {X : C.Ob} (h : (F.ob X).Flat) : X.Flat := by
  simpa using (F.link X).flat_of_tgt (by simpa using h)

include F
theorem reflect_biexact [D.Biexact] : C.Biexact where
  flat _ := F.flat_of_ob (Biexact.flat _)

theorem reflect_rightExact [D.RightExact] : C.RightExact where
  epi X f _ := by
    rwₒ [← Link.epi_arr_iff (F.link f.src * F.link X) (F.link f.tgt * F.link X),
      Link.arr_mul, Link.arr_id_of]
    exact RightExact.epi _ (by wt)
  exact X f g ex e := by
    have m := ex.mid
    rwₒ [← Link.exact_arr_iff (F.link f.src * F.link X)
      (F.link f.tgt * F.link X) (F.link g.tgt * F.link X),
      Link.arr_mul, Link.arr_mul, Link.arr_id_of]
    exact RightExact.exact _ (Link.exact_arr _ _ _ (by wt) (by wt) ex) (by wt)

end

/-! ## Lifting rectangles -/

variable [D.Rectangle]

/-- On each pair of hosts, prescribed rectangle product lifts. -/
class RectLiftable : Prop where
  lift {X Y : C.Ob} {U V : C.Cut} : U ≤ X.full → V ≤ Y.full →
    ∃ W, W ≤ (X * Y).full ∧ F.cut W = (F.split X Y).comap (F.cut U * F.cut V)

instance [F.CutSurj] : F.RectLiftable where
  lift _ _ := F.cut_surj (by wt) (by wt)

instance (priority := 100) [C.Reg] : F.RectLiftable where
  lift {X Y U V} u v := by
    refine ⟨(X.incl U * Y.incl V).im, by wt, ?_⟩
    apply (Mono.map_inj (f := F.split X Y) (by wt)
      (by rw [src_split]; wt) (by wt)).mp
    rwₒ [Epi.map_comap, cut_im, ← im_comp,
      ← F.split_nat_tgt (tgt_incl ..) (tgt_incl ..), Epi.im_comp,
      im_mul, ← cut_im, ← cut_im, im_incl, im_incl]

variable {X Y : C.Ob} {U V : C.Cut}

namespace RectLiftable

def product (X Y : C.Ob) (U V : C.Cut) : C.Cut :=
  F.liftCut (X * Y) ((F.split X Y).comap (F.cut U * F.cut V))

omit [F.Total] in
@[wt] theorem product_le_full (X Y : C.Ob) (U V : C.Cut) :
    product F X Y U V ≤ (X * Y).full := F.liftCut_le_full ..

variable [F.RectLiftable]

theorem split_product (u : U ≤ X.full) (v : V ≤ Y.full) :
    (F.split X Y).map (F.cut (product F X Y U V)) = F.cut U * F.cut V := by
  rwₒ [product, F.cut_liftCut_of_exists (RectLiftable.lift u v), Epi.map_comap]

theorem link_product (l m : F.Link) (x : X = l.src) (y : Y = m.src)
    (u : U ≤ X.full) (v : V ≤ Y.full) :
    (l * m).cut (product F X Y U V) = l.cut U * m.cut V := by
  subst X Y
  rwₒ [Link.cut_eq, Link.cut_eq, Link.cut_eq, Link.iso_mul, map_comp, split_product, map_mul_cut]

variable [F.Reflects]

def template : C.RectTemplate where
  op := product F
  unit {X _} _ := by
    rwₒ [← (F.link X * 1).cut_inj, link_product, Link.cut_full_of, Link.tgt_one,
      full_one, mul_one, mul_one]
  assoc {X Y Z _ _ _} _ _ _ := by
    rwₒ [← (F.link X * F.link Y * F.link Z).cut_inj,
      link_product, link_product, mul_assoc (F.link X), link_product, link_product, mul_assoc]
  full X Y := by
    rwₒ [← (F.link X * F.link Y).cut_inj, link_product, Link.cut_full_of,
      Link.cut_full_of, Link.cut_full_of, Link.tgt_mul, full_mul]
  sup {X Y _ _ _} _ _ _ := by
    rwₒ [← (F.link X * F.link Y).cut_inj, link_product, Link.cut_sup,
      Link.cut_sup, link_product, link_product, Cut.sup_mul_cut]
  map {f g _ _} _ _ := by
    rwₒ [← (F.link f.tgt * F.link g.tgt).cut_inj,
      Link.cut_map (F.link f.src * F.link g.src), link_product, link_product,
      Link.arr_mul, map_mul_cut, Link.cut_map (F.link f.src), Link.cut_map (F.link g.src)]
  swap {X Y _ _} _ _ := by
    rwₒ [← (F.link Y * F.link X).cut_inj, Link.cut_map (F.link X * F.link Y),
      link_product, link_product, Link.arr_swap_of, map_swap_mul]

end RectLiftable

variable [F.Reflects]

@[instance_reducible] def liftRectangle [F.RectLiftable] : C.Rectangle :=
  (RectLiftable.template F).rectangle

theorem liftRect [F.RectLiftable] : let := F.liftRectangle; F.Rect := by
  let := F.liftRectangle
  constructor
  intro X Y _ _ U V u v
  rw [(RectLiftable.template F).mul_eq u v]
  exact RectLiftable.split_product F u v

/-! ## Reflection of flatness and purity for rectangles -/

variable [C.Rectangle] [F.Rect]
include F

theorem reflect_flatRects [D.FlatRects] : C.FlatRects where
  inf_mul {X Y U V W} _ _ _ := by
    rwₒ [← (F.link X * F.link Y).cut_inj, Link.cut_mul, Link.cut_inf, Link.cut_inf,
      Link.cut_mul, Link.cut_mul]
    exact Cut.inf_mul_cut (Link.cut_le_full ..) (Link.cut_le_full ..) (Link.cut_le_full ..)
  comap_mul {f Y _ _} _ _ := by
    rwₒ [← (F.link f.src * F.link Y).cut_inj,
      Link.cut_mul, Link.cut_comap _ (F.link f.tgt), Link.cut_inf,
      Link.cut_mul, Link.cut_full_of,
      Link.cut_comap _ (F.link f.tgt * F.link Y), Link.cut_mul, Link.arr_mul, Link.arr_id_of]
    rwₒ [comap_mul_cut _ (Link.cut_le_full ..), Link.src_arr]

theorem reflect_pureRects [D.PureRects] : C.PureRects where
  toFlatRects := F.reflect_flatRects
  exchange {X Y U V} _ _ := by
    rwₒ [← (F.link X * F.link Y).cut_inj, Link.cut_inf, Link.cut_mul, Link.cut_mul,
      Link.cut_mul, Link.cut_full_of, Link.cut_full_of]
    exact Cut.exchange (Link.cut_le_full ..) (Link.cut_le_full ..)

end OAI.NumberTheory.BSD.RADCOM.Sheet.Map
