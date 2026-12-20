module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Total
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Sub

/-!
# Total variants of subobject and quotient API
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Map

variable {C D : Sheet} (F : C.Map D) [F.Total]
variable {X : C.Ob} {U V : C.Cut} {f i : C.Arr}

theorem arr_intoT [F.MidExact] (m : i.Mono) (t : f.tgt = i.tgt) (h : f.im ≤ i.im) :
    F.arr (f.into i) = (F.arr f).into (F.arr i) :=
  F.arr_into m t h (F.dom_all _) (F.dom_all _) (F.dom_all _)

theorem arr_outOfT [F.MidExact] (m : i.Epi) (s : f.src = i.src) (h : i.ker ≤ f.ker) :
    F.arr (f.outOf i) = (F.arr f).outOf (F.arr i) :=
  F.arr_outOf m s h (F.dom_all _) (F.dom_all _) (F.dom_all _)

variable [F.PP]

section
variable [C.Reg] [D.Reg] [F.StrictSub]

theorem arr_inclT (u : U ≤ X.full) : F.arr (X.incl U) = (F.ob X).incl (F.cut U) :=
  F.arr_incl (F.dom_all _) (F.dom_all _) u

theorem ob_subT (u : U ≤ X.full) : F.ob (X.sub U) = (F.ob X).sub (F.cut U) :=
  F.ob_sub (F.dom_all _) (F.dom_all _) u

theorem link_subT (u : U ≤ X.full) : F.link (X.sub U) = (F.link X).sub U :=
  F.link_sub (F.dom_all _) (F.dom_all _) u

end

section
variable [C.Coker] [D.Coker] [F.StrictQuot]

theorem arr_projT (u : U ≤ X.full) : F.arr (X.proj U) = (F.ob X).proj (F.cut U) :=
  F.arr_proj (F.dom_all _) (F.dom_all _) u

theorem ob_quotT (u : U ≤ X.full) : F.ob (X.quot U) = (F.ob X).quot (F.cut U) :=
  F.ob_quot (F.dom_all _) (F.dom_all _) u

theorem link_quotT (u : U ≤ X.full) : F.link (X.quot U) = (F.link X).quot U :=
  F.link_quot (F.dom_all _) (F.dom_all _) u

end

theorem arr_subMapT [C.Reg] [D.Reg] [F.StrictSub] (h : f.map U ≤ V) (u : U ≤ f.src.full) (v : V ≤ f.tgt.full) :
    F.arr (f.subMap U V) = (F.arr f).subMap (F.cut U) (F.cut V) :=
  F.arr_subMap h (F.dom_all _) (F.dom_all _) (F.dom_all _) (F.dom_all _) u v

theorem arr_quotMapT [C.Coker] [D.Coker] [F.StrictQuot] (h : f.map U ≤ V) (u : U ≤ f.src.full) (v : V ≤ f.tgt.full) :
    F.arr (f.quotMap U V) = (F.arr f).quotMap (F.cut U) (F.cut V) :=
  F.arr_quotMap h (F.dom_all _) (F.dom_all _) (F.dom_all _) (F.dom_all _) u v

variable [C.Ab] [D.Ab] [F.StrictSub] [F.StrictQuot]

theorem arr_clsT (u : U ≤ X.full) (v : V ≤ X.full) :
    F.arr (X.cls U V) = (F.ob X).cls (F.cut U) (F.cut V) :=
  F.arr_cls (F.dom_all _) (F.dom_all _) (F.dom_all _) u v

theorem ob_cellT (u : U ≤ X.full) (v : V ≤ X.full) :
    F.ob (X.cell U V) = (F.ob X).cell (F.cut U) (F.cut V) :=
  F.ob_cell (F.dom_all _) (F.dom_all _) (F.dom_all _) u v

theorem link_cellT (U : C.Cut) (v : V ≤ X.full) : F.link (X.cell U V) = (F.link X).cell U V :=
  F.link_cell (F.dom_all _) (F.dom_all _) (F.dom_all _) v

end OAI.NumberTheory.BSD.RADCOM.Sheet.Map
