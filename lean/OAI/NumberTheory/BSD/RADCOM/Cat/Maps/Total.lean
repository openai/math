module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.PP

/-!
# API for total maps of sheets

Totality variants (suffix T); fewer hypotheses at use site.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Map

variable {C D : Sheet} (F : C.Map D) [F.Total]
variable {X Y : C.Ob} {U V : C.Cut} {f g : C.Arr}

theorem arr_idT (X : C.Ob) : F.arr X.id = (F.ob X).id :=
  F.arr_id (F.dom_all _)

theorem arr_addT (p : f.Par g) : F.arr (f + g) = F.arr f + F.arr g :=
  F.arr_add p (F.dom_all _) (F.dom_all _)

theorem arr_compT (m : f.tgt = g.src) : F.arr (g ⊚ f) = F.arr g ⊚ F.arr f :=
  F.arr_comp m (F.dom_all _) (F.dom_all _) (F.dom_all _)

theorem arr_zeroT (X : C.Ob) (Y : C.Ob) : F.arr (X.zero Y) = (F.ob X).zero (F.ob Y) :=
  F.arr_zero (F.dom_all _) (F.dom_all _)

theorem arr_negT (f : C.Arr) : F.arr (-f) = -F.arr f :=
  F.arr_neg (F.dom_all _) (F.dom_all _)

theorem arr_subT (p : f.Par g) : F.arr (f - g) = F.arr f - F.arr g :=
  F.arr_sub p (F.dom_all _) (F.dom_all _)

theorem iso_arrT (i : f.Iso) : (F.arr f).Iso :=
  F.iso_arr i (F.dom_all _)

theorem arr_invT (i : f.Iso) : F.arr f.inv = (F.arr f).inv :=
  F.arr_inv i (F.dom_all _)

theorem addator_inlT (X : C.Ob) (Y : C.Ob) :
    F.addator X Y ⊚ F.arr (X.inl Y) = (F.ob X).inl (F.ob Y) :=
  F.addator_inl (F.dom_all _) (F.dom_all _)

theorem addator_inrT (X : C.Ob) (Y : C.Ob) :
    F.addator X Y ⊚ F.arr (X.inr Y) = (F.ob X).inr (F.ob Y) :=
  F.addator_inr (F.dom_all _) (F.dom_all _)

theorem iso_addatorT (X : C.Ob) (Y : C.Ob) : (F.addator X Y).Iso :=
  F.iso_addator (F.dom_all _) (F.dom_all _)

theorem exact_arrT [F.MidExact] (h : Exact f g) : Exact (F.arr f) (F.arr g) :=
  F.exact_arr h (F.dom_all _) (F.dom_all _) (F.dom_all _)

theorem shortExact_arrT [F.ExactOn] (h : ShortExact f g) : ShortExact (F.arr f) (F.arr g) :=
  F.shortExact_arr h (F.dom_all _) (F.dom_all _) (F.dom_all _)

theorem mono_arrT [F.MidExact] (h : f.Mono) : (F.arr f).Mono :=
  F.mono_arr h (F.dom_all _) (F.dom_all _)

theorem epi_arrT [F.MidExact] (h : f.Epi) : (F.arr f).Epi :=
  F.epi_arr h (F.dom_all _) (F.dom_all _)

section
variable [F.StrictAdd]

theorem arr_fstT (X : C.Ob) (Y : C.Ob) : F.arr (X.fst Y) = (F.ob X).fst (F.ob Y) :=
  F.arr_fst (F.dom_all _) (F.dom_all _)

theorem arr_sndT (X : C.Ob) (Y : C.Ob) : F.arr (X.snd Y) = (F.ob X).snd (F.ob Y) :=
  F.arr_snd (F.dom_all _) (F.dom_all _)

theorem addator_eq_idT (X : C.Ob) (Y : C.Ob) : F.addator X Y = (F.ob X ⊞ F.ob Y).id :=
  F.addator_eq_id (F.dom_all _) (F.dom_all _)

theorem ob_plusT (X : C.Ob) (Y : C.Ob) : F.ob (X ⊞ Y) = F.ob X ⊞ F.ob Y :=
  F.ob_plus (F.dom_all _) (F.dom_all _)

theorem arr_inlT (X : C.Ob) (Y : C.Ob) : F.arr (X.inl Y) = (F.ob X).inl (F.ob Y) :=
  F.arr_inl (F.dom_all _) (F.dom_all _)

theorem arr_inrT (X : C.Ob) (Y : C.Ob) : F.arr (X.inr Y) = (F.ob X).inr (F.ob Y) :=
  F.arr_inr (F.dom_all _) (F.dom_all _)

end

variable [F.PP]

theorem cut_fullT (X : C.Ob) : F.cut X.full = (F.ob X).full :=
  F.cut_full (F.dom_all _)

theorem cut_le_fullT (u : U ≤ X.full) : F.cut U ≤ (F.ob X).full :=
  F.cut_le_full (F.dom_all _) u

theorem cut_le_srcT (u : U ≤ f.src.full) : F.cut U ≤ (F.arr f).src.full :=
  F.cut_le_src (F.dom_all _) u

theorem cut_le_tgtT (u : U ≤ f.tgt.full) : F.cut U ≤ (F.arr f).tgt.full :=
  F.cut_le_tgt (F.dom_all _) u

theorem cut_infT (u : U ≤ X.full) (v : V ≤ X.full) : F.cut (U ⊓ V) = F.cut U ⊓ F.cut V :=
  F.cut_inf (F.dom_all _) u v

theorem cut_mapT (u : U ≤ f.src.full) : F.cut (f.map U) = (F.arr f).map (F.cut U) :=
  F.cut_map (F.dom_all _) (F.dom_all _) u

theorem cut_comapT (u : U ≤ f.tgt.full) : F.cut (f.comap U) = (F.arr f).comap (F.cut U) :=
  F.cut_comap (F.dom_all _) (F.dom_all _) u

theorem cut_imT (f : C.Arr) : F.cut f.im = (F.arr f).im :=
  F.cut_im (F.dom_all _) (F.dom_all _)

theorem cut_kerT (f : C.Arr) : F.cut f.ker = (F.arr f).ker :=
  F.cut_ker (F.dom_all _) (F.dom_all _)

theorem link_cutT (u : U ≤ X.full) : (F.link X).cut U = F.cut U :=
  F.link_cut (F.dom_all _) u

theorem addator_boxT (u : U ≤ X.full) (v : V ≤ Y.full) :
    (F.addator X Y).map (F.cut (X.box Y U V)) = (F.ob X).box (F.ob Y) (F.cut U) (F.cut V) :=
  F.addator_box (F.dom_all _) (F.dom_all _) u v

theorem addator_graphT (f : C.Arr) : (F.addator f.src f.tgt).map (F.cut f.graph) = (F.arr f).graph :=
  F.addator_graph (F.dom_all _) (F.dom_all _)

variable [F.StrictAdd]

theorem cut_boxT (u : U ≤ X.full) (v : V ≤ Y.full) :
    F.cut (X.box Y U V) = (F.ob X).box (F.ob Y) (F.cut U) (F.cut V) :=
  F.cut_box (F.dom_all _) (F.dom_all _) u v

theorem cut_graphT (f : C.Arr) : F.cut f.graph = (F.arr f).graph :=
  F.cut_graph (F.dom_all _) (F.dom_all _)

end OAI.NumberTheory.BSD.RADCOM.Sheet.Map
