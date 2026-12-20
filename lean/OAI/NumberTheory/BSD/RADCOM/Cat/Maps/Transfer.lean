module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.TransLink
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Reflection

/-!
# Transferring properties along isomorphism and composition

Most properties transfer backwards along `Trans.IsIso`, which allows
the target to have larger domain. A second group of lemmas cancels
properties of composites along embeddings.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Map

open Ob Arr
variable {C D E : Sheet} {F G : C.Map D}
variable {X Y : C.Ob} {f : C.Arr} {U : C.Cut}

section
variable [F.Full] [F.Faithful]

namespace Link

theorem iso_arr_iff_full (l m : F.Link) (t : f :ₒ l.src ⟶ m.src) :
    (l.arr m f).Iso ↔ f.Iso := by
  refine ⟨fun i => ?_, l.iso_arr m t⟩
  obtain ⟨g, s, e⟩ := m.arr_surj l (g := (l.arr m f).inv) (by wt)
  constructor
  · apply mono_of_left_inv (g := g)
    rwₒ [← l.arr_inj l, arr_comp _ m, e, i.inv_comp, arr_id_of, src_arr]
  · apply epi_of_right_inv (g := g)
    rwₒ [← m.arr_inj m, arr_comp _ l, e, i.comp_inv, arr_id_of, tgt_arr]

end Link

variable (F) in
theorem iso_arr_iff_full (d : F.Dom f.src) (e : F.Dom f.tgt) :
    (F.arr f).Iso ↔ f.Iso := by
  rwₒ [← F.link_arr f.on_self, Link.iso_arr_iff_full]
end

namespace Trans.IsIso

variable {η : F.Trans G} (i : η.IsIso)

/-- A G-model on F's output. -/
def model (_i : η.IsIso) (X : C.Ob) : G.Link :=
  η.send (F.link X)

theorem rel_model (X : C.Ob) : η.Rel (F.link X) (i.model X) :=
  i.rel_send _

@[wt] theorem src_model (d : F.Dom X) : (i.model X).src = X :=
  ((i.rel_model X).src.symm).trans (F.src_link d)
@[wt] theorem tgt_model (d : F.Dom X) : (i.model X).tgt = F.ob X :=
  ((i.rel_model X).tgt.symm).trans (F.tgt_link d)

theorem model_arr (t : f :ₒ X ⟶ Y) (d : F.Dom X) (e : F.Dom Y) :
    (i.model X).arr (i.model Y) f = F.arr f := by
  rwₒ [← (i.rel_model X).arr (i.rel_model Y), F.link_arr t]

theorem model_cut [F.PP] [G.PP] (r : η.Respects) (d : F.Dom X)
    (u : U ≤ X.full) : (i.model X).cut U = F.cut U := by
  rwₒ [← (i.rel_model X).cut r, F.link_cut]

include i

theorem faithful [G.Faithful] : F.Faithful where
  inj {f g} _ _ _ _ := by
    rwₒ [← (i.model f.src).arr_inj (i.model f.tgt), model_arr, model_arr]
    assumption

theorem full [G.Full] : F.Full where
  surj X Y d e g t := by
    obtain ⟨f, s, h⟩ := (i.model X).arr_surj (i.model Y) (g := g) (by wt)
    rwₒ [model_arr] at h
    exact ⟨f, by wt, h⟩

theorem essSurj [G.EssSurj] (dom : ∀ X, G.Dom X → F.Dom X) : F.EssSurj where
  ess_surj Y := by
    obtain ⟨m, e⟩ := EssSurj.ess_surj (F := G) Y
    exact ⟨_, (i.rel_pull (dom _ m.dom)).tgt.trans e⟩

theorem exactOn [G.ExactOn] : F.ExactOn where
  short {f g} h d e k := by
    have := h.mid.symm
    have := (i.model f.src).shortExact_arr (i.model f.tgt) (i.model g.tgt)
      (by wt) (by wt) h
    rwₒ [model_arr, model_arr] at this
    exact this

theorem midExact [G.MidExact] : F.MidExact where
  mid {f g} h d e k := by
    have := h.mid.symm
    have := (i.model f.src).exact_arr (i.model f.tgt) (i.model g.tgt)
      (by wt) (by wt) h
    rwₒ [model_arr, model_arr] at this
    exact this

variable [F.PP] [G.PP]

theorem reflects [G.Reflects] (r : η.Respects) : F.Reflects where
  le_of {X} d {U V} u v h := by
    rwₒ [← (i.model X).cut_le_cut, model_cut i r, model_cut i r]
    exact h

theorem cutSurj [G.CutSurj] (r : η.Respects) : F.CutSurj where
  cut_surj X d W w := by
    obtain ⟨U, u, h⟩ := (i.model X).cut_surj (W := W) (by wt)
    rwₒ [model_cut i r] at h
    exact ⟨U, by wt, h⟩

theorem embeds [G.Embeds] (r : η.Respects) : F.Embeds :=
  { toReflects := i.reflects r, toCutSurj := i.cutSurj r }

theorem isEquiv [G.IsEquiv] (r : η.Respects) (dom : ∀ X, G.Dom X → F.Dom X) : F.IsEquiv :=
  { toEmbeds := i.embeds r, toEssSurj := i.essSurj dom }

theorem rect [C.Tensor] [D.Tensor] [C.Rectangle] [D.Rectangle]
    [F.Sym] [G.Sym] [G.Rect] (r : η.Respects) (m : η.Monoidal) : F.Rect where
  split_cut X Y d e U V u v := by
    have j : (η.app X * η.app Y).Iso := by wt
    rwₒ [← j.mono.map_inj, ← map_comp, ← m.split, map_comp, r.map_cut,
      map_mul_cut, r.map_cut, r.map_cut, G.split_cut (η.dom d) (η.dom e)]

end Trans.IsIso

section
variable (F : C.Map D) (K : D.Map E) (w : ∀ X, F.Dom X → K.Dom (F.ob X))
include w

theorem faithful_of_comp (h : (K.comp F).Faithful) : F.Faithful where
  inj p d e r :=
    h.inj p ⟨d, w _ d⟩ ⟨e, w _ e⟩ (congrArg K.arr r)

theorem full_of_comp [K.Faithful] (h : (K.comp F).Full) : F.Full where
  surj X Y d e g t := by
    have := w _ d
    have := w _ e
    obtain ⟨f, s, r⟩ := h.surj X Y (by wt) (by wt) (K.arr g) (by wt)
    exact ⟨f, s, (K.arr_inj (by wt) (by wt) (by wt)).mp r⟩

omit w in
theorem essSurj_of_comp [K.Total] [K.Full] [K.Faithful]
    (h : (K.comp F).EssSurj) : F.EssSurj where
  ess_surj Y := by
    obtain ⟨l, e⟩ := h.ess_surj (K.ob Y)
    obtain ⟨f, t, r⟩ := K.arr_surj (K.dom_all (F.ob l.src)) (K.dom_all Y)
      (g := l.iso) (by wt)
    have i : f.Iso := by rwₒ [← K.iso_arr_iff_full, r]; exact l.isIso
    exact ⟨⟨l.src, Y, l.dom.1, f, t, i⟩, rfl⟩

variable [K.PP]

theorem exactOn_of_comp [K.Reflects] (h : (K.comp F).ExactOn) : F.ExactOn where
  short s d e k := by
    have := s.mid.symm
    have := w _ d
    have := w _ e
    have := w _ k
    rwₒ [← K.shortExact_arr_iff]
    exact h.short s (by wt) (by wt) (by wt)

theorem midExact_of_comp [K.Reflects] (h : (K.comp F).MidExact) : F.MidExact where
  mid s d e k := by
    have := s.mid.symm
    have := w _ d
    have := w _ e
    have := w _ k
    rwₒ [← K.exact_arr_iff]
    exact h.mid s (by wt) (by wt) (by wt)

variable [F.PP]

theorem reflects_of_comp (h : (K.comp F).Reflects) : F.Reflects where
  le_of d _ _ u v e := h.le_of ⟨d, w _ d⟩ u v (K.cut_mono e)

theorem cutSurj_of_comp [K.Reflects] (h : (K.comp F).CutSurj) : F.CutSurj where
  cut_surj X d V v := by
    have := w _ d
    obtain ⟨U, u, r⟩ := h.cut_surj X (by wt) (K.cut V) (by wt)
    exact ⟨U, u, (K.cut_inj this (by wt) v).mp r⟩

theorem embeds_of_comp [K.Reflects] (h : (K.comp F).Embeds) : F.Embeds where
  toReflects := F.reflects_of_comp K w h.toReflects
  toCutSurj := F.cutSurj_of_comp K w h.toCutSurj

variable [C.Tensor] [D.Tensor] [E.Tensor]
  [C.Rectangle] [D.Rectangle] [E.Rectangle] [F.Sym] [K.Sym]

theorem rect_of_comp [K.Rect] [K.Reflects] (h : (K.comp F).Rect) : F.Rect where
  split_cut X Y d e U V u v := by
    have := w _ d
    have := w _ e
    have := w _ (F.dom_mul d e)
    have i : (K.split (F.ob X) (F.ob Y)).Iso := by wt
    rwₒ [← K.cut_inj (K.dom_mul (w _ d) (w _ e)), ← i.mono.map_inj, K.split_cut,
      cut_map, ← map_comp, ← K.comp_split]
    exact h.split_cut X Y (by wt) (by wt) _ _ u v

end

end OAI.NumberTheory.BSD.RADCOM.Sheet.Map
