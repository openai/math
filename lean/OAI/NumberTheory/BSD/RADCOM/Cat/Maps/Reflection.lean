module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.PP

/-!
# Reflection and embeddings

`Reflects` says the cut action on each object is order-reflecting.
This gives faithfulness. If also `CutSurj`, we get fullness too.
Also defines lifting operations on cuts and arrows.

-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Map

open Ob Arr
variable {C D E : Sheet} (F : C.Map D)
variable {X Y : C.Ob} {U V : C.Cut} {f g : C.Arr}

section
variable [F.PP] [F.Reflects]

theorem cut_le_cut (d : F.Dom X) (u : U ≤ X.full) (v : V ≤ X.full) :
    F.cut U ≤ F.cut V ↔ U ≤ V :=
  ⟨Reflects.le_of d u v, fun h => F.cut_mono h⟩

theorem cut_inj (d : F.Dom X) (u : U ≤ X.full) (v : V ≤ X.full) :
    F.cut U = F.cut V ↔ U = V :=
  ⟨fun h => le_antisymm ((F.cut_le_cut d u v).mp h.le)
    ((F.cut_le_cut d v u).mp h.ge), congrArg F.cut⟩

theorem mono_arr_iff (d : F.Dom f.src) (e : F.Dom f.tgt) :
    (F.arr f).Mono ↔ f.Mono := by
  unfold Mono
  rwₒ [← cut_ker, ← F.cut_inj d f.ker_le_full bot_le, cut_bot]

theorem epi_arr_iff (d : F.Dom f.src) (e : F.Dom f.tgt) :
    (F.arr f).Epi ↔ f.Epi := by
  unfold Epi
  rwₒ [← cut_im, tgt_arr, ← F.cut_inj e f.im_le_full le_rfl, cut_full]

theorem iso_arr_iff (d : F.Dom f.src) (e : F.Dom f.tgt) :
    (F.arr f).Iso ↔ f.Iso :=
  and_congr (F.mono_arr_iff d e) (F.epi_arr_iff d e)

theorem exact_arr_iff (m : f.tgt = g.src)
    (d : F.Dom f.src) (e : F.Dom f.tgt) (k : F.Dom g.tgt) :
    Exact (F.arr f) (F.arr g) ↔ Exact f g := by
  refine ⟨fun h => ⟨m, ?_⟩, fun h => F.exact_arr h d e k⟩
  have : F.Dom g.src := m ▸ e
  rwₒ [← F.cut_inj e, cut_im, cut_ker, h.eq]

theorem shortExact_arr_iff (m : f.tgt = g.src)
    (d : F.Dom f.src) (e : F.Dom f.tgt) (k : F.Dom g.tgt) :
    ShortExact (F.arr f) (F.arr g) ↔ ShortExact f g :=
  ⟨fun h => ⟨(F.exact_arr_iff m d e k).mp h.toExact, (F.mono_arr_iff d e).mp h.mono,
    (F.epi_arr_iff (m ▸ e) k).mp h.epi⟩,
  fun h => F.shortExact_arr h d e k⟩

namespace Link
variable {F}

theorem cut_le_cut (l : F.Link) (u : U ≤ l.src.full) :
    l.cut U ≤ l.cut V ↔ U ≤ V := by
  rwₒ [l.cut_eq u, cut, Mono.map_le_map_iff, F.cut_le_cut l.dom]
  exact ⟨fun h => le_trans h inf_le_left, fun h => le_inf h u⟩

theorem cut_inj (l : F.Link) (u : U ≤ l.src.full) (v : V ≤ l.src.full) :
    l.cut U = l.cut V ↔ U = V :=
  ⟨fun h => le_antisymm ((l.cut_le_cut u).mp h.le) ((l.cut_le_cut v).mp h.ge),
    congrArg l.cut⟩

theorem mono_arr_iff (l m : F.Link) (h : f :ₒ l.src ⟶ m.src) :
    (l.arr m f).Mono ↔ f.Mono := by
  unfold Mono
  rwₒ [← cut_ker, ← l.cut_bot, cut_inj]

theorem epi_arr_iff (l m : F.Link) (h : f :ₒ l.src ⟶ m.src) :
    (l.arr m f).Epi ↔ f.Epi := by
  unfold Epi
  rwₒ [← cut_im, tgt_arr, ← m.cut_full_of h.tgt, cut_inj]

theorem iso_arr_iff (l m : F.Link) (h : f :ₒ l.src ⟶ m.src) :
    (l.arr m f).Iso ↔ f.Iso :=
  and_congr (mono_arr_iff l m h) (epi_arr_iff l m h)

theorem exact_arr_iff (l m n : F.Link) (hf : f :ₒ l.src ⟶ m.src) (hg : g :ₒ m.src ⟶ n.src) :
    Exact (l.arr m f) (m.arr n g) ↔ Exact f g := by
  refine ⟨fun h => ⟨by wt, ?_⟩, exact_arr l m n hf hg⟩
  rwₒ [← m.cut_inj, cut_im l, cut_ker _ n, h.eq]

theorem shortExact_arr_iff (l m n : F.Link)
    (hf : f :ₒ l.src ⟶ m.src) (hg : g :ₒ m.src ⟶ n.src) :
    ShortExact (l.arr m f) (m.arr n g) ↔ ShortExact f g :=
  ⟨fun h => ⟨(exact_arr_iff l m n hf hg).mp h.toExact, (mono_arr_iff l m hf).mp h.mono,
    (epi_arr_iff m n hg).mp h.epi⟩,
    shortExact_arr l m n hf hg⟩

theorem isGraph_cut_iff (l m : F.Link) (u : U ≤ (l.src ⊞ m.src).full) :
    l.tgt.IsGraph m.tgt ((l ⊞ m).cut U) ↔ l.src.IsGraph m.src U := by
  constructor
  · intro h
    refine ⟨u, ?_, ?_⟩
    · rwₒ [← l.cut_inj, cut_map (l ⊞ m), arr_fst, h.total, cut_full]
    · rwₒ [← m.cut_inj, cut_comap _ (l ⊞ m), arr_inr, h.single, cut_bot]
  · intro h
    obtain ⟨f, t, rfl⟩ := h.exists_arr
    rwₒ [cut_graph]
    exact (arr_on ..).isGraph

end Link

instance (priority := 100) : F.Faithful where
  inj {f g} p d e h := by
    have gs : g.src = f.src := p.src.symm
    have gt : g.tgt = f.tgt := p.tgt.symm
    clear p
    rwₒ [← graph_inj, ← (F.link f.src ⊞ F.link f.tgt).cut_inj, Link.cut_graph,
      Link.cut_graph, link_arr, link_arr, h]

end

theorem arr_inj [F.Faithful] (p : f.Par g) (d : F.Dom f.src) (e : F.Dom f.tgt) :
    F.arr f = F.arr g ↔ f = g :=
  ⟨Faithful.inj p d e, congrArg F.arr⟩

theorem Link.arr_inj {F : C.Map D} [F.Faithful] (l m : F.Link)
    (hf : f :ₒ l.src ⟶ m.src) (hg : g :ₒ l.src ⟶ m.src) :
    l.arr m f = l.arr m g ↔ f = g := by
  refine ⟨fun h => ?_, congrArg _⟩
  apply (F.arr_inj (by wt) (by wt) (by wt)).mp
  apply m.isIso.mono.cancel (by wt) (by wt)
  rwₒ [← arr_iso l, ← arr_iso l, h]

section
variable [F.PP] [F.CutSurj]

theorem cut_surj (d : F.Dom X) {W : D.Cut} (w : W ≤ (F.ob X).full) :
    ∃ U, U ≤ X.full ∧ F.cut U = W := CutSurj.cut_surj X d W w

namespace Link
variable {F}

theorem cut_surj (l : F.Link) {W : D.Cut} (w : W ≤ l.tgt.full) :
    ∃ U, U ≤ l.src.full ∧ l.cut U = W := by
  obtain ⟨U, u, h⟩ := F.cut_surj l.dom (W := l.iso.comap W) (by wt)
  exact ⟨U, u, by rwₒ [cut_eq, h, Epi.map_comap]⟩

private theorem arr_surj_aux [F.Reflects] (l m : F.Link) {g : D.Arr}
    (t : g :ₒ l.tgt ⟶ m.tgt) :
    ∃ f, (f :ₒ l.src ⟶ m.src) ∧ l.arr m f = g := by
  obtain ⟨U, u, h⟩ := (l ⊞ m).cut_surj (W := g.graph) (by wt)
  have k := t.isGraph
  rwₒ [← h, isGraph_cut_iff] at k
  obtain ⟨f, s, rfl⟩ := k.exists_arr
  exact ⟨f, s, by rwₒ [← graph_inj, ← cut_graph, h]⟩

end Link

instance (priority := 100) [F.Reflects] : F.Full where
  surj X Y d e g t := by
    obtain ⟨f, s, h⟩ := (F.link X).arr_surj_aux (F.link Y) (g := g) (by wt)
    rwₒ [src_link, src_link] at s
    rwₒ [link_arr] at h
    exact ⟨f, s, h⟩

end

theorem arr_surj [F.Full] (d : F.Dom X) (e : F.Dom Y)
    {g : D.Arr} (t : g :ₒ F.ob X ⟶ F.ob Y) :
    ∃ f, (f :ₒ X ⟶ Y) ∧ F.arr f = g := Full.surj X Y d e g t

namespace Link
variable {F}

theorem arr_surj [F.Full] (l m : F.Link) {g : D.Arr} (t : g :ₒ l.tgt ⟶ m.tgt) :
    ∃ f, (f :ₒ l.src ⟶ m.src) ∧ l.arr m f = g := by
  obtain ⟨f, s, h⟩ := F.arr_surj l.dom m.dom (g := m.iso.inv ⊚ g ⊚ l.iso) (by wt)
  refine ⟨f, s, arr_eq _ _ s.src t.src ?_⟩
  rwₒ [h, ← comp_assoc, Iso.comp_inv, id_comp]

end Link

/-! ## Choosing lifts -/

section
variable (X Y : C.Ob) (a : C.Arr → D.Arr) (g : D.Arr)

open Classical in
private def pickArr : C.Arr :=
  if h : ∃ f, (f :ₒ X ⟶ Y) ∧ a f = g then h.choose else X.zero Y

private theorem pickArr_on : pickArr X Y a g :ₒ X ⟶ Y := by
  unfold pickArr
  split
  · rename_i h; exact h.choose_spec.1
  · wt

private theorem pickArr_spec (h : ∃ f, (f :ₒ X ⟶ Y) ∧ a f = g) :
    a (pickArr X Y a g) = g := by rw [pickArr, dite_eq_left h]; exact h.choose_spec.2

variable (c : C.Cut → D.Cut) (W : D.Cut)

open Classical in
private def pickCut : C.Cut :=
  if h : ∃ U, U ≤ X.full ∧ c U = W then h.choose else ⊥

private theorem pickCut_le : pickCut X c W ≤ X.full := by
  unfold pickCut
  split
  · rename_i h; exact h.choose_spec.1
  · exact bot_le

private theorem pickCut_spec (h : ∃ U, U ≤ X.full ∧ c U = W) :
    c (pickCut X c W) = W := by rw [pickCut, dite_eq_left h]; exact h.choose_spec.2
end

/-- Arrow lift, if one exists. Typed unconditionally. -/
@[no_expose] def liftArr (X Y : C.Ob) : D.Arr → C.Arr := pickArr X Y F.arr
@[simp, wt] theorem src_liftArr (X Y g) : (F.liftArr X Y g).src = X := (pickArr_on ..).src
@[simp, wt] theorem tgt_liftArr (X Y g) : (F.liftArr X Y g).tgt = Y := (pickArr_on ..).tgt

theorem arr_liftArr_of_exists {g} (h : ∃ f, (f :ₒ X ⟶ Y) ∧ F.arr f = g) :
    F.arr (F.liftArr X Y g) = g := pickArr_spec _ _ _ _ h

theorem arr_liftArr [F.Full] (d : F.Dom X) (e : F.Dom Y) {g}
    (t : g :ₒ F.ob X ⟶ F.ob Y) : F.arr (F.liftArr X Y g) = g :=
  F.arr_liftArr_of_exists (F.arr_surj d e t)

theorem liftArr_arr [F.Faithful] (d : F.Dom X) (e : F.Dom Y) (s : f :ₒ X ⟶ Y) :
    F.liftArr X Y (F.arr f) = f :=
  (F.arr_inj (by wt) (by wt) (by wt)).mp (F.arr_liftArr_of_exists ⟨f, s, rfl⟩)

section
variable [F.PP]

/-- Cut lift, if one exists on given object. -/
@[no_expose] def liftCut (X : C.Ob) : D.Cut → C.Cut := pickCut X F.cut
@[wt] theorem liftCut_le_full (X W) : F.liftCut X W ≤ X.full := pickCut_le ..

theorem cut_liftCut_of_exists {W} (h : ∃ U, U ≤ X.full ∧ F.cut U = W) :
    F.cut (F.liftCut X W) = W := pickCut_spec _ _ _ h

theorem cut_liftCut [F.CutSurj] (d : F.Dom X) {W} (w : W ≤ (F.ob X).full) :
    F.cut (F.liftCut X W) = W := F.cut_liftCut_of_exists (F.cut_surj d w)

theorem liftCut_cut [F.Reflects] (d : F.Dom X) (u : U ≤ X.full) :
    F.liftCut X (F.cut U) = U :=
  (F.cut_inj d (by wt) u).mp (F.cut_liftCut_of_exists ⟨U, u, rfl⟩)
end

namespace Link
variable {F}

@[no_expose] def liftArr (l m : F.Link) : D.Arr → C.Arr :=
  pickArr l.src m.src (l.arr m)
@[simp, wt] theorem src_liftArr (l m : F.Link) (g) :
    (l.liftArr m g).src = l.src := (pickArr_on ..).src
@[simp, wt] theorem tgt_liftArr (l m : F.Link) (g) :
    (l.liftArr m g).tgt = m.src := (pickArr_on ..).tgt

theorem arr_liftArr_of_exists (l m : F.Link) {g}
    (h : ∃ f, (f :ₒ l.src ⟶ m.src) ∧ l.arr m f = g) :
    l.arr m (l.liftArr m g) = g := pickArr_spec _ _ _ _ h

theorem arr_liftArr [F.Full] (l m : F.Link) {g} (t : g :ₒ l.tgt ⟶ m.tgt) :
    l.arr m (l.liftArr m g) = g := l.arr_liftArr_of_exists m (l.arr_surj m t)

theorem liftArr_arr [F.Faithful] (l m : F.Link) (s : f :ₒ l.src ⟶ m.src) :
    l.liftArr m (l.arr m f) = f :=
  (l.arr_inj m (by wt) s).mp (l.arr_liftArr_of_exists m ⟨f, s, rfl⟩)

variable [F.PP]

@[no_expose] def liftCut (l : F.Link) : D.Cut → C.Cut := pickCut l.src l.cut
@[wt] theorem liftCut_le_full (l : F.Link) (W) : l.liftCut W ≤ l.src.full := pickCut_le ..

theorem cut_liftCut_of_exists (l : F.Link) {W} (h : ∃ U, U ≤ l.src.full ∧ l.cut U = W) :
    l.cut (l.liftCut W) = W := pickCut_spec _ _ _ h

theorem cut_liftCut [F.CutSurj] (l : F.Link) {W} (w : W ≤ l.tgt.full) :
    l.cut (l.liftCut W) = W := l.cut_liftCut_of_exists (l.cut_surj w)

theorem liftCut_cut [F.Reflects] (l : F.Link) (u : U ≤ l.src.full) :
    l.liftCut (l.cut U) = U :=
  (l.cut_inj (by wt) u).mp (l.cut_liftCut_of_exists ⟨U, u, rfl⟩)
end Link

/-- Pick a link with given target, if one exists. -/
def liftLink (Z : D.Ob) : F.Link := Classical.epsilon fun l => l.tgt = Z

theorem tgt_liftLink_of_exists {Z : D.Ob} (h : ∃ l : F.Link, l.tgt = Z) :
    (F.liftLink Z).tgt = Z := Classical.epsilon_spec h

@[simp, wt] theorem tgt_liftLink [F.EssSurj] (Z : D.Ob) : (F.liftLink Z).tgt = Z :=
  F.tgt_liftLink_of_exists (EssSurj.ess_surj Z)

/-! ## Instances -/

instance (P : C.Ob → Prop) [AdditiveDomain P] : (inclusion P).Embeds where
  le_of _ _ _ _ _ h := h
  cut_surj _ _ V v := ⟨V, v, rfl⟩

instance : C.idMap.IsEquiv where
  ess_surj X := ⟨C.idMap.link X, by wt⟩

variable (G : D.Map E)

instance [F.Faithful] [G.Faithful] : (G.comp F).Faithful where
  inj p d e h :=
    (F.arr_inj p d.1 e.1).mp
      ((G.arr_inj (F.arr_par p) (by rw [src_arr]; exact d.2)
        (by rw [tgt_arr]; exact e.2)).mp h)

instance [F.Full] [G.Full] : (G.comp F).Full where
  surj X Y d e g t := by
    obtain ⟨a, ta, rfl⟩ := G.arr_surj d.2 e.2 t
    obtain ⟨f, tf, rfl⟩ := F.arr_surj d.1 e.1 ta
    exact ⟨f, tf, rfl⟩

instance [F.EssSurj] [G.EssSurj] : (G.comp F).EssSurj where
  ess_surj Z := by
    obtain ⟨m, rfl⟩ := EssSurj.ess_surj (F := G) Z
    obtain ⟨l, h⟩ := EssSurj.ess_surj (F := F) m.src
    have d : G.Dom (F.ob l.src) := by
      simpa using (G.dom_iso_iff l.isIso).mpr (by wt)
    exact ⟨⟨l.src, m.tgt, by wt, m.iso ⊚ G.arr l.iso, by wt, by wt⟩, rfl⟩

variable [F.PP] [G.PP]

instance [F.Reflects] [G.Reflects] : (G.comp F).Reflects where
  le_of d _ _ _ _ h := by
    rwₒ [comp_cut, comp_cut, G.cut_le_cut d.2, F.cut_le_cut d.1] at h
    exact h

instance [F.CutSurj] [G.CutSurj] : (G.comp F).CutSurj where
  cut_surj X d W w := by
    obtain ⟨V, v, rfl⟩ := G.cut_surj d.2 w
    obtain ⟨U, u, rfl⟩ := F.cut_surj d.1 v
    exact ⟨U, u, rfl⟩

instance [F.Embeds] [G.Embeds] : (G.comp F).Embeds where
instance [F.IsEquiv] [G.IsEquiv] : (G.comp F).IsEquiv where

end OAI.NumberTheory.BSD.RADCOM.Sheet.Map
