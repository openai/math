module
public import OAI.NumberTheory.BSD.RADCOM.C06.Label.MapDefs
public import OAI.NumberTheory.BSD.RADCOM.C06.Label.Post
public import OAI.NumberTheory.BSD.RADCOM.C06.Label.Stable
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Hom
public import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Map

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Map

open Filter MeasureTheory Set
open scoped Topology

variable {C D : Sheet} [C.Length] [D.Length] [C.Ranked] [D.Ranked]
variable {F : C.Map D} {X X' : C.Ob} {Y Y' : D.Ob}
variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
variable {L : Label X.End α} {L' : Label X'.End α} {M : Label Y.End α} {M' : Label Y'.End α}

namespace Link

variable {l l' : F.Link}

namespace MapsLabel

lemma same (h : l.MapsLabel L M) (h' : l.MapsLabel L M') : M.Same M' :=
  ⟨h.tgt.symm.trans h'.tgt, fun s ↦ (h.proj s).symm.trans (h'.proj s)⟩

lemma congr (h : l.MapsLabel L M) (hL : L.Same L') (hM : M.Same M') :
    l.MapsLabel L' M' := by
  induction hL using Label.Same.recRefl
  induction hM using Label.Same.recRefl
  exact h

lemma same_label [Nonempty α] (h : l.MapsLabel L M) : M.Same (l.label L) := by
  obtain rfl := h.tgt
  exact h.same (Label.pick_spec ⟨M, h⟩)

lemma eq_post {L : Label l.src.End α} {M : Label l.tgt.End α}
    (h : l.MapsLabel L M) : M = L.post l.mapEnd :=
  Eq.symm <| Label.post_eq fun s ↦ Ob.Hom.ext (h.proj s).symm

lemma mk' (hx : l.src = X)
    (h : ∀ s, MeasurableSet s → l.arr l (L.proj s) = M.proj s) : l.MapsLabel L M := by
  subst X
  have hy : l.tgt = Y := by simpa using congrArg Arr.src (h _ .univ)
  subst Y
  refine ⟨rfl, rfl, fun s ↦ ?_⟩
  by_cases hs : MeasurableSet s
  · exact h s hs
  rw [L.proj_nonmeas hs, M.proj_nonmeas hs, arr_zero]

lemma map (h : l.MapsLabel L M) {f : α → β} (hf : Measurable f) :
    l.MapsLabel (L.map f) (M.map f) :=
  mk' h.src fun s hs ↦ by rw [L.proj_map hf hs, M.proj_map hf hs, h.proj]

lemma same_left [F.Faithful] (h : l.MapsLabel L M) (h' : l.MapsLabel L' M) : L.Same L' := by
  obtain rfl := h.src
  obtain rfl := h'.src
  exact ⟨rfl, fun s ↦ (l.arr_inj l (L.on_proj s) (L'.on_proj s)).mp <|
    (h.proj s).trans (h'.proj s).symm⟩

lemma intertwines (h : l.MapsLabel L M) (h' : l'.MapsLabel L' M')
    {f} (hf : L.Intertwines L' f) : M.Intertwines M' (l.arr l' f) := by
  obtain rfl := h.src; obtain rfl := h'.src
  obtain rfl := h.tgt; obtain rfl := h'.tgt
  exact ⟨l.arr_on l' _, fun s ↦ by
    rw [← h.proj, ← h'.proj, ← arr_comp _ _ _ (L.on_proj _) hf.on,
      hf.comm, arr_comp _ _ _ hf.on (L'.on_proj _)]⟩

lemma intertwines_iff [F.Faithful] (h : l.MapsLabel L M) (h' : l'.MapsLabel L' M')
    {f} (hf : f :ₒ X ⟶ X') :
    M.Intertwines M' (l.arr l' f) ↔ L.Intertwines L' f := by
  obtain rfl := h.src; obtain rfl := h'.src
  refine ⟨fun ht ↦ ⟨hf, fun s ↦ ?_⟩, h.intertwines h'⟩
  rw [← arr_inj l l' (hf.comp <| L.on_proj _) ((L'.on_proj _).comp hf),
    arr_comp _ _ _ (L.on_proj _) hf, arr_comp _ _ _ hf (L'.on_proj _), h.proj, h'.proj]
  exact ht.comm s

variable {K : Label X.End β} {N : Label Y.End β}

private lemma commutes_iff_intertwines : L.Commutes K ↔ ∀ s, K.Intertwines K (L.proj s) :=
  ⟨fun h ↦ h.symm.intertwines_proj, fun h ↦ (Label.commutes_iff _ _).mpr fun s ↦ (h s).comm⟩

lemma commutes (h : l.MapsLabel L M) (h' : l.MapsLabel K N)
    (hc : L.Commutes K) : M.Commutes N := by
  rw [commutes_iff_intertwines] at hc ⊢
  exact fun s ↦ h.proj s ▸ h'.intertwines h' (hc s)

lemma commutes_iff [F.Faithful] (h : l.MapsLabel L M) (h' : l.MapsLabel K N) :
    M.Commutes N ↔ L.Commutes K := by
  refine ⟨fun hc ↦ ?_, h.commutes h'⟩
  rw [commutes_iff_intertwines] at hc ⊢
  intro s
  rw [← h'.intertwines_iff h' (L.on_proj _), h.proj]
  exact hc s

variable [F.PP] {u : C.Cut}

lemma cut (h : l.MapsLabel L M) (s) : l.cut (L.cut s) = M.cut s := by
  obtain rfl := h.src
  rw [Label.cut, cut_im l l (L.on_proj _), h.proj, Label.im_proj]

lemma stable (h : l.MapsLabel L M) (hu : L.Stable u) : M.Stable (l.cut u) := by
  obtain rfl := h.src
  obtain rfl := h.tgt
  refine ⟨l.cut_le_full u, fun s ↦ ?_⟩
  rw [← h.proj, ← l.cut_map l _ (L.on_proj _)]
  exact l.cut_mono (hu.map_le s)

lemma stable_iff [F.Reflects] (h : l.MapsLabel L M) (hu : u ≤ X.full) :
    M.Stable (l.cut u) ↔ L.Stable u := by
  obtain rfl := h.src
  refine ⟨fun hm ↦ ⟨hu, fun s ↦ ?_⟩, h.stable⟩
  rw [← l.cut_le_cut (by simpa using (L.proj s).map_le_full u),
      l.cut_map l _ (L.on_proj _), h.proj]
  exact hm.map_le _

end MapsLabel

variable (l)

lemma mapsLabel_post_of_continuous (hc : Continuous l.mapEnd) (L : Label l.src.End α) :
    l.MapsLabel L (L.post l.mapEnd) :=
  ⟨rfl, rfl, fun s ↦ congrArg Ob.Hom.arr (L.event_post hc s).symm⟩

lemma mapsLabel_of_continuous [Nonempty α] (hc : Continuous l.mapEnd) (hx : l.src = X)
    (L : Label X.End α) : l.MapsLabel L (l.label L) := by
  subst X
  exact Label.pick_spec ⟨_, l.mapsLabel_post_of_continuous hc L⟩

variable [F.PP] [F.LengthPreserving]

lemma isometry_hom (l' : F.Link) : Isometry (l.hom l') :=
  .of_dist_eq fun f g ↦ by
    rw [Ob.Hom.dist_eq, Ob.Hom.dist_eq, ← map_sub, arr_hom]
    exact l.len_arr l' (f - g).on

lemma isometry_mapEnd : Isometry l.mapEnd := l.isometry_hom l

lemma MapsLabel.law {l : F.Link} (h : l.MapsLabel L M) : M.law = L.law := by
  obtain rfl := h.src
  obtain rfl := h.tgt
  rw [h.eq_post, L.law_post l.isometry_mapEnd]

lemma mapsLabel_post (L : Label l.src.End α) : l.MapsLabel L (L.post l.mapEnd) :=
  l.mapsLabel_post_of_continuous l.isometry_mapEnd.continuous L

variable [Nonempty α] (hx : l.src = X) (L : Label X.End α)

lemma mapsLabel (hx : l.src = X) (L : Label X.End α) : l.MapsLabel L (l.label L) :=
  l.mapsLabel_of_continuous l.isometry_mapEnd.continuous hx L

lemma label_eq_post (L : Label l.src.End α) : l.label L = L.post l.mapEnd :=
  (l.mapsLabel rfl L).eq_post

include hx

lemma proj_label (s) : (l.label L).proj s = l.arr l (L.proj s) :=
  ((l.mapsLabel hx L).proj s).symm

lemma law_label : (l.label L).law = L.law := (l.mapsLabel hx L).law

lemma cut_label (s) : (l.label L).cut s = l.cut (L.cut s) :=
  ((l.mapsLabel hx L).cut s).symm

lemma label_map [Nonempty β] {f : α → β} (hf : Measurable f) :
    l.label (L.map f) = (l.label L).map f :=
  ((l.mapsLabel hx L).map hf).same_label.symm.eq

end Link
end OAI.NumberTheory.BSD.RADCOM.Sheet.Map
