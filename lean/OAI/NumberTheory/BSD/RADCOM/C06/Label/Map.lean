module
public import OAI.NumberTheory.BSD.RADCOM.C06.Label.Link

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Map

open Filter MeasureTheory Set
open scoped Topology

variable {C D : Sheet} [C.Length] [D.Length] [C.Ranked] [D.Ranked]
variable {F : C.Map D} {X X' : C.Ob} {Y Y' : D.Ob}
variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
variable {L : Label X.End α} {L' : Label X'.End α} {M : Label Y.End α} {M' : Label Y'.End α}

variable (F)

section Continuous
variable [Nonempty α]

lemma label_eq {M : Label (F.ob X).End α} (h : ∀ s, M.proj s = F.arr (L.proj s)) :
    F.label L = M := by
  have eq : ∀ s, (F.label L).proj s = F.arr (L.proj s) :=
    Label.pick_spec (p := fun J ↦ ∀ s, J.proj s = F.arr (L.proj s)) ⟨M, h⟩
  exact Label.ext_proj' fun s ↦ (eq s).trans (h s).symm

lemma label_eq_post_of_continuous (dx : F.Dom X) (hc : Continuous (F.mapEnd dx))
    (L : Label X.End α) : F.label L = L.post (F.mapEnd dx) :=
  F.label_eq fun s ↦ congrArg Ob.Hom.arr (L.event_post hc s)

lemma proj_label_of_continuous (dx : F.Dom X) (hc : Continuous (F.mapEnd dx))
    (L : Label X.End α) (s) :
    (F.label L).proj s = F.arr (L.proj s) := by
  rw [F.label_eq_post_of_continuous dx hc]
  exact congrArg Ob.Hom.arr (L.event_post hc s)

end Continuous

variable [F.PP] [F.LengthPreserving]

lemma isometry_hom (dx : F.Dom X) (dx' : F.Dom X') : Isometry (F.hom dx dx') :=
  .of_dist_eq fun f g ↦ by
    rw [Ob.Hom.dist_eq, Ob.Hom.dist_eq, ← map_sub, arr_hom]
    exact F.len_arr (by wt) (by wt)

lemma isometry_mapEnd (dx : F.Dom X) : Isometry (F.mapEnd dx) := F.isometry_hom dx dx

variable [Nonempty α] (dx : F.Dom X)
include dx
section
variable (L : Label X.End α)

lemma label_eq_post : F.label L = L.post (F.mapEnd dx) :=
  F.label_eq_post_of_continuous dx (F.isometry_mapEnd dx).continuous L

lemma proj_label (s) : (F.label L).proj s = F.arr (L.proj s) :=
  F.proj_label_of_continuous dx (F.isometry_mapEnd dx).continuous L s

lemma link_mapsLabel : (F.link X).MapsLabel L (F.label L) where
  src := F.src_link dx
  tgt := F.tgt_link dx
  proj s := by rw [F.proj_label dx, F.link_arr (L.on_proj s) dx dx]

lemma cut_label (s) : (F.label L).cut s = F.cut (L.cut s) := by
  rw [← (F.link_mapsLabel dx L).cut, F.link_cut dx (L.cut_le_full s)]

lemma law_label : (F.label L).law = L.law := (F.link_mapsLabel dx L).law

lemma label_map [Nonempty β] {f : α → β} (hf : Measurable f) :
    F.label (L.map f) = (F.label L).map f :=
  ((F.link_mapsLabel dx _).same ((F.link_mapsLabel dx L).map hf)).eq

lemma label_injective : Function.Injective (F.label (X := X) (α := α)) := by
  let := F.reflects_of_length
  intro L M eq
  exact ((F.link_mapsLabel dx L).same_left (eq.symm ▸ F.link_mapsLabel dx M)).eq

lemma label_surjective [F.Full] : Function.Surjective (F.label (X := X) (α := α)) := by
  intro M
  obtain ⟨L, h⟩ := M.exists_post (F.isometry_mapEnd dx) fun s ↦ F.mapEnd_surjective dx _
  exact ⟨L, (F.label_eq_post dx L).trans h⟩

lemma commutes_label [Nonempty β] (K : Label X.End β) :
    (F.label L).Commutes (F.label K) ↔ L.Commutes K := by
  let := F.reflects_of_length
  exact (F.link_mapsLabel dx L).commutes_iff (F.link_mapsLabel dx K)

lemma stable_label {u : C.Cut} (hu : u ≤ X.full) :
    (F.label L).Stable (F.cut u) ↔ L.Stable u := by
  rw [← F.link_cut dx hu]
  let := F.reflects_of_length
  exact (F.link_mapsLabel dx L).stable_iff hu

end

lemma intertwines_label_iff (dx' : F.Dom X') {f : C.Arr} (hf : f :ₒ X ⟶ X') :
    (F.label L).Intertwines (F.label L') (F.arr f) ↔ L.Intertwines L' f := by
  rw [← F.link_arr hf dx dx']
  let := F.reflects_of_length
  exact (F.link_mapsLabel dx L).intertwines_iff (F.link_mapsLabel dx' L') hf

lemma intertwines_label (dx' : F.Dom X') {f : C.Arr} (h : L.Intertwines L' f) :
    (F.label L).Intertwines (F.label L') (F.arr f) :=
  (F.intertwines_label_iff dx dx' h.on).mpr h

omit dx
variable {F}

lemma Link.MapsLabel.iso {l : F.Link} (h : l.MapsLabel L M) :
    (F.label L).Intertwines M l.iso := by
  obtain rfl := h.src; obtain rfl := h.tgt
  exact ⟨l.iso_on, fun s ↦ by
    rw [F.proj_label l.dom, ← h.proj, l.arr_iso l (L.src_proj s)]⟩

lemma Link.mapsLabel_of_iso (l : F.Link) (hx : l.src = X)
    (h : (F.label L).Intertwines M l.iso) : l.MapsLabel L M := by
  subst X
  apply Link.MapsLabel.mk' rfl
  intro s _
  rw [Link.arr, ← F.proj_label l.dom]
  have := h.on.tgt
  have := M.on_proj s
  rwₒ [← Arr.comp_assoc, h.comm, Arr.comp_assoc, l.isIso.comp_inv, Arr.comp_id]

end OAI.NumberTheory.BSD.RADCOM.Sheet.Map
