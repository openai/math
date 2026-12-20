module
public import OAI.NumberTheory.BSD.RADCOM.C06.Label.Stable
public import OAI.NumberTheory.BSD.RADCOM.C06.Label.Post

/-!
# Restriction, quotient, iso transport and cell operations
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM

open Filter MeasureTheory Set
open scoped ENNReal Topology
open scoped Classical


namespace Label
open Sheet OAI.NumberTheory.HeckeWeil.AR
variable {C : Sheet} [C.Length] [C.Ranked] {X Y Z : C.Ob}
  {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

variable (L : Label X.End α)


variable {L} {M : Label Y.End α} {N : Label Z.End α}
  {f g : C.Arr} {U V : C.Cut}

lemma exists_pull (L : Label X.End α) (hf : f :ₒ Y ⟶ X) (m : f.Mono)
    (h : L.Stable f.im) :
    ∃ M : Label Y.End α, M.Intertwines L f := by
  let p (a : X.End) (b : Y.End) := f ⊚ b.arr = a.arr ⊚ f
  suffices ∃ M : Label Y.End α, ∀ s, p (L.event s) (M.event s) from
    this.imp fun _ h ↦ ⟨hf, h⟩
  refine L.exists_related p (comm_arr_one hf)
    (fun _ _ _ _ ↦ comm_arr_sub) (fun _ _ _ _ ↦ comm_arr_mul)
    (cont_related_of_rr (p := p) 1 ?_) ?_
  · intro a b he
    unfold p at he
    rw [one_mul, Ob.Hom.rr_eq, Ob.Hom.rr_eq,
      ← m.len_comp (f := b.arr) (by simp [hf.src]), he]
    exact Arr.len_comp_le_left _ _
  · intro s
    refine ⟨⟨(L.proj s ⊚ f).into f, by wt⟩, ?_⟩
    exact Arr.comp_into m (by wt) (by rw [Arr.im_comp]; exact h.map_le _)

lemma exists_push (L : Label X.End α) (hf : f :ₒ X ⟶ Y) (e : f.Epi)
    (h : L.Stable f.ker) :
    ∃ M : Label Y.End α, L.Intertwines M f := by
  let p (a : X.End) (b : Y.End) := f ⊚ a.arr = b.arr ⊚ f
  suffices ∃ M : Label Y.End α, ∀ s, p (L.event s) (M.event s) from
    this.imp fun _ h ↦ ⟨hf, h⟩
  refine L.exists_related p (comm_arr_one hf)
    (fun _ _ _ _ ↦ comm_arr_sub) (fun _ _ _ _ ↦ comm_arr_mul)
    (cont_related_of_rr (p := p) 1 ?_) ?_
  · intro a b he
    unfold p at he
    rw [one_mul, Ob.Hom.rr_eq, Ob.Hom.rr_eq,
      ← e.len_comp (g := b.arr) (by simp [hf.tgt]), ← he]
    exact Arr.len_comp_le_right _ _
  · intro s
    refine ⟨⟨(f ⊚ L.proj s).outOf f, by wt⟩, ?_⟩
    have hk : f.ker ≤ (f ⊚ L.proj s).ker := by
      rw [Arr.ker_comp (by wt)]
      exact (Arr.map_le_iff_le_comap (by wt)).mp (h.map_le _)
    exact (Arr.outOf_comp e (by wt) hk).symm

variable [Nonempty α]

lemma Stable.pull (h : L.Stable f.im) (hf : f :ₒ Y ⟶ X) (m : f.Mono) :
    (L.pull Y f).Intertwines L f :=
  pick_spec (p := fun M ↦ M.Intertwines L f) (L.exists_pull hf m h)

lemma Stable.push (h : L.Stable f.ker) (hf : f :ₒ X ⟶ Y) (e : f.Epi) :
    L.Intertwines (L.push Y f) f :=
  pick_spec (p := fun M ↦ L.Intertwines M f) (L.exists_push hf e h)

lemma Intertwines.pull_eq (h : M.Intertwines L f) (m : f.Mono) :
    L.pull Y f = M :=
  (h.stable_im.pull h.on m).eq_src m h

lemma Intertwines.push_eq (h : L.Intertwines M f) (e : f.Epi) :
    L.push Y f = M :=
  (h.stable_ker.push h.on e).eq_tgt e h

lemma cut_pull (h : L.Stable f.im) (hf : f :ₒ Y ⟶ X) (m : f.Mono) (s) :
    (L.pull Y f).cut s = f.comap (L.cut s) := ((h.pull hf m).comap_cut_mono m s).symm

lemma cut_push (h : L.Stable f.ker) (hf : f :ₒ X ⟶ Y) (e : f.Epi) (s) :
    (L.push Y f).cut s = f.map (L.cut s) := ((h.push hf e).map_cut_epi e s).symm

@[simp] lemma pull_id (L : Label X.End α) : L.pull X X.id = L :=
  L.intertwines_id.pull_eq (by wt)

@[simp] lemma push_id (L : Label X.End α) : L.push X X.id = L :=
  L.intertwines_id.push_eq (by wt)

lemma push_iso (L : Label X.End α) (hf : f :ₒ X ⟶ Y) (hi : f.Iso) :
    L.Intertwines (L.push Y f) f :=
  Stable.push (by rw [hi.mono]; exact L.stable_bot) hf hi.epi

lemma cut_push_iso (L : Label X.End α) (hf : f :ₒ X ⟶ Y) (hi : f.Iso) (s) :
    (L.push Y f).cut s = f.map (L.cut s) :=
  ((L.push_iso hf hi).map_cut_epi hi.epi s).symm

omit [Nonempty α] in
lemma Intertwines.proj_eq (h : L.Intertwines M f) (hi : f.Iso) (s) :
    M.proj s = f ⊚ L.proj s ⊚ f.inv := by
  rw [← Arr.comp_assoc, h.comm, Arr.comp_assoc, hi.comp_inv, h.on.tgt]
  simp

lemma proj_push_iso (L : Label X.End α) (hf : f :ₒ X ⟶ Y) (hi : f.Iso) (s) :
    (L.push Y f).proj s = f ⊚ L.proj s ⊚ f.inv :=
  (L.push_iso hf hi).proj_eq hi s

lemma law_push_iso (L : Label X.End α) (hf : f :ₒ X ⟶ Y) (hi : f.Iso) :
    (L.push Y f).law = L.law := ((L.push_iso hf hi).law_eq hi).symm

lemma map_push_iso [Nonempty β] (L : Label X.End α) (hf : f :ₒ X ⟶ Y) (hi : f.Iso)
    {k : α → β} (hk : Measurable k) :
    (L.push Y f).map k = (L.map k).push Y f :=
  (((L.push_iso hf hi).map hk).push_eq hi.epi).symm

section Sub
variable [C.Reg]

lemma Stable.incl (h : L.Stable U) : (L.sub U).Intertwines L (X.incl U) :=
  Stable.pull (by rwa [Ob.im_incl h.le_full]) (by wt) (by wt)

lemma proj_sub (h : L.Stable U) (s) :
    (L.sub U).proj s = (L.proj s).subMap U U := by
  apply (X.mono_incl U).cancel (by wt) (by wt)
  rw [h.incl.comm]
  simpa only [src_proj,tgt_proj] using (Arr.incl_subMap (h.map_le s)).symm

lemma cut_sub (h : L.Stable U) (s) :
    (L.sub U).cut s = (X.incl U).comap (L.cut s) :=
  (h.incl.comap_cut_mono (by wt) s).symm

lemma map_cut_sub (h : L.Stable U) (s) :
    (X.incl U).map ((L.sub U).cut s) = U ⊓ L.cut s := by
  rw [h.incl.map_cut, Ob.im_incl h.le_full]

lemma law_sub_real (h : L.Stable U) {s} (hs : MeasurableSet s) :
    (L.sub U).law.real s = len (U ⊓ L.cut s) := by
  simpa only [Ob.im_incl h.le_full, len_cut, len_proj _ hs] using
    (h.incl.len_inf_cut (by wt) s).symm

lemma law_sub_le (h : L.Stable U) : (L.sub U).law ≤ L.law := h.incl.law_le (by wt)

omit [C.Reg] [Nonempty α] in
lemma Intertwines.law_restrict (h : L.Intertwines M f) (m : f.Mono)
    {s} (hs : MeasurableSet s) (hi : f.im = M.cut s) :
    L.law = M.law.restrict s := by
  refine Measure.ext fun t ht ↦ ?_
  rw [Measure.restrict_apply ht, inter_comm, L.law_apply ht, M.law_apply (hs.inter ht),
    rr_event, rr_event, ← len_cut, ← len_cut, M.cut_inter hs ht, ← hi, h.len_inf_cut m]

lemma law_sub_cut (L : Label X.End α) {s} (hs : MeasurableSet s) :
    (L.sub (L.cut s)).law = L.law.restrict s :=
  (L.stable_cut s).incl.law_restrict (by wt) hs (Ob.im_incl (by wt))

lemma map_sub [Nonempty β] (h : L.Stable U) {k : α → β} (hk : Measurable k) :
    (L.sub U).map k = (L.map k).sub U :=
  ((h.incl.map hk).pull_eq (by wt)).symm

lemma Intertwines.sub (h : L.Intertwines M f)
    (hU : L.Stable U) (hV : M.Stable V) (huv : f.map U ≤ V) :
    (L.sub U).Intertwines (M.sub V) (f.subMap U V) := by
  have hf := h.on
  apply hV.incl.cancel_mono (by wt) (by wt)
  have he := Arr.incl_subMap huv
  rw [hf.src,hf.tgt] at he
  rw [he]
  exact h.comp hU.incl

end Sub

section Quot
variable [C.Coker]

lemma Stable.proj (h : L.Stable U) : L.Intertwines (L.quot U) (X.proj U) :=
  Stable.push (by rwa [Ob.ker_proj h.le_full]) (by wt) (by wt)

lemma proj_quot (h : L.Stable U) (s) :
    (L.quot U).proj s = (L.proj s).quotMap U U := by
  apply (X.epi_proj U).cancel (by wt) (by wt)
  rw [← h.proj.comm]
  simpa only [src_proj,tgt_proj] using (Arr.quotMap_proj (h.map_le s)).symm

lemma cut_quot (h : L.Stable U) (s) :
    (L.quot U).cut s = (X.proj U).map (L.cut s) :=
  (h.proj.map_cut_epi (by wt) s).symm

lemma law_quot_le (h : L.Stable U) : (L.quot U).law ≤ L.law := h.proj.law_ge (by wt)

lemma map_quot [Nonempty β] (h : L.Stable U) {k : α → β} (hk : Measurable k) :
    (L.quot U).map k = (L.map k).quot U :=
  ((h.proj.map hk).push_eq (by wt)).symm

lemma Intertwines.quot (h : L.Intertwines M f)
    (hU : L.Stable U) (hV : M.Stable V) (huv : f.map U ≤ V) :
    (L.quot U).Intertwines (M.quot V) (f.quotMap U V) := by
  have hf := h.on
  apply hU.proj.cancel_epi (by wt) (by wt)
  have he := Arr.quotMap_proj huv
  rw [hf.src,hf.tgt] at he
  rw [he]
  exact hV.proj.comp h

end Quot

lemma law_sub_add_quot [C.Reg] [C.Coker] (h : L.Stable U) :
    (L.sub U).law + (L.quot U).law = L.law :=
  (h.incl.law_add h.proj (by wt) (by wt)
    (by rw [Ob.im_incl h.le_full, Ob.ker_proj h.le_full])).symm

section Cell
variable [C.Ab]

lemma Stable.cls (hV : L.Stable V) (hU : L.Stable U) :
    (L.sub V).Intertwines (L.cell U V) (X.cls U V) :=
  (hV.incl.comap_stable hU).proj

lemma law_sub_add_cell (hU : L.Stable U) (hV : L.Stable V) (hle : U ≤ V) :
    (L.sub U).law + (L.cell U V).law = (L.sub V).law := by
  have e : X.id.map U = U := by rw [Ob.map_id, inf_of_le_left hU.le_full]
  have m := e.le.trans hle
  refine ((L.intertwines_id.sub hU hV m).law_add (hV.cls hU)
    (Arr.Mono.subMap (by wt) m) (by wt) ?_).symm
  rw [Arr.im_subMap m, e, Ob.ker_cls]
  rfl

lemma cut_cell (hU : L.Stable U) (hV : L.Stable V) (s) :
    (L.cell U V).cut s = (X.cls U V).map ((X.incl V).comap (L.cut s)) := by
  rw [← (hV.cls hU).map_cut_epi (by wt), cut_sub hV]

lemma map_cell [Nonempty β] (hU : L.Stable U) (hV : L.Stable V)
    {k : α → β} (hk : Measurable k) :
    (L.cell U V).map k = (L.map k).cell U V := by
  exact (map_quot (hV.incl.comap_stable hU) hk).trans
    (congrArg (fun J ↦ Label.quot J _) (map_sub hV hk))
end Cell

section Commutes
variable {A : Label X.End β} {B : Label Y.End β}

omit [Nonempty α] in
lemma commutes_of_mono (h : L.Intertwines M f) (k : A.Intertwines B f)
    (m : f.Mono) (hc : M.Commutes B) : L.Commutes A := by
  refine commutes_iff_stable.mpr fun t ↦ ?_
  rw [← k.comap_cut_mono m t]
  exact h.comap_stable (hc.stable_cut _)

omit [Nonempty α] in
lemma commutes_of_epi (h : L.Intertwines M f) (k : A.Intertwines B f)
    (e : f.Epi) (hc : L.Commutes A) : M.Commutes B := by
  refine commutes_iff_stable.mpr fun t ↦ ?_
  rw [← k.map_cut_epi e t]
  exact h.map_stable (hc.stable_cut _)

variable [Nonempty β]

lemma Commutes.sub [C.Reg] (hc : L.Commutes A) (h : L.Stable U) (k : A.Stable U) :
    (L.sub U).Commutes (A.sub U) :=
  commutes_of_mono h.incl k.incl (by wt) hc

lemma Commutes.quot [C.Coker] (hc : L.Commutes A) (h : L.Stable U) (k : A.Stable U) :
    (L.quot U).Commutes (A.quot U) :=
  commutes_of_epi h.proj k.proj (by wt) hc

lemma Commutes.push_iso (hc : L.Commutes A) (hf : f :ₒ X ⟶ Y) (hi : f.Iso) :
    (L.push Y f).Commutes (A.push Y f) :=
  commutes_of_epi (L.push_iso hf hi) (A.push_iso hf hi) hi.epi hc

end Commutes

end Label
end OAI.NumberTheory.BSD.RADCOM
