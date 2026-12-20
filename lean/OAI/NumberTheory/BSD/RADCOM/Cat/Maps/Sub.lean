module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.PP
public import OAI.NumberTheory.BSD.RADCOM.Cat.FactorIso

/-!
# Map and link subquotient operations

Links for subobjects, quotients and cells. Operations everywhere
defined, useful when corresponding source objects are in the domain.
Strict preservation API.

-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Map

open Ob Arr

variable {C D E : Sheet} (F : C.Map D)
variable {X : C.Ob} {U V : C.Cut} {f i : C.Arr}

/-! ## Domain -/

theorem dom_mono [F.ClosedSub] (m : f.Mono) (d : F.Dom f.tgt) :
    F.Dom f.src := ClosedSub.sub_closed m d
theorem dom_epi [F.ClosedQuot] (e : f.Epi) (d : F.Dom f.src) :
    F.Dom f.tgt := ClosedQuot.quot_closed e d

@[wt] theorem dom_sub [C.Reg] [F.ClosedSub] (d : F.Dom X) (U) :
    F.Dom (X.sub U) := F.dom_mono (mono_incl X U) (by wt)
@[wt] theorem dom_quot [C.Coker] [F.ClosedQuot] (d : F.Dom X) (U) :
    F.Dom (X.quot U) := F.dom_epi (epi_proj X U) (by wt)
@[wt] theorem dom_cell [C.Ab] [F.ClosedSub] [F.ClosedQuot] (d : F.Dom X) (L H) :
    F.Dom (X.cell L H) := by unfold cell; wt

instance (priority := 100) [F.Total] : F.ClosedSub where
  sub_closed _ _ := F.dom_all _
instance (priority := 100) [F.Total] : F.ClosedQuot where
  quot_closed _ _ := F.dom_all _

instance [F.ClosedSub] : F.incl.ClosedSub where
  sub_closed := F.dom_mono
instance [F.ClosedQuot] : F.incl.ClosedQuot where
  quot_closed := F.dom_epi

instance (G : D.Map E) [F.MidExact] [F.ClosedSub] [G.ClosedSub] :
    (G.comp F).ClosedSub where
  sub_closed m d := by
    have h := F.dom_mono m d.1
    refine ⟨h, ?_⟩
    simpa only [src_arr] using G.dom_mono (F.mono_arr m h d.1) (by wt)

instance (G : D.Map E) [F.MidExact] [F.ClosedQuot] [G.ClosedQuot] :
    (G.comp F).ClosedQuot where
  quot_closed e d := by
    have h := F.dom_epi e d.1
    refine ⟨h, ?_⟩
    simpa only [tgt_arr] using G.dom_epi (F.epi_arr e d.1 h) (by wt)

/-! ## Factorization transport -/

theorem arr_into [F.MidExact] (m : i.Mono) (t : f.tgt = i.tgt) (h : f.im ≤ i.im)
    (d : F.Dom f.src) (e : F.Dom i.src) (k : F.Dom i.tgt) :
    F.arr (f.into i) = (F.arr f).into (F.arr i) := by
  symm
  apply into_eq (by wt) (by wt)
  rwₒ [← arr_comp, comp_into]

theorem arr_outOf [F.MidExact] (m : i.Epi) (s : f.src = i.src) (h : i.ker ≤ f.ker)
    (d : F.Dom i.src) (e : F.Dom i.tgt) (k : F.Dom f.tgt) :
    F.arr (f.outOf i) = (F.arr f).outOf (F.arr i) := by
  symm
  apply outOf_eq (by wt) (by wt)
  rwₒ [← arr_comp, outOf_comp]

namespace Link
variable {F}

theorem arr_into [F.MidExact] (l m n : F.Link) (hf : f :ₒ l.src ⟶ n.src)
    (hi : i :ₒ m.src ⟶ n.src) (a : i.Mono) (h : f.im ≤ i.im) :
    l.arr m (f.into i) = (l.arr n f).into (m.arr n i) := by
  symm
  apply into_eq (by wt) (by wt)
  rwₒ [← arr_comp, comp_into]

theorem arr_outOf [F.MidExact] (l m n : F.Link) (hf : f :ₒ n.src ⟶ m.src)
    (hi : i :ₒ n.src ⟶ l.src) (a : i.Epi) (h : i.ker ≤ f.ker) :
    l.arr m (f.outOf i) = (n.arr m f).outOf (n.arr l i) := by
  symm
  apply outOf_eq (by wt) (by wt)
  rwₒ [← arr_comp, outOf_comp]

/-! ## Linking presentations of subobjects and quotients -/

variable {j : D.Arr}

theorem exists_link_mono_of (l : F.Link) (t : i.tgt = l.src) (t' : j.tgt = l.tgt)
    (a : (F.arr i).Mono) (b : j.Mono) (h : l.iso.map (F.arr i).im = j.im)
    (d : F.Dom i.src) : ∃ m : F.Link, m.src = i.src ∧ m.tgt = j.src ∧ m.arr l i = j := by
  rw [← im_comp] at h
  refine ⟨⟨i.src, j.src, d, _, ?_, iso_into (by wt) b (by wt) h⟩, rfl, rfl, ?_⟩
  · wt
  · exact arr_eq _ _ rfl rfl (comp_into b (by wt) h.le)

theorem exists_link_epi_of (l : F.Link) (s : i.src = l.src) (s' : j.src = l.tgt)
    (a : (F.arr i).Epi) (b : j.Epi) (h : l.iso.map (F.arr i).ker = j.ker)
    (d : F.Dom i.tgt) : ∃ m : F.Link, m.src = i.tgt ∧ m.tgt = j.tgt ∧ l.arr m i = j := by
  have h' : (j ⊚ l.iso).ker = (F.arr i).ker := by
    rwₒ [ker_comp, ← h, Mono.comap_map]
  refine ⟨⟨i.tgt, j.tgt, d, _, ?_, iso_outOf (by wt) a (by wt) h'⟩, rfl, rfl, ?_⟩
  · wt
  · exact arr_eq _ _ s s' (outOf_comp a (by wt) h'.ge).symm

variable [F.PP]

theorem exists_link_mono (l : F.Link) (t : i.tgt = l.src) (t' : j.tgt = l.tgt)
    (a : i.Mono) (b : j.Mono) (h : l.cut i.im = j.im)
    (d : F.Dom i.src) : ∃ m : F.Link, m.src = i.src ∧ m.tgt = j.src ∧ m.arr l i = j := by
  rwₒ [cut_eq, F.cut_im] at h
  exact l.exists_link_mono_of t t' (by wt) b h d

theorem exists_link_epi (l : F.Link) (s : i.src = l.src) (s' : j.src = l.tgt)
    (a : i.Epi) (b : j.Epi) (h : l.cut i.ker = j.ker)
    (d : F.Dom i.tgt) : ∃ m : F.Link, m.src = i.tgt ∧ m.tgt = j.tgt ∧ l.arr m i = j := by
  rwₒ [cut_eq, F.cut_ker] at h
  exact l.exists_link_epi_of s s' (by wt) b h d

section
variable [C.Reg] [D.Reg]

/-- Link on subobjects. -/
def sub (l : F.Link) (U : C.Cut) : F.Link :=
  Classical.epsilon fun m => m.src = l.src.sub U ∧ m.tgt = l.tgt.sub (l.cut U) ∧
    m.arr l (l.src.incl U) = l.tgt.incl (l.cut U)

private theorem sub_spec (l : F.Link) (d : F.Dom (l.src.sub U)) :
    (l.sub U).src = l.src.sub U ∧ (l.sub U).tgt = l.tgt.sub (l.cut U) ∧
    (l.sub U).arr l (l.src.incl U) = l.tgt.incl (l.cut U) := by
  unfold sub
  have h := l.exists_link_mono (i := l.src.incl U) (j := l.tgt.incl (l.cut U))
    (by wt) (by wt) (by wt) (by wt)
    (by rwₒ [im_incl_inf, cut_inf_src, im_incl]) (by wt)
  rw [src_incl, src_incl] at h
  exact Classical.epsilon_spec h

@[simp, wt] theorem src_sub (l : F.Link) (d : F.Dom (l.src.sub U)) :
    (l.sub U).src = l.src.sub U := (l.sub_spec d).1
@[simp, wt] theorem tgt_sub (l : F.Link) (d : F.Dom (l.src.sub U)) :
    (l.sub U).tgt = l.tgt.sub (l.cut U) := (l.sub_spec d).2.1

theorem arr_incl (l : F.Link) (d : F.Dom (l.src.sub U)) :
    (l.sub U).arr l (l.src.incl U) = l.tgt.incl (l.cut U) := (l.sub_spec d).2.2

theorem arr_incl_of (l : F.Link) (h : X = l.src) (d : F.Dom (X.sub U)) :
    (l.sub U).arr l (X.incl U) = l.tgt.incl (l.cut U) := by
  subst X
  exact l.arr_incl d

theorem eq_sub {l m : F.Link} (h : m.src = l.src.sub U)
    (e : m.arr l (l.src.incl U) = l.tgt.incl (l.cut U)) : m = (l.sub U) := by
  have d := h ▸ m.dom
  exact ext_mono (by wt) (e.trans (l.arr_incl d).symm) (by rwₒ [arr_incl]; wt)

@[simp] theorem sub_inf (l : F.Link) (U : C.Cut) :
    l.sub (U ⊓ l.src.full) = l.sub U := by
  unfold sub
  rw [Ob.sub_inf, incl_inf, cut_inf_src]

end

section
variable [C.Coker] [D.Coker]

/-- Link on quotients. -/
def quot (l : F.Link) (U : C.Cut) : F.Link :=
  Classical.epsilon fun m => m.src = l.src.quot U ∧ m.tgt = l.tgt.quot (l.cut U) ∧
    l.arr m (l.src.proj U) = l.tgt.proj (l.cut U)

private theorem quot_spec (l : F.Link) (d : F.Dom (l.src.quot U)) :
    (l.quot U).src = l.src.quot U ∧ (l.quot U).tgt = l.tgt.quot (l.cut U) ∧
    l.arr (l.quot U) (l.src.proj U) = l.tgt.proj (l.cut U) := by
  unfold quot
  have h := l.exists_link_epi (i := l.src.proj U) (j := l.tgt.proj (l.cut U))
    (by wt) (by wt) (by wt) (by wt)
    (by rwₒ [ker_proj_inf, cut_inf_src, ker_proj]) (by wt)
  rw [tgt_proj, tgt_proj] at h
  exact Classical.epsilon_spec h

@[simp, wt] theorem src_quot (l : F.Link) (d : F.Dom (l.src.quot U)) :
    (l.quot U).src = l.src.quot U := (l.quot_spec d).1
@[simp, wt] theorem tgt_quot (l : F.Link) (d : F.Dom (l.src.quot U)) :
    (l.quot U).tgt = l.tgt.quot (l.cut U) := (l.quot_spec d).2.1

theorem arr_proj (l : F.Link) (d : F.Dom (l.src.quot U)) :
    l.arr (l.quot U) (l.src.proj U) = l.tgt.proj (l.cut U) := (l.quot_spec d).2.2

theorem arr_proj_of (l : F.Link) (h : X = l.src) (d : F.Dom (X.quot U)) :
    l.arr (l.quot U) (X.proj U) = l.tgt.proj (l.cut U) := by
  subst X
  exact l.arr_proj d

theorem eq_quot {l m : F.Link} (h : m.src = l.src.quot U)
    (e : l.arr m (l.src.proj U) = l.tgt.proj (l.cut U)) : m = (l.quot U) := by
  have d := h ▸ m.dom
  exact ext_epi (by wt) (by wt) (e.trans (l.arr_proj d).symm) (by rwₒ [arr_proj]; wt)

@[simp] theorem quot_inf (l : F.Link) (U : C.Cut) :
    l.quot (U ⊓ l.src.full) = l.quot U := by
  unfold quot
  rw [Ob.quot_inf, proj_inf, cut_inf_src]

end

theorem arr_subMap [C.Reg] [D.Reg] (l m : F.Link)
    (t : f :ₒ l.src ⟶ m.src) (h : f.map U ≤ V)
    (d : F.Dom (l.src.sub U)) (e : F.Dom (m.src.sub V)) :
    (l.sub U).arr (m.sub V) (f.subMap U V) = (l.arr m f).subMap (l.cut U) (m.cut V) := by
  symm
  apply subMap_eq (by wt)
  rwₒ [tgt_arr, src_arr, ← arr_incl, ← arr_incl, ← arr_comp, ← arr_comp, t.incl_subMap]

theorem arr_quotMap [C.Coker] [D.Coker] (l m : F.Link)
    (t : f :ₒ l.src ⟶ m.src) (h : f.map U ≤ V)
    (d : F.Dom (l.src.quot U)) (e : F.Dom (m.src.quot V)) :
    (l.quot U).arr (m.quot V) (f.quotMap U V) = (l.arr m f).quotMap (l.cut U) (m.cut V) := by
  symm
  apply quotMap_eq (by wt)
  rwₒ [src_arr, tgt_arr, ← arr_proj, ← arr_proj, ← arr_comp, ← arr_comp, t.quotMap_proj]

theorem cmp_sub [C.Reg] [D.Reg] (l m : F.Link)
    (h : l.src = m.src) (d : F.Dom (l.src.sub U)) :
    (l.sub U).cmp (m.sub U) = (l.cmp m).subMap (l.cut U) (m.cut U) := by
  have e : F.Dom (m.src.sub U) := h ▸ d
  rwₒ [← arr_id_cmp (X := l.src.sub U), ← subMap_id,
    arr_subMap _ _ _ (by rw [map_id]; exact inf_le_left) d e, arr_id_cmp]

theorem cmp_quot [C.Coker] [D.Coker] (l m : F.Link)
    (h : l.src = m.src) (d : F.Dom (l.src.quot U)) :
    (l.quot U).cmp (m.quot U) = (l.cmp m).quotMap (l.cut U) (m.cut U) := by
  have e : F.Dom (m.src.quot U) := h ▸ d
  rwₒ [← arr_id_cmp (X := l.src.quot U), ← quotMap_id,
    arr_quotMap _ _ _ (by rw [map_id]; exact inf_le_left) d e, arr_id_cmp]

section
variable [C.Ab] [D.Ab] {L H : C.Cut}

def cell (l : F.Link) (L H : C.Cut) : F.Link :=
  (l.sub H).quot ((l.src.incl H).comap L)

@[simp, wt] theorem src_cell (l : F.Link)
    (d : F.Dom (l.src.sub H)) (e : F.Dom (l.src.cell L H)) :
    (l.cell L H).src = l.src.cell L H := by
  unfold Ob.cell at *
  rwₒ [cell, src_quot, src_sub]

@[simp, wt] theorem tgt_cell (l : F.Link)
    (d : F.Dom (l.src.sub H)) (e : F.Dom (l.src.cell L H)) :
    (l.cell L H).tgt = l.tgt.cell (l.cut L) (l.cut H) := by
  unfold Ob.cell at *
  rwₒ [cell, tgt_quot, tgt_sub, cut_comap _ l, arr_incl]

theorem arr_cls (l : F.Link)
    (d : F.Dom (l.src.sub H)) (e : F.Dom (l.src.cell L H)) :
    (l.sub H).arr (l.cell L H) (l.src.cls L H) = l.tgt.cls (l.cut L) (l.cut H) := by
  unfold Ob.cell at e
  rwₒ [cell, cls, arr_proj_of, tgt_sub, cut_comap _ l, arr_incl, cls]

end

end Link

/-! ## Strict preservation -/

variable [F.PP]

section
variable [C.Reg] [D.Reg] [F.StrictSub]

theorem arr_incl (d : F.Dom X) (e : F.Dom (X.sub U)) (u : U ≤ X.full) :
    F.arr (X.incl U) = (F.ob X).incl (F.cut U) := StrictSub.incl X U d e u

@[wt] theorem ob_sub (d : F.Dom X) (e : F.Dom (X.sub U)) (u : U ≤ X.full) :
    F.ob (X.sub U) = (F.ob X).sub (F.cut U) := by
  simpa using congrArg Arr.src (F.arr_incl d e u)

theorem link_sub (d : F.Dom X) (e : F.Dom (X.sub U)) (u : U ≤ X.full) :
    F.link (X.sub U) = (F.link X).sub U := by
  apply Link.eq_sub (by wt)
  rwₒ [src_link, link_arr, arr_incl, tgt_link, link_cut]

instance (G : D.Map E) [E.Reg] [G.PP] [G.StrictSub] :
    (G.comp F).StrictSub where
  incl _ _ d e u := by
    have s := e.2
    rwₒ [ob_sub] at s
    rwₒ [comp_arr, F.arr_incl, G.arr_incl, comp_ob, comp_cut]

end

instance (P : C.Ob → Prop) [AdditiveDomain P] [C.Reg] :
    (inclusion P).StrictSub where
  incl _ _ _ _ _ := rfl

section
variable [C.Coker] [D.Coker] [F.StrictQuot]

theorem arr_proj (d : F.Dom X) (e : F.Dom (X.quot U)) (u : U ≤ X.full) :
    F.arr (X.proj U) = (F.ob X).proj (F.cut U) := StrictQuot.proj X U d e u

@[wt] theorem ob_quot (d : F.Dom X) (e : F.Dom (X.quot U)) (u : U ≤ X.full) :
    F.ob (X.quot U) = (F.ob X).quot (F.cut U) := by
  simpa using congrArg Arr.tgt (F.arr_proj d e u)

theorem link_quot (d : F.Dom X) (e : F.Dom (X.quot U)) (u : U ≤ X.full) :
    F.link (X.quot U) = (F.link X).quot U := by
  apply Link.eq_quot (by wt)
  rwₒ [src_link, link_arr, arr_proj, tgt_link, link_cut]

instance (G : D.Map E) [E.Coker] [G.PP] [G.StrictQuot] :
    (G.comp F).StrictQuot where
  proj _ _ d e u := by
    have s := e.2
    rwₒ [ob_quot] at s
    rwₒ [comp_arr, F.arr_proj, G.arr_proj, comp_ob, comp_cut]

end

instance (P : C.Ob → Prop) [AdditiveDomain P] [C.Coker] :
    (inclusion P).StrictQuot where
  proj _ _ _ _ _ := rfl

theorem arr_subMap [C.Reg] [D.Reg] [F.StrictSub] (h : f.map U ≤ V)
    (d : F.Dom f.src) (e : F.Dom f.tgt) (s : F.Dom (f.src.sub U)) (t : F.Dom (f.tgt.sub V))
    (u : U ≤ f.src.full) (v : V ≤ f.tgt.full) :
    F.arr (f.subMap U V) = (F.arr f).subMap (F.cut U) (F.cut V) := by
  symm
  apply subMap_eq (by wt)
  rwₒ [tgt_arr, src_arr, ← arr_incl, ← arr_incl, ← arr_comp, ← arr_comp, incl_subMap]

theorem arr_quotMap [C.Coker] [D.Coker] [F.StrictQuot] (h : f.map U ≤ V)
    (d : F.Dom f.src) (e : F.Dom f.tgt) (s : F.Dom (f.src.quot U)) (t : F.Dom (f.tgt.quot V))
    (u : U ≤ f.src.full) (v : V ≤ f.tgt.full) :
    F.arr (f.quotMap U V) = (F.arr f).quotMap (F.cut U) (F.cut V) := by
  symm
  apply quotMap_eq (by wt)
  rwₒ [src_arr, tgt_arr, ← arr_proj, ← arr_proj, ← arr_comp, ← arr_comp, quotMap_proj]

section
variable [C.Ab] [D.Ab] [F.StrictSub] [F.StrictQuot]

theorem arr_cls (d : F.Dom X) (e : F.Dom (X.sub V)) (k : F.Dom (X.cell U V))
    (u : U ≤ X.full) (v : V ≤ X.full) :
    F.arr (X.cls U V) = (F.ob X).cls (F.cut U) (F.cut V) := by
  unfold Ob.cell at k
  rwₒ [cls, arr_proj, ob_sub, cut_comap, arr_incl, cls]

@[wt] theorem ob_cell (d : F.Dom X) (e : F.Dom (X.sub V)) (k : F.Dom (X.cell U V))
    (u : U ≤ X.full) (v : V ≤ X.full) :
    F.ob (X.cell U V) = (F.ob X).cell (F.cut U) (F.cut V) := by
  simpa using congrArg Arr.tgt (F.arr_cls d e k u v)

theorem link_cell (d : F.Dom X) (e : F.Dom (X.sub V)) (k : F.Dom (X.cell U V))
    (v : V ≤ X.full) :
    F.link (X.cell U V) = (F.link X).cell U V := by
  unfold Ob.cell at k
  rwₒ [Ob.cell, link_quot, link_sub, Link.cell, src_link]

end

end OAI.NumberTheory.BSD.RADCOM.Sheet.Map
