module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Link

/-!
# Map PP API

* cut preservation, exactness;
* linked cut preservation;
* inclusion and composition;
* builder of PP action from hostwise action (`PPData`).

-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Map

open Ob Arr

variable {C D E : Sheet} (F : C.Map D)
variable {X Y : C.Ob} {U V : C.Cut} {f g : C.Arr}

section
variable [F.PP]

@[simp] theorem cut_bot : F.cut ⊥ = ⊥ := PP.bot

theorem cut_sup (U V : C.Cut) : F.cut (U ⊔ V) = F.cut U ⊔ F.cut V := PP.sup _ _

theorem cut_finset_sup {ι : Type*} (s : Finset ι) (U : ι → C.Cut) :
    F.cut (s.sup U) = s.sup (fun i => F.cut (U i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ _ ih => simp [cut_sup, ih]

@[simp] theorem cut_full (d : F.Dom X) : F.cut X.full = (F.ob X).full := PP.full X d

theorem cut_mono : Monotone F.cut := by
  intro U V h
  rw [← sup_eq_right, ← cut_sup, sup_eq_right.mpr h]

@[wt] theorem cut_le_full (d : F.Dom X) (u : U ≤ X.full) : F.cut U ≤ (F.ob X).full := by
  rw [← F.cut_full d]; exact F.cut_mono u

@[wt] theorem cut_le_src (d : F.Dom f.src) (u : U ≤ f.src.full) :
    F.cut U ≤ (F.arr f).src.full := by rw [src_arr]; wt
@[wt] theorem cut_le_tgt (d : F.Dom f.tgt) (u : U ≤ f.tgt.full) :
    F.cut U ≤ (F.arr f).tgt.full := by rw [tgt_arr]; wt

theorem cut_inf (d : F.Dom X) (u : U ≤ X.full) (v : V ≤ X.full) :
    F.cut (U ⊓ V) = F.cut U ⊓ F.cut V := PP.inf _ _ d u v
theorem cut_map (d : F.Dom f.src) (e : F.Dom f.tgt) (u : U ≤ f.src.full) :
    F.cut (f.map U) = (F.arr f).map (F.cut U) := PP.map _ _ d e u
theorem cut_comap (d : F.Dom f.src) (e : F.Dom f.tgt) (u : U ≤ f.tgt.full) :
    F.cut (f.comap U) = (F.arr f).comap (F.cut U) := PP.comap _ _ d e u
theorem cut_im (d : F.Dom f.src) (e : F.Dom f.tgt) :
    F.cut f.im = (F.arr f).im := by rwₒ [im, cut_map, cut_full, map_full]
theorem cut_ker (d : F.Dom f.src) (e : F.Dom f.tgt) :
    F.cut f.ker = (F.arr f).ker := by rwₒ [ker, cut_comap, cut_bot, comap_bot]

instance (priority := 100) : F.MidExact where
  mid h d e k := by
    have m := h.mid
    exact ⟨by wt, by rw [← cut_im F d e, h.eq, cut_ker F (m ▸ e) k]⟩

end

theorem exact_arr [F.MidExact] (h : Exact f g)
    (d : F.Dom f.src) (e : F.Dom f.tgt) (k : F.Dom g.tgt) :
    Exact (F.arr f) (F.arr g) := MidExact.mid h d e k

theorem shortExact_arr [F.ExactOn] (h : ShortExact f g)
    (d : F.Dom f.src) (e : F.Dom f.tgt) (k : F.Dom g.tgt) :
    ShortExact (F.arr f) (F.arr g) := ExactOn.short h d e k

@[wt] theorem mono_arr [F.MidExact] (h : f.Mono) (d : F.Dom f.src) (e : F.Dom f.tgt) :
    (F.arr f).Mono := by
  have k : Exact (f.src.zero f.src) f := ⟨rfl, by rw [im_zero, h.ker]⟩
  rw [Mono, ← (F.exact_arr k d d e).eq, F.arr_zero d d, im_zero]

@[wt] theorem epi_arr [F.MidExact] (h : f.Epi) (d : F.Dom f.src) (e : F.Dom f.tgt) :
    (F.arr f).Epi := by
  have k : Exact f (f.tgt.zero f.tgt) := ⟨rfl, by rw [ker_zero, h.im]⟩
  rw [Epi, (F.exact_arr k d e e).eq, F.arr_zero e e, ker_zero, tgt_arr]

instance (priority := 100) [F.MidExact] : F.ExactOn where
  short h d e k := ⟨F.exact_arr h.toExact d e k, F.mono_arr h.mono d e,
    F.epi_arr h.epi (h.mid ▸ e) k⟩

namespace Link
variable {F}

theorem im_arr (l m : F.Link) (h : f.src = l.src) :
    (l.arr m f).im = m.iso.map (F.arr f).im := by
  rwₒ [arr, im_comp, Epi.im_comp]

theorem ker_arr (l m : F.Link) (h : f :ₒ l.src ⟶ m.src) :
    (l.arr m f).ker = l.iso.map (F.arr f).ker := by
  rwₒ [arr, Mono.ker_comp, ker_comp, Iso.comap_inv]

private theorem exact_arr_aux (l m n : F.Link) (hf : f :ₒ l.src ⟶ m.src)
    (hg : g :ₒ m.src ⟶ n.src) (h : Exact (F.arr f) (F.arr g)) :
    Exact (l.arr m f) (m.arr n g) :=
  ⟨by wt, by rwₒ [im_arr, ker_arr, h.eq]⟩

theorem exact_arr [F.MidExact] (l m n : F.Link) (hf : f :ₒ l.src ⟶ m.src)
    (hg : g :ₒ m.src ⟶ n.src) (h : Exact f g) :
    Exact (l.arr m f) (m.arr n g) :=
  exact_arr_aux l m n hf hg (F.exact_arr h (by wt) (by wt) (by wt))

theorem shortExact_arr [F.ExactOn] (l m n : F.Link) (hf : f :ₒ l.src ⟶ m.src)
    (hg : g :ₒ m.src ⟶ n.src) (h : ShortExact f g) :
    ShortExact (l.arr m f) (m.arr n g) := by
  have k := F.shortExact_arr h (by wt) (by wt) (by wt)
  have := k.mono
  have := k.epi
  exact ⟨exact_arr_aux l m n hf hg k.toExact, by unfold arr; wt, by unfold arr; wt⟩

@[wt] theorem mono_arr [F.MidExact] (l m : F.Link) (hf : f :ₒ l.src ⟶ m.src)
    (h : f.Mono) : (l.arr m f).Mono := by unfold arr; wt

@[wt] theorem epi_arr [F.MidExact] (l m : F.Link) (hf : f :ₒ l.src ⟶ m.src)
    (h : f.Epi) : (l.arr m f).Epi := by unfold arr; wt

variable [F.PP]

@[wt] theorem cut_le_full (l : F.Link) (U : C.Cut) : l.cut U ≤ l.tgt.full := by
  unfold cut; wt

theorem cut_inf_src (l : F.Link) (U : C.Cut) : l.cut (U ⊓ l.src.full) = l.cut U := by
  simp [cut]

theorem cut_eq (l : F.Link) (h : U ≤ l.src.full) : l.cut U = l.iso.map (F.cut U) := by
  rw [cut, inf_eq_left.mpr h]

@[simp] theorem cut_bot (l : F.Link) : l.cut ⊥ = ⊥ := by simp [cut]

theorem cut_sup (l : F.Link) (U V : C.Cut) :
    l.cut (U ⊔ V) = l.cut U ⊔ l.cut V := by
  unfold cut
  rw [Cut.sup_inf_full_distrib, F.cut_sup, map_sup]

theorem cut_mono (l : F.Link) : Monotone l.cut := by
  intro U V h
  rw [← sup_eq_right, ← cut_sup, sup_eq_right.mpr h]

theorem cut_finset_sup {ι : Type*} (l : F.Link) (s : Finset ι) (U : ι → C.Cut) :
    l.cut (s.sup U) = s.sup (fun i => l.cut (U i)) := by
  unfold cut
  rw [Cut.finset_sup_inf_full_distrib, F.cut_finset_sup, map_finset_sup]

theorem cut_inf (l : F.Link) (U V : C.Cut) :
    l.cut (U ⊓ V) = l.cut U ⊓ l.cut V := by
  unfold cut
  rwₒ [← Mono.map_inf, ← F.cut_inf l.dom, inf_inf_inf_comm U _ V, inf_idem]

@[simp] theorem cut_full (l : F.Link) : l.cut l.src.full = l.tgt.full := by
  rwₒ [cut_eq, F.cut_full, map_full, Epi.im, tgt_iso]

theorem cut_full_of (l : F.Link) (h : X = l.src) :
    l.cut X.full = l.tgt.full := h ▸ cut_full l

theorem comap_cut (l : F.Link) (U : C.Cut) :
    l.iso.comap (l.cut U) = F.cut (U ⊓ l.src.full) := by
  rwₒ [cut, Mono.comap_map]

theorem cut_map (l m : F.Link) (U : C.Cut) (h : f :ₒ l.src ⟶ m.src) :
    m.cut (f.map U) = (l.arr m f).map (l.cut U) := by
  rwₒ [cut_eq, cut, ← map_comp, arr_iso, map_comp, ← F.cut_map, ← h.src, map_inf_src]

theorem cut_comap (l m : F.Link) (U : C.Cut) (h : f :ₒ l.src ⟶ m.src) :
    l.cut (f.comap U) = (l.arr m f).comap (m.cut U) := by
  apply (l.isIso.epi.comap_inj (by wt) (by wt)).mp
  rwₒ [comap_cut, inf_eq_left.mpr, ← comap_comp, arr_iso, comap_comp, comap_cut,
    ← F.cut_comap, ← h.tgt, comap_inf_tgt]

theorem cut_im (l m : F.Link) (h : f :ₒ l.src ⟶ m.src) :
    m.cut f.im = (l.arr m f).im := by
  rwₒ [cut_eq, F.cut_im, im_arr]

theorem cut_ker (l m : F.Link) (h : f :ₒ l.src ⟶ m.src) :
    l.cut f.ker = (l.arr m f).ker := by
  rwₒ [cut_eq, F.cut_ker, ker_arr]

theorem cmp_cut (l m : F.Link) (U : C.Cut) (h : l.src = m.src) :
    (l.cmp m).map (l.cut U) = m.cut U := by
  unfold cut
  rwₒ [← map_comp, cmp_iso, h]

theorem cut_box (l m : F.Link) (U V : C.Cut) (h : X = l.src) (k : Y = m.src) :
    (l ⊞ m).cut (X.box Y U V) = l.tgt.box m.tgt (l.cut U) (m.cut V) := by
  rwₒ [box, cut_sup, cut_map l, cut_map m, arr_inl_of, arr_inr_of, box]

theorem cut_graph (l m : F.Link) (h : f :ₒ l.src ⟶ m.src) :
    (l ⊞ m).cut f.graph = (l.arr m f).graph := by
  rwₒ [graph, cut_im l, arr_pair, arr_id_of, graph, src_arr]

end Link

section
variable [F.PP]

theorem link_cut (d : F.Dom X) (u : U ≤ X.full) : (F.link X).cut U = F.cut U := by
  rwₒ [Link.cut_eq, iso_link, map_id, inf_eq_left.mpr]

theorem addator_box (d : F.Dom X) (e : F.Dom Y) (u : U ≤ X.full) (v : V ≤ Y.full) :
    (F.addator X Y).map (F.cut (X.box Y U V)) =
      (F.ob X).box (F.ob Y) (F.cut U) (F.cut V) := by
  rwₒ [← iso_plus_link, ← Link.cut_eq, Link.cut_box, link_cut, link_cut, tgt_link, tgt_link]

theorem addator_graph (d : F.Dom f.src) (e : F.Dom f.tgt) :
    (F.addator f.src f.tgt).map (F.cut f.graph) = (F.arr f).graph := by
  rwₒ [← iso_plus_link, ← Link.cut_eq, Link.cut_graph, link_arr]

variable [F.StrictAdd]

theorem cut_box (d : F.Dom X) (e : F.Dom Y) (u : U ≤ X.full) (v : V ≤ Y.full) :
    F.cut (X.box Y U V) = (F.ob X).box (F.ob Y) (F.cut U) (F.cut V) := by
  rwₒ [box, cut_sup, cut_map, cut_map, arr_inl, arr_inr, box]

theorem cut_graph (d : F.Dom f.src) (e : F.Dom f.tgt) :
    F.cut f.graph = (F.arr f).graph := by
  rwₒ [graph, cut_im, arr_pair, arr_id, graph, src_arr]

end

section
variable (P : C.Ob → Prop) [AdditiveDomain P]
instance : (inclusion P).PP where
  cut U := U
  bot := rfl
  sup _ _ := rfl
  full _ _ := rfl
  inf _ _ _ _ _ _ := rfl
  map _ _ _ _ _ := rfl
  comap _ _ _ _ _ := rfl
@[simp] theorem inclusion_cut (U) : (inclusion P).cut U = U := rfl
end

section
variable (G : D.Map E)

instance [F.ExactOn] [G.ExactOn] : (G.comp F).ExactOn where
  short h d e k := G.shortExact_arr (F.shortExact_arr h d.1 e.1 k.1) (by wt) (by wt) (by wt)

instance [F.MidExact] [G.MidExact] : (G.comp F).MidExact where
  mid h d e k := G.exact_arr (F.exact_arr h d.1 e.1 k.1) (by wt) (by wt) (by wt)

instance [F.PP] [G.PP] : (G.comp F).PP where
  cut U := G.cut (F.cut U)
  bot := by simp
  sup _ _ := by simp [cut_sup]
  full _ d := by rwₒ [F.cut_full, G.cut_full, comp_ob]
  inf _ _ _ d _ _ := by rwₒ [F.cut_inf d.1, G.cut_inf d.2]
  map _ _ _ _ _ := by rwₒ [F.cut_map, G.cut_map, comp_arr]
  comap _ _ _ _ _ := by rwₒ [F.cut_comap, G.cut_comap, comp_arr]

@[simp] theorem comp_cut (G : D.Map E) (F : C.Map D) [F.PP] [G.PP] (U) :
    (G.comp F).cut U = G.cut (F.cut U) := rfl
end

/-- Hostwise presentation of PP action. -/
structure PPData where
  cut : C.Ob → C.Cut → D.Cut
  bot {X : C.Ob} : F.Dom X → cut X ⊥ = ⊥
  full {X : C.Ob} : F.Dom X → cut X X.full = (F.ob X).full
  sup {X : C.Ob} {U V : C.Cut} : F.Dom X → U ≤ X.full → V ≤ X.full →
    cut X (U ⊔ V) = cut X U ⊔ cut X V
  inf {X : C.Ob} {U V : C.Cut} : F.Dom X → U ≤ X.full → V ≤ X.full →
    cut X (U ⊓ V) = cut X U ⊓ cut X V
  map {f : C.Arr} {U : C.Cut} : F.Dom f.src → F.Dom f.tgt → U ≤ f.src.full →
    cut f.tgt (f.map U) = (F.arr f).map (cut f.src U)
  comap {f : C.Arr} {U : C.Cut} : F.Dom f.src → F.Dom f.tgt → U ≤ f.tgt.full →
    cut f.src (f.comap U) = (F.arr f).comap (cut f.tgt U)

namespace PPData
variable {F} (p : F.PPData)

open Classical in
def piece (X : C.Ob) (U : C.Cut) : D.Cut := if F.Dom X then p.cut X U else ⊥

theorem piece_bot (X : C.Ob) : p.piece X ⊥ = ⊥ := by
  unfold piece
  split
  · exact p.bot (by assumption)
  · rfl

theorem extend_eq (d : F.Dom X) (u : U ≤ X.full) :
    Cut.extend p.piece U = p.cut X U := by
  rw [Cut.extend_single _ p.piece_bot u, piece, ite_eq_left d]

/-- Build PP action, extending via joins, zero outside domain on each host. -/
@[instance_reducible] def pp : F.PP where
  cut := Cut.extend p.piece
  bot := Cut.extend_bot _
  full _ d := by rwₒ [p.extend_eq d, p.full d]
  sup := Cut.extend_sup _ p.piece_bot (by
    intro X U V u v
    by_cases d : F.Dom X
    · simpa [piece, d] using p.sup d u v
    · simp [piece, d])
  inf _ _ _ d _ _ := by rwₒ [p.extend_eq d, p.extend_eq d, p.extend_eq d, p.inf d]
  map _ _ d e _ := by rwₒ [p.extend_eq e, p.extend_eq d, p.map]
  comap _ _ d e _ := by rwₒ [p.extend_eq d, p.extend_eq e, p.comap]

theorem cut_eq (d : F.Dom X) (u : U ≤ X.full) :
    letI := p.pp
    F.cut U = p.cut X U := p.extend_eq d u

end PPData

end OAI.NumberTheory.BSD.RADCOM.Sheet.Map
