module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.TensorComp

/-!
# Composition of links

Both functional `m.comp l` and relational `l.Seq m n` APIs.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Map

open Ob Arr
variable {C D E : Sheet} {F : C.Map D} {G : D.Map E}

namespace Link

variable {l l' : F.Link} {m m' : G.Link} {n n' : (G.comp F).Link}
variable {X : C.Ob} {U : C.Cut} {f : C.Arr}

def comp (m : G.Link) (l : F.Link) : (G.comp F).Link :=
  (G.comp F).linkOf l.src m.tgt (m.iso ⊚ G.arr l.iso)

theorem dom_ob_iff (G : D.Map E) (l : F.Link) :
    G.Dom (F.ob l.src) ↔ G.Dom l.tgt := by
  rw [← src_iso, ← tgt_iso, G.dom_iso_iff l.isIso]

theorem comp_dom_iff (G : D.Map E) (l : F.Link) :
    (G.comp F).Dom l.src ↔ G.Dom l.tgt := by
  rw [Map.comp_dom, dom_ob_iff, and_iff_right l.dom]

theorem dom_comp (h : l.tgt = m.src) : (G.comp F).Dom l.src := by
  rw [comp_dom_iff]
  wt

section
variable (h : l.tgt = m.src)
include h

private theorem comp_aux :
    (m.comp l).src = l.src ∧ (m.comp l).tgt = m.tgt ∧
    (m.comp l).iso = m.iso ⊚ G.arr l.iso := by
  have := dom_comp h
  rwₒ [comp, linkOf_eq]
  exact ⟨rfl, rfl, rfl⟩

@[wt] theorem src_comp : (m.comp l).src = l.src := (comp_aux h).1
@[wt] theorem tgt_comp : (m.comp l).tgt = m.tgt := (comp_aux h).2.1
theorem iso_comp : (m.comp l).iso = m.iso ⊚ G.arr l.iso := (comp_aux h).2.2

theorem comp_arr (h' : l'.tgt = m'.src) (t : f :ₒ l.src ⟶ l'.src) :
    (m.comp l).arr (m'.comp l') f = m.arr m' (l.arr l' f) := by
  have := dom_comp h
  have := dom_comp h'
  apply arr_eq _ _ (by wt) (by wt)
  rwₒ [iso_comp, ← comp_assoc, arr_iso, comp_assoc, ← G.arr_comp, arr_iso,
    G.arr_comp, iso_comp, Map.comp_arr, comp_assoc]

theorem comp_cut [F.PP] [G.PP] (U : C.Cut) :
    (m.comp l).cut U = m.cut (l.cut U) := by
  have := dom_comp h
  rwₒ [cut_eq m, Link.cut, iso_comp, map_comp, src_comp, Map.comp_cut,
    ← G.cut_map]
  rfl

theorem comp_cmp (h' : l'.tgt = m'.src) (s : l.src = l'.src) :
    (m.comp l).cmp (m'.comp l') = m.arr m' (l.cmp l') := by
  rwₒ [← arr_id_cmp _ _ (src_comp h).symm, comp_arr, arr_id_cmp]

end

theorem comp_zero : (0 : G.Link).comp (0 : F.Link) = 0 :=
  eq_zero (by wt) (by wt)

theorem comp_plus (h : l.tgt = m.src) (h' : l'.tgt = m'.src) :
    (m ⊞ m').comp (l ⊞ l') = m.comp l ⊞ m'.comp l' := by
  apply eq_plus (by wt)
  · rwₒ [comp_arr, arr_fst_of, arr_fst_of, tgt_comp, tgt_comp]
  · rwₒ [comp_arr, arr_snd_of, arr_snd_of, tgt_comp, tgt_comp]

section
variable [F.PP] [G.PP]

theorem mid_sub [C.Reg] [D.Reg] [E.Reg] (h : l.tgt = m.src)
    (d : (G.comp F).Dom (l.src.sub U)) :
    (l.sub U).tgt = (m.sub (l.cut U)).src := by
  have : G.Dom (m.src.sub (l.cut U)) := by
    rwₒ [← h, ← l.tgt_sub, ← comp_dom_iff, src_sub]
    exact d
  wt

theorem comp_sub [C.Reg] [D.Reg] [E.Reg] (h : l.tgt = m.src)
    (d : (G.comp F).Dom (l.src.sub U)) :
    (m.comp l).sub U = (m.sub (l.cut U)).comp (l.sub U) := by
  have e : G.Dom (m.src.sub (l.cut U)) := by
    rwₒ [← h, ← l.tgt_sub, ← comp_dom_iff, src_sub]
    exact d
  have k := mid_sub h d
  symm
  apply eq_sub (by wt)
  rwₒ [comp_arr, arr_incl_of, arr_incl_of, tgt_comp, comp_cut]

theorem mid_quot [C.Coker] [D.Coker] [E.Coker] (h : l.tgt = m.src)
    (d : (G.comp F).Dom (l.src.quot U)) :
    (l.quot U).tgt = (m.quot (l.cut U)).src := by
  have : G.Dom (m.src.quot (l.cut U)) := by
    rwₒ [← h, ← l.tgt_quot, ← comp_dom_iff, src_quot]
    exact d
  wt

theorem comp_quot [C.Coker] [D.Coker] [E.Coker] (h : l.tgt = m.src)
    (d : (G.comp F).Dom (l.src.quot U)) :
    (m.comp l).quot U = (m.quot (l.cut U)).comp (l.quot U) := by
  have e : G.Dom (m.src.quot (l.cut U)) := by
    rwₒ [← h, ← l.tgt_quot, ← comp_dom_iff, src_quot]
    exact d
  have k := mid_quot h d
  symm
  apply eq_quot (by wt)
  rwₒ [comp_arr, arr_proj_of, arr_proj_of, tgt_comp, comp_cut]

end

section
variable [C.Tensor] [D.Tensor] [E.Tensor]

theorem comp_tag [C.Tag] [D.Tag] [E.Tag] (h : l.tgt = m.src) (r : ℝ) :
    (m.tag r).comp (l.tag r) = (m.comp l).tag r := by
  apply eq_tag (by wt)
  rwₒ [comp_arr, arr_enter_of, arr_enter_of, tgt_comp]

variable [F.Sym] [G.Sym]

theorem comp_one : (1 : G.Link).comp (1 : F.Link) = 1 := by
  apply ext (by wt)
  rwₒ [iso_comp, iso_one, iso_one, iso_one, comp_unit]

theorem comp_mul (h : l.tgt = m.src) (h' : l'.tgt = m'.src) :
    (m * m').comp (l * l') = m.comp l * m'.comp l' := by
  have := dom_comp h
  have := dom_comp h'
  have := (G.comp F).dom_mul (dom_comp h) (dom_comp h')
  apply ext (by wt)
  rwₒ [iso_comp, iso_mul, iso_mul, iso_mul, iso_comp, iso_comp, G.arr_comp,
    comp_mul_comp, src_comp, src_comp, comp_split, comp_assoc, comp_assoc,
    ← comp_assoc (G.arr l.iso * G.arr l'.iso), G.split_nat_src,
    tgt_iso, tgt_iso, h, h', comp_assoc]
end

/-- n is the composite link. -/
def Seq (l : F.Link) (m : G.Link) (n : (G.comp F).Link) : Prop :=
  l.tgt = m.src ∧ m.comp l = n

theorem seq (h : l.tgt = m.src) : l.Seq m (m.comp l) := ⟨h, rfl⟩

namespace Seq

section
variable (p : l.Seq m n)
include p

theorem mid : l.tgt = m.src := p.1
theorem comp : m.comp l = n := p.2
theorem src : n.src = l.src := p.comp ▸ src_comp p.mid
theorem tgt : n.tgt = m.tgt := p.comp ▸ tgt_comp p.mid
theorem iso : n.iso = m.iso ⊚ G.arr l.iso := p.comp ▸ iso_comp p.mid

theorem arr (p' : l'.Seq m' n') (t : f :ₒ l.src ⟶ l'.src) :
    n.arr n' f = m.arr m' (l.arr l' f) := by
  rw [← p.comp, ← p'.comp, comp_arr p.mid p'.mid t]

theorem cmp (p' : l'.Seq m' n') (s : l.src = l'.src) :
    n.cmp n' = m.arr m' (l.cmp l') := by
  rw [← p.comp, ← p'.comp, comp_cmp p.mid p'.mid s]

theorem cut [F.PP] [G.PP] (U : C.Cut) :
    n.cut U = m.cut (l.cut U) := by rw [← p.comp, comp_cut p.mid]

theorem uniq (p' : l.Seq m n') : n = n' := p.comp.symm.trans p'.comp

theorem uniq_right (p' : l.Seq m' n) : m = m' := by
  apply ext (p.mid.symm.trans p'.mid)
  have := dom_comp p.mid
  have i := G.iso_arr l.isIso (by wt)
  exact i.epi.cancel (by rw [Map.tgt_arr, tgt_iso, p.mid, src_iso])
    (by rw [Map.tgt_arr, tgt_iso, p'.mid, src_iso]) (p.iso.symm.trans p'.iso)

theorem uniq_left [G.Faithful] (p' : l'.Seq m n) : l = l' := by
  have h := p.src.symm.trans p'.src
  apply ext h
  have d := dom_comp p.mid
  have d' := dom_comp p'.mid
  have k := p.mid
  have k' := p'.mid
  apply Faithful.inj (F := G) (by wt) (by wt) (by wt)
  exact m.isIso.mono.cancel (by wt) (by wt) (p.iso.symm.trans p'.iso)

theorem plus (p' : l'.Seq m' n') : (l ⊞ l').Seq (m ⊞ m') (n ⊞ n') := by
  refine ⟨by rw [tgt_plus, src_plus, p.mid, p'.mid], ?_⟩
  rw [comp_plus p.mid p'.mid, p.comp, p'.comp]

theorem sub [F.PP] [G.PP] [C.Reg] [D.Reg] [E.Reg]
    (d : (G.comp F).Dom (l.src.sub U)) :
    (l.sub U).Seq (m.sub (l.cut U)) (n.sub U) :=
  ⟨mid_sub p.mid d, by rw [← comp_sub p.mid d, p.comp]⟩

theorem quot [F.PP] [G.PP] [C.Coker] [D.Coker] [E.Coker]
    (d : (G.comp F).Dom (l.src.quot U)) :
    (l.quot U).Seq (m.quot (l.cut U)) (n.quot U) :=
  ⟨mid_quot p.mid d, by rw [← comp_quot p.mid d, p.comp]⟩

variable [C.Tensor] [D.Tensor] [E.Tensor]

theorem tag [C.Tag] [D.Tag] [E.Tag] (r : ℝ) :
    (l.tag r).Seq (m.tag r) (n.tag r) :=
  ⟨by rw [tgt_tag, src_tag, p.mid], by rw [comp_tag p.mid, p.comp]⟩

theorem mul [F.Sym] [G.Sym] (p' : l'.Seq m' n') :
    (l * l').Seq (m * m') (n * n') :=
  ⟨by rw [tgt_mul, src_mul, p.mid, p'.mid],
   by rw [comp_mul p.mid p'.mid, p.comp, p'.comp]⟩

end

theorem zero : (0 : F.Link).Seq (0 : G.Link) 0 := ⟨by wt, comp_zero⟩

theorem one [C.Tensor] [D.Tensor] [E.Tensor] [F.Sym] [G.Sym] :
    (1 : F.Link).Seq (1 : G.Link) 1 := ⟨by wt, comp_one⟩

end Seq

theorem seq_of (h : l.tgt = m.src) (s : n.src = l.src)
    (e : n.iso = m.iso ⊚ G.arr l.iso) : l.Seq m n := by
  refine ⟨h, ext (by wt) ?_⟩
  rwₒ [iso_comp, e]

/-- Factor the composite link through a prescribed first link. -/
def factor (n : (G.comp F).Link) (l : F.Link) : G.Link :=
  G.linkOf l.tgt n.tgt (n.iso ⊚ (G.arr l.iso).inv)

theorem seq_factor (h : n.src = l.src) : l.Seq (n.factor l) n := by
  have d : (G.comp F).Dom l.src := h ▸ n.dom
  have := (comp_dom_iff G l).mp d
  apply seq_of _ h
  · rwₒ [factor, iso_linkOf, comp_assoc, Iso.inv_comp, comp_id]
  · rwₒ [factor, src_linkOf]

@[wt] theorem src_factor (h : n.src = l.src) : (n.factor l).src = l.tgt :=
  (seq_factor h).mid.symm
@[wt] theorem tgt_factor (h : n.src = l.src) : (n.factor l).tgt = n.tgt :=
  (seq_factor h).tgt.symm

theorem Seq.factor (p : l.Seq m n) : n.factor l = m :=
  (seq_factor p.src).uniq_right p

end Link

theorem comp_link {X : C.Ob} (d : (G.comp F).Dom X) :
    (G.comp F).link X = (G.link (F.ob X)).comp (F.link X) := by
  apply Link.ext (by wt)
  rwₒ [iso_link, Link.iso_comp, iso_link, iso_link, arr_id, comp_ob, id_comp]

theorem seq_link {X : C.Ob} (d : (G.comp F).Dom X) :
    (F.link X).Seq (G.link (F.ob X)) ((G.comp F).link X) :=
  ⟨by wt, (comp_link d).symm⟩

end OAI.NumberTheory.BSD.RADCOM.Sheet.Map
