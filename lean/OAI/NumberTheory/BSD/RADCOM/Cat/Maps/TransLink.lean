module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Trans

/-!
# Comparing links across transformations

`η.cmp l m` goes between link targets for two links with same source.
`η.Rel l m` says links match, i.e. this comparison is identity.
An isomorphism of functors respecting cuts and tensor thus identifies links
(in-domain), preserving all link operations.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Map.Trans

open Ob Arr

variable {C D : Sheet} {F G H : C.Map D}
variable {η : F.Trans G} {θ : G.Trans H}
variable {l l' : F.Link} {m m' : G.Link} {n : H.Link}
variable {f : C.Arr} {U : C.Cut}

section
variable (η : F.Trans G)

def cmp (l : F.Link) (m : G.Link) : D.Arr :=
  m.iso ⊚ η.app l.src ⊚ l.iso.inv

@[simp, wt] theorem src_cmp (l m) : (η.cmp l m).src = l.tgt := by simp [cmp]
@[simp, wt] theorem tgt_cmp (l m) : (η.cmp l m).tgt = m.tgt := by simp [cmp]

theorem cmp_iso (l m) : η.cmp l m ⊚ l.iso = m.iso ⊚ η.app l.src := by
  rwₒ [cmp, comp_assoc, comp_assoc, Iso.inv_comp, comp_id]

theorem cmp_eq {a : D.Arr} (t : a.src = l.tgt)
    (e : a ⊚ l.iso = m.iso ⊚ η.app l.src) : η.cmp l m = a := by
  apply l.isIso.epi.cancel (by wt) (by wt)
  rw [cmp_iso, e]

@[wt] theorem iso_cmp (h : l.src = m.src) (i : (η.app l.src).Iso) : (η.cmp l m).Iso := by
  rw [cmp]
  wt

theorem cmp_natural (h : l.src = m.src) (_h' : l'.src = m'.src)
    (t : f :ₒ l.src ⟶ l'.src) :
    m.arr m' f ⊚ η.cmp l m = η.cmp l' m' ⊚ l.arr l' f := by
  apply l.isIso.epi.cancel (by wt) (by wt)
  rwₒ [comp_assoc, cmp_iso, ← comp_assoc, Link.arr_iso, comp_assoc,
    η.natural_on t l.dom l'.dom,
    comp_assoc (η.cmp l' m'), Link.arr_iso, ← comp_assoc (η.cmp l' m'),
    cmp_iso, comp_assoc]

theorem cmp_link {X} (d : F.Dom X) : η.cmp (F.link X) (G.link X) = η.app X := by
  have := η.dom d
  apply cmp_eq _ (by wt)
  rwₒ [iso_link, comp_id, iso_link, id_comp, src_link]

theorem cmp_plus (h : l.src = m.src) (h' : l'.src = m'.src) :
    η.cmp (l ⊞ l') (m ⊞ m') = η.cmp l m ⊞ η.cmp l' m' := by
  have e : (l ⊞ l').src = (m ⊞ m').src := by wt
  apply tgt_plus_ext (X := m.tgt) (Y := m'.tgt) (by wt) (by wt)
  · rwₒ [fst_plus, src_cmp, src_cmp, ← Link.arr_fst m m', cmp_natural _ e h,
      Link.arr_fst_of]
  · rwₒ [snd_plus, src_cmp, src_cmp, ← Link.arr_snd m m', cmp_natural _ e h',
      Link.arr_snd_of]

end

theorem refl_cmp (l l' : F.Link) : (refl F).cmp l l' = l.cmp l' := by
  rwₒ [cmp, refl_app, id_comp, Link.cmp]

theorem comp_cmp (θ : G.Trans H) (η : F.Trans G) (h : l.src = m.src) (n : H.Link) :
    (θ.comp η).cmp l n = θ.cmp m n ⊚ η.cmp l m := by
  apply cmp_eq _ (by wt)
  rw [comp_assoc, cmp_iso, ← comp_assoc, cmp_iso, comp_app, h, comp_assoc]

section
variable [C.Tensor] [D.Tensor] [F.Sym] [G.Sym]

theorem Monoidal.cmp_one (k : η.Monoidal) : η.cmp 1 1 = 1 := by
  apply cmp_eq _ (by wt)
  rwₒ [Link.iso_one, Link.iso_one, Link.src_one, k.unit, ← id_one, id_comp]

theorem Monoidal.cmp_mul (k : η.Monoidal) (h : l.src = m.src) (h' : l'.src = m'.src) :
    η.cmp (l * l') (m * m') = η.cmp l m * η.cmp l' m' := by
  apply cmp_eq _ (by wt)
  rwₒ [Link.iso_mul, ← comp_assoc, ← comp_mul_comp, cmp_iso, cmp_iso,
    comp_mul_comp, comp_assoc, ← k.split _ _ l.dom l'.dom,
    Link.iso_mul, comp_assoc, Link.src_mul, h, h']
end

section
variable [F.PP] [G.PP]

theorem Pres.cmp_cut (p : η.Pres) (h : l.src = m.src) (U : C.Cut) :
    (η.cmp l m).map (l.cut U) ≤ m.cut U := by
  rw [Link.cut, Link.cut, ← map_comp, cmp_iso, map_comp, ← h]
  exact m.iso.map_mono (p _ l.dom _ inf_le_right)

theorem Respects.cmp_cut (p : η.Respects) (h : l.src = m.src) (U : C.Cut) :
    (η.cmp l m).map (l.cut U) = m.cut U := by
  rw [Link.cut, Link.cut, ← map_comp, cmp_iso, map_comp, ← h,
    p.map_cut l.dom inf_le_right]

theorem cmp_sub [C.Reg] [D.Reg] (η : F.Trans G)
    (h : l.src = m.src) (d : F.Dom (l.src.sub U)) :
    η.cmp (l.sub U) (m.sub U) = (η.cmp l m).subMap (l.cut U) (m.cut U) := by
  have d' : F.Dom (m.src.sub U) := h ▸ d
  have := η.dom d'
  have e : (l.sub U).src = (m.sub U).src := by wt
  symm
  apply subMap_eq (by wt)
  rwₒ [src_cmp, tgt_cmp, ← m.arr_incl, cmp_natural _ e h,
    Link.arr_incl_of]

theorem cmp_quot [C.Coker] [D.Coker] (η : F.Trans G)
    (h : l.src = m.src) (d : F.Dom (l.src.quot U)) :
    η.cmp (l.quot U) (m.quot U) = (η.cmp l m).quotMap (l.cut U) (m.cut U) := by
  have d' : F.Dom (m.src.quot U) := h ▸ d
  have := η.dom d'
  have e : (l.quot U).src = (m.quot U).src := by wt
  symm
  apply quotMap_eq (by wt)
  rwₒ [src_cmp, tgt_cmp, ← m.arr_proj, cmp_natural _ h e,
    Link.arr_proj_of]
end

/-- Matching links. -/
structure Rel (η : F.Trans G) (l : F.Link) (m : G.Link) : Prop where
  src : l.src = m.src
  iso : l.iso = m.iso ⊚ η.app l.src

theorem rel_of_cmp (h : l.src = m.src) (e : η.cmp l m = l.tgt.id) :
    η.Rel l m := by
  refine ⟨h, ?_⟩
  rwₒ [← cmp_iso, e, id_comp]

namespace Rel

section
variable (p : η.Rel l m)
include p

theorem tgt : l.tgt = m.tgt := by
  rw [← Link.tgt_iso, p.iso, tgt_comp, Link.tgt_iso]

theorem cmp : η.cmp l m = l.tgt.id := by
  apply cmp_eq _ (by wt)
  rwₒ [id_comp]
  exact p.iso

theorem app : η.app l.src = m.iso.inv ⊚ l.iso := by
  have := p.src
  rwₒ [p.iso, ← comp_assoc, Iso.inv_comp, id_comp]

theorem iso_app : (η.app l.src).Iso := by
  have := p.tgt
  rw [p.app]
  wt

theorem left (p' : η.Rel l' m) : l = l' :=
  Link.ext (p.src.trans p'.src.symm) (by rw [p.iso, p'.iso, p.src, p'.src])

theorem right (p' : η.Rel l m') : m = m' := by
  apply Link.ext (p.src.symm.trans p'.src)
  exact p.iso_app.epi.cancel (by rw [tgt_app, Link.src_iso, p.src])
    (by rw [tgt_app, Link.src_iso, p'.src])
    (p.iso.symm.trans p'.iso)

theorem arr (p' : η.Rel l' m') (t : f :ₒ l.src ⟶ l'.src) :
    l.arr l' f = m.arr m' f := by
  have := p.tgt
  have e := η.cmp_natural p.src p'.src t
  rwₒ [p.cmp, p'.cmp, comp_id, id_comp] at e
  exact e.symm

theorem plus (p' : η.Rel l' m') : η.Rel (l ⊞ l') (m ⊞ m') := by
  have := p.src
  have := p'.src
  apply rel_of_cmp (by wt)
  rwₒ [cmp_plus, p.cmp, p'.cmp, Link.tgt_plus, id_plus_id]

section
variable [C.Tensor] [D.Tensor]

theorem mul [F.Sym] [G.Sym] (p' : η.Rel l' m') (k : η.Monoidal) :
    η.Rel (l * l') (m * m') := by
  have := p.src
  have := p'.src
  apply rel_of_cmp (by wt)
  rwₒ [k.cmp_mul, p.cmp, p'.cmp, Link.tgt_mul, Ob.id_mul]

theorem tag [C.Tag] [D.Tag] (r : ℝ) : η.Rel (l.tag r) (m.tag r) := by
  have := p.src
  have := p.tgt
  have e : (l.tag r).src = (m.tag r).src := by wt
  apply rel_of_cmp e
  have i : (l.tgt.enter r).Iso := by wt
  apply i.epi.cancel (by wt) (by wt)
  rwₒ [id_comp, ← l.arr_enter, ← cmp_natural _ p.src e, p.cmp, comp_id,
    Link.arr_enter_of, Link.arr_enter, p.tgt]
end

variable [F.PP] [G.PP]

theorem cut (k : η.Respects) (U : C.Cut) : l.cut U = m.cut U := by
  rwₒ [← k.cmp_cut p.src, p.cmp, Ob.map_id, inf_eq_left.mpr]

theorem sub [C.Reg] [D.Reg] (k : η.Respects) (d : F.Dom (l.src.sub U)) :
    η.Rel (l.sub U) (m.sub U) := by
  have := p.src
  have d' : F.Dom (m.src.sub U) := p.src ▸ d
  have := η.dom d'
  apply rel_of_cmp (by wt)
  rwₒ [cmp_sub, p.cmp, ← p.cut k, subMap_id, Link.tgt_sub]

theorem quot [C.Coker] [D.Coker] (k : η.Respects) (d : F.Dom (l.src.quot U)) :
    η.Rel (l.quot U) (m.quot U) := by
  have := p.src
  have d' : F.Dom (m.src.quot U) := p.src ▸ d
  have := η.dom d'
  apply rel_of_cmp (by wt)
  rwₒ [cmp_quot, p.cmp, ← p.cut k, quotMap_id, Link.tgt_quot]
end

theorem comp (q : θ.Rel m n) (p : η.Rel l m) : (θ.comp η).Rel l n :=
  ⟨p.src.trans q.src, by rw [p.iso, q.iso, comp_app, comp_assoc, p.src]⟩

theorem zero (η : F.Trans G) : η.Rel 0 0 :=
  ⟨by wt, by rwₒ [Link.iso_zero, Link.iso_zero, zero_comp, src_app, Link.src_zero]⟩

theorem one [C.Tensor] [D.Tensor] [F.Sym] [G.Sym] (k : η.Monoidal) :
    η.Rel 1 1 := rel_of_cmp (by wt) (by rw [k.cmp_one, Link.tgt_one, id_one])

end Rel

/-- Transfer a model backwards, at objects of F's domain, if component is iso. -/
def pull (η : F.Trans G) (m : G.Link) : F.Link :=
  F.linkOf m.src m.tgt (m.iso ⊚ η.app m.src)

section
variable (d : F.Dom m.src) (i : (η.app m.src).Iso)
include d i

@[wt] theorem src_pull : (η.pull m).src = m.src := by rwₒ [pull, src_linkOf]

theorem rel_pull : η.Rel (η.pull m) m :=
  ⟨src_pull d i, by rwₒ [src_pull, pull, iso_linkOf]⟩

@[wt] theorem tgt_pull : (η.pull m).tgt = m.tgt := (rel_pull d i).tgt

end

theorem IsIso.rel_pull (k : η.IsIso) (d : F.Dom m.src) : η.Rel (η.pull m) m :=
  Trans.rel_pull d (k _ d)

/-- Transfer a model forwards if component is iso. -/
def send (η : F.Trans G) (l : F.Link) : G.Link :=
  G.linkOf l.src l.tgt (l.iso ⊚ (η.app l.src).inv)

section
variable (i : (η.app l.src).Iso)
include i

@[wt] theorem src_send : (η.send l).src = l.src := by
  rwₒ [send, src_linkOf _ (η.dom l.dom)]

theorem rel_send : η.Rel l (η.send l) := by
  refine ⟨(src_send i).symm, ?_⟩
  rwₒ [send, iso_linkOf _ (η.dom l.dom), comp_assoc, Iso.inv_comp, comp_id]

@[wt] theorem tgt_send : (η.send l).tgt = l.tgt := (rel_send i).tgt.symm
end

theorem IsIso.rel_send (k : η.IsIso) (l : F.Link) : η.Rel l (η.send l) :=
  Trans.rel_send (k _ l.dom)

theorem Rel.send (p : η.Rel l m) : η.send l = m :=
  (rel_send p.iso_app).right p

theorem Rel.pull (p : η.Rel l m) : η.pull m = l :=
  (rel_pull (p.src ▸ l.dom) (p.src ▸ p.iso_app)).left p

/-- F-model on G's output at X, if in domain and component is iso. -/
def link (η : F.Trans G) (X : C.Ob) : F.Link :=
  F.linkOf X (G.ob X) (η.app X)

variable {X Y : C.Ob}

section
variable (d : F.Dom X) (i : (η.app X).Iso)
include d i

@[wt] theorem src_link : (η.link X).src = X := by rwₒ [link, src_linkOf]
@[wt] theorem tgt_link : (η.link X).tgt = G.ob X := by rwₒ [link, tgt_linkOf]
theorem iso_link : (η.link X).iso = η.app X := by rwₒ [link, iso_linkOf]

theorem rel_link : η.Rel (η.link X) (G.link X) := by
  have := η.dom d
  exact ⟨by wt, by rwₒ [iso_link, src_link, Map.iso_link, id_comp]⟩
end

theorem IsIso.rel_link (k : η.IsIso) (d : F.Dom X) : η.Rel (η.link X) (G.link X) :=
  Trans.rel_link d (k X d)

theorem IsIso.link_arr (k : η.IsIso) (t : f :ₒ X ⟶ Y)
    (d : F.Dom X) (e : F.Dom Y) :
    (η.link X).arr (η.link Y) f = G.arr f := by
  rwₒ [(k.rel_link d).arr (k.rel_link e), G.link_arr t (η.dom d) (η.dom e)]

theorem IsIso.link_cut [F.PP] [G.PP] (k : η.IsIso) (r : η.Respects)
    (d : F.Dom X) (u : U ≤ X.full) :
    (η.link X).cut U = G.cut U := by
  rw [(k.rel_link d).cut r, G.link_cut (η.dom d) u]

end OAI.NumberTheory.BSD.RADCOM.Sheet.Map.Trans
