module
public import OAI.NumberTheory.BSD.RADCOM.Cat.UP.SliceDefs
public import OAI.NumberTheory.BSD.RADCOM.Cat.UP.LinkArr
public import OAI.NumberTheory.BSD.RADCOM.Cat.Slice.Changing
public import OAI.NumberTheory.BSD.RADCOM.Cat.Slice.Length
public import OAI.NumberTheory.BSD.RADCOM.Cat.Slice.Tensor
public import OAI.NumberTheory.BSD.RADCOM.DepChoice

/-! Slices across ultraproduct links. -/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Map.UPLink
open Filter

variable {ι : Type*} {U : Ultrafilter ι}
variable {C : ι → Sheet} [∀ i, (C i).Length]
variable {X Y Z : ∀ i, (C i).Ob}
variable {A B : ∀ i, (C i).Cut}
variable {f g : ∀ i, (C i).Arr}
variable [Small.{1} ι] [UPTheory]

open Sheet.UP
variable {D : Sheet} {F : (UP U C).Map D} {l m n p : F.UPLink}
variable {a b : D.Arr} {u v : D.Cut}
variable {s s' s'' : ∀ i, (C i).Slice} {t t' t'' : D.Slice}

namespace Slices
section
variable (h : l.Slices m s t)
include h

theorem src_host : ∀ᶠ i in (U : Filter ι), l.src i = (s i).host := by
  obtain ⟨_, a, _⟩ := h.mid
  filter_upwards [a.host, h.src] with i ai vi
  exact ai.tgt.symm.trans vi.i.tgt

theorem src_obj : ∀ᶠ i in (U : Filter ι), m.src i = (s i).obj := by
  obtain ⟨_, _, a⟩ := h.mid
  filter_upwards [a.host, h.src] with i ai vi
  exact ai.tgt.symm.trans vi.p.tgt

theorem tgt_host : l.tgt = t.host := by
  obtain ⟨_, a, _⟩ := h.mid
  exact a.tgt.symm.trans h.tgt.i.tgt

theorem tgt_obj : m.tgt = t.obj := by
  obtain ⟨_, _, a⟩ := h.mid
  exact a.tgt.symm.trans h.tgt.p.tgt

theorem middle : ∃ r : F.UPLink,
    r.src = (fun i => (s i).mid) ∧ r.tgt = t.mid ∧
    r.Arr l (fun i => (s i).i) t.i ∧ r.Arr m (fun i => (s i).p) t.p := by
  obtain ⟨r, a, b⟩ := h.mid
  have e : ∀ᶠ i in (U : Filter ι), r.src i = (s i).mid := by
    filter_upwards [a.host, h.src] with i ai vi
    exact ai.src.symm.trans vi.i.src
  exact ⟨r.replaceSrc e, rfl, a.src.symm.trans h.tgt.i.src,
    a.same (r.same_replaceSrc e) (.refl _), b.same (r.same_replaceSrc e) (.refl _)⟩

theorem congr (e : ∀ᶠ i in (U : Filter ι), s i = s' i) : l.Slices m s' t := by
  obtain ⟨r, a, b⟩ := h.mid
  exact ⟨(e.and h.src).mono fun _ he => he.1 ▸ he.2, h.tgt,
    r, a.congr (e.mono fun _ hi => congrArg _ hi), b.congr (e.mono fun _ hi => congrArg _ hi)⟩

theorem links (e : l.Same n) (d : m.Same p) : n.Slices p s t := by
  obtain ⟨r, a, b⟩ := h.mid
  exact ⟨h.src, h.tgt, r, a.same (.refl _) e, b.same (.refl _) d⟩

variable [F.PP]

theorem pull (q : m.Cut A u) : l.Cut (fun i => (s i).pull (A i)) (t.pull u) := by
  obtain ⟨_, a, b⟩ := h.mid
  exact a.map (b.comap q)

theorem push (q : l.Cut A u) : m.Cut (fun i => (s i).push (A i)) (t.push u) := by
  obtain ⟨_, a, b⟩ := h.mid
  exact b.map (a.comap q)

theorem cut_pull (A) : l.cut (fun i => (s i).pull (A i)) = t.pull (m.cut A) := by
  obtain ⟨_, a, b⟩ := h.mid
  unfold Slice.pull
  rw [a.cut_map, b.cut_comap]

theorem cut_push (A) : m.cut (fun i => (s i).push (A i)) = t.push (l.cut A) := by
  obtain ⟨_, a, b⟩ := h.mid
  unfold Slice.push
  rw [b.cut_map, a.cut_comap]

theorem lo : l.Cut (fun i => (s i).lo) t.lo :=
  h.pull (.bot _)

theorem hi : l.Cut (fun i => (s i).hi) t.hi := by
  obtain ⟨_, a, _⟩ := h.mid
  exact a.im

end

theorem whole (l : F.UPLink) :
    l.Slices l (fun i => (l.src i).whole) l.tgt.whole :=
  ⟨.of_forall fun i => by wt, by wt, l, .id l, .id l⟩

theorem plus (h : l.Slices m s t) (k : n.Slices p s' t') :
    (l.plus n).Slices (m.plus p) (fun i => s i ⊞ s' i) (t ⊞ t') := by
  obtain ⟨r, a, b⟩ := h.mid
  obtain ⟨q, c, d⟩ := k.mid
  exact ⟨(h.src.and k.src).mono fun _ hi => hi.1.plus hi.2,
    h.tgt.plus k.tgt, r.plus q, a.plus c, b.plus d⟩

section
variable [∀ i, (C i).Tensor] [∀ i, (C i).Rectangle] [∀ i, (C i).ProductLength]
variable [∀ i, (C i).Reg] [D.Tensor] [F.Sym]
variable [∀ i, (C i).Biexact] [D.Biexact]

theorem mul (h : l.Slices m s t) (k : n.Slices p s' t') :
    (l*n).Slices (m*p) (fun i => s i * s' i) (t*t') := by
  obtain ⟨r, a, b⟩ := h.mid
  obtain ⟨q, c, d⟩ := k.mid
  exact ⟨(h.src.and k.src).mono fun _ hi => hi.1.mul hi.2,
    h.tgt.mul k.tgt, r*q, a.mul c, b.mul d⟩

end

section
variable (h : l.Slices m s t) (k : n.Slices p s' t')
include h k

theorem over (hf : l.Arr n f a) (hg : m.Arr p g b)
    (o : ∀ᶠ i in (U : Filter ι), (s i).Over (s' i) (f i) (g i)) :
    t.Over t' a b := by
  obtain ⟨r, sr, tr, c, d⟩ := h.middle
  obtain ⟨q, sq, tq, c', d'⟩ := k.middle
  obtain ⟨v, hv⟩ := (o.mono fun i oi => oi.sq).depChoice' (fun i => (s i).i)
  have rgv := r.arr_self q (f := v)
    (by rw [sr, sq]; exact hv.mono fun _ hi => hi.1)
  refine ⟨h.tgt, k.tgt, ?_, ?_, _, ?_,
    (hf.comp c).unique_of (c'.comp rgv) (hv.mono fun _ hi => hi.2.1),
    (hg.comp d).unique_of (d'.comp rgv) (hv.mono fun _ hi => hi.2.2)⟩
  · rw [← h.tgt_host, ← k.tgt_host]; exact hf.on
  · rw [← h.tgt_obj, ← k.tgt_obj]; exact hg.on
  · rw [← tr, ← tq]; exact rgv.on

theorem act (hf : l.Arr n f a)
    (o : ∀ᶠ i in (U : Filter ι), (s i).Over (s' i) (f i) (g i)) :
    t.Span t' a ∧ m.Arr p g (t.act t' a) := by
  have hg := m.arr_self p (f := g) (by
    filter_upwards [h.src_obj, k.src_obj, o] with i hi ki oi
    rw [hi, ki]
    exact oi.obj)
  have ov := h.over k hf hg o
  exact ⟨ov.span, ov.act.symm ▸ hg⟩

theorem span (hf : l.Arr n f a)
    (o : ∀ᶠ i in (U : Filter ι), (s i).Span (s' i) (f i)) :
    t.Span t' a :=
  (h.act k hf (o.mono fun _ oi => oi.over)).1

end

theorem same (h : l.Slices m s t) (k : l.Slices m s' t')
    (e : ∀ᶠ i in (U : Filter ι), (s i).Same (s' i)) :
    t.Same t' := by
  have a := h.over k (.id_of l h.src_host) (.id_of m h.src_obj)
    (e.mono fun _ ei => ei.over)
  have b := k.over h (.id_of l k.src_host) (.id_of m k.src_obj)
    (e.mono fun _ ei => ei.symm.over)
  exact a.same (le_antisymm a.hi b.hi)

theorem unique (h : l.Slices m s t) (k : l.Slices m s t') : t.Same t' :=
  h.same k (h.src.mono fun _ hi => hi.same)

theorem obj_unique_of (h : l.Slices m s t) (k : l.Slices n s' t)
    (e : ∀ᶠ i in (U : Filter ι), (s i).Same (s' i)) : m.Same n := by
  have v := (h.act k (.id_of l h.src_host) (e.mono fun _ ei => ei.over)).2
  rw [h.tgt_host, h.tgt.over_id.act, ← h.tgt_obj] at v
  exact .of_id (v.congr (h.src_obj.mono fun _ hi => congrArg _ hi.symm))

theorem obj_unique (h : l.Slices m s t) (k : l.Slices n s t) : m.Same n :=
  h.obj_unique_of k (h.src.mono fun _ hi => hi.same)

theorem same_tgt (h : l.Slices m s t) (e : t.Same t') : l.Slices m s t' := by
  obtain ⟨r, _, tr, a, b⟩ := h.middle
  obtain ⟨f, hf, hi, he⟩ := e.symm.exists_preMid
  have hf' : f.inv :ₒ r.tgt ⟶ t'.mid := by wt
  refine ⟨h.src, e.tgt, r.post hf' hi.inv, ?_, ?_⟩
  · have := a.pre hf' hi.inv
    rw [hi.inv_inv] at this
    rwa [show t'.i = t.i ⊚ f by rw [he, Slice.i_preMid]]
  · have := b.pre hf' hi.inv
    rw [hi.inv_inv] at this
    rwa [show t'.p = t.p ⊚ f by rw [he, Slice.p_preMid]]

theorem post_obj {y : D.Ob} (h : l.Slices m s t) (ha : a :ₒ m.tgt ⟶ y) (j : a.Iso) :
    l.Slices (m.post ha j) s (t.postObj a) := by
  obtain ⟨r, f, g⟩ := h.mid
  exact ⟨h.src, h.tgt.postObj (ha.src.trans h.tgt_obj) j.epi, r, f, g.post ha j⟩

theorem post_host {y : D.Ob} (h : l.Slices m s t) (ha : a :ₒ l.tgt ⟶ y) (j : a.Iso) :
    (l.post ha j).Slices m s (t.postHost a) := by
  obtain ⟨r, f, g⟩ := h.mid
  exact ⟨h.src, h.tgt.postHost (ha.src.trans h.tgt_host) j.mono, r, f.post ha j, g⟩

section
variable (h : l.Slices m s t) (k : m.Slices n s' t') (q : l.Slices n s'' t'')
include h k q

theorem subFlat (e : ∀ᶠ i in (U : Filter ι), (s i).SubFlat (s' i) (s'' i)) :
    t.SubFlat t' t'' := by
  obtain ⟨r, sr, tr, a, b⟩ := q.middle
  have w : r.Slices r (fun i => (s'' i).mid.whole) t''.mid.whole := by
    have ww := whole r
    rwa [sr, tr] at ww
  obtain ⟨v, hv⟩ := (e.mono fun _ ei => ei.witness).depChoice' (fun i => (s i).i)
  have g := (w.act h a (hv.mono fun _ hi => hi.1)).2
  exact .of_witness q.tgt
    (w.over h a g (hv.mono fun _ hi => hi.1))
    (w.over k g b (hv.mono fun _ hi => hi.2))

theorem flatten [F.PP] (e : ∀ᶠ i in (U : Filter ι), (s i).Flatten (s' i) (s'' i)) :
    t.Flatten t' t'' :=
  (h.subFlat k q (e.mono fun _ ei => ei.sub)).flat
    ((h.pull k.hi).mono q.hi (e.mono fun _ ei => ei.hi.ge))

end
end Slices

/-! ## Existence -/

section
variable [F.Total] [F.MidExact]

theorem exists_slices (l m : F.UPLink)
    (v : ∀ᶠ i in (U : Filter ι), (s i).Valid)
    (a : ∀ᶠ i in (U : Filter ι), l.src i = (s i).host)
    (b : ∀ᶠ i in (U : Filter ι), m.src i = (s i).obj) :
    ∃ t, l.Slices m s t := by
  have hm : Fits U (fun i => (s i).mid) :=
    (l.fits.congr a).of_le (v.mono fun _ vi => vi.rk_mid_le)
  let r := F.upLink hm
  have f := r.arr_self l (f := fun i => (s i).i) (by
    filter_upwards [v, a] with i vi ai
    rw [ai]
    exact vi.i)
  have g := r.arr_self m (f := fun i => (s i).p) (by
    filter_upwards [v, b] with i vi bi
    rw [bi]
    exact vi.p)
  exact ⟨⟨l.tgt, r.tgt, m.tgt, _, _⟩, v, ⟨f.on, g.on,
    f.mono (v.mono fun _ vi => vi.mono),
    g.epi (v.mono fun _ vi => vi.epi)⟩, r, f, g⟩

theorem exists_slices_link (l : F.UPLink)
    (v : ∀ᶠ i in (U : Filter ι), (s i).Valid)
    (a : ∀ᶠ i in (U : Filter ι), l.src i = (s i).host) :
    ∃ m : F.UPLink, m.src = (fun i => (s i).obj) ∧ ∃ t, l.Slices m s t :=
  ⟨F.upLink ((l.fits.congr a).of_le (v.mono fun _ vi => vi.rk_obj_le)), rfl,
    l.exists_slices _ v a (.of_forall fun _ => rfl)⟩

theorem Slices.same_src (h : l.Slices m s t)
    (e : ∀ᶠ i in (U : Filter ι), (s i).Same (s' i)) :
    l.Slices m s' t := by
  obtain ⟨t', k⟩ := l.exists_slices m (e.mono fun _ ei => ei.tgt)
    ((h.src_host.and e).mono fun _ hi => hi.1.trans hi.2.host)
    ((h.src_obj.and e).mono fun _ hi => hi.1.trans hi.2.obj)
  exact k.same_tgt (h.same k e).symm

end
variable [F.Total] [F.PP]

theorem exists_slices_of (l : F.UPLink)
    (v : ∀ᶠ i in (U : Filter ι), (s i).Valid) (w : t.Valid)
    (a : ∀ᶠ i in (U : Filter ι), l.src i = (s i).host)
    (b : l.tgt = t.host)
    (lo : l.Cut (fun i => (s i).lo) t.lo)
    (hi : l.Cut (fun i => (s i).hi) t.hi) :
    ∃ m : F.UPLink, m.src = (fun i => (s i).obj) ∧ l.Slices m s t := by
  obtain ⟨m, sm, u, h⟩ := l.exists_slices_link v a
  have hi' := h.hi.unique hi
  obtain ⟨f, o, j⟩ := h.tgt.exists_over_iso w (h.tgt_host.symm.trans b)
    (h.lo.unique lo) hi'
  have hf : f :ₒ m.tgt ⟶ t.obj := by rw [h.tgt_obj]; exact o.obj
  refine ⟨m.post hf j, sm, (h.post_obj hf j).same_tgt ?_⟩
  have p := h.tgt.over_postObj o.obj.src j.epi
  have q := o.comp_id (p.inv_id j rfl)
  rw [j.comp_inv] at q
  exact q.same hi'

theorem Slices.of_flatten (h : l.Slices m s t) (k : m.Slices n s' t')
    (e : ∀ᶠ i in (U : Filter ι), (s i).Flatten (s' i) (s'' i))
    (w : t.Flatten t' t'') :
    l.Slices n s'' t'' := by
  obtain ⟨v, q⟩ := l.exists_slices n (e.mono fun _ ei => ei.tot)
    ((h.src_host.and e).mono fun _ hi => hi.1.trans hi.2.host.symm)
    ((k.src_obj.and e).mono fun _ hi => hi.1.trans hi.2.obj.symm)
  exact q.same_tgt ((h.flatten k q e).same w)

theorem Slices.thenDo [∀ i, (C i).Reg] [D.Reg]
    (h : l.Slices m s t) (k : m.Slices n s' t') :
    l.Slices n (fun i => (s i).thenDo (s' i)) (t.thenDo t') := by
  refine h.of_flatten k ?_ (h.tgt.flatten k.tgt (h.tgt_obj.symm.trans k.tgt_host))
  filter_upwards [h.src, k.src, h.src_obj, k.src_host] with i a b c d
  exact a.flatten b (c.symm.trans d)

end OAI.NumberTheory.BSD.RADCOM.Sheet.Map.UPLink
