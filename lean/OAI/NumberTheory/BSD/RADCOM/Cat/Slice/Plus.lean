module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Box
public import OAI.NumberTheory.BSD.RADCOM.Cat.Slice.Flatten

/-! Sums of slices. -/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Slice
variable {C : Sheet} {X Y Z : C.Ob} {s t u : C.Slice} {f g : C.Arr}
  {U V : C.Cut} {x y : C.El}
variable {f' g' : C.Arr} {s' t' u' : C.Slice}

@[simp] theorem host_plus (s t : C.Slice) :
    (s ⊞ t).host = s.host ⊞ t.host := rfl

@[simp] theorem mid_plus (s t : C.Slice) :
    (s ⊞ t).mid = s.mid ⊞ t.mid := rfl

@[simp] theorem obj_plus (s t : C.Slice) :
    (s ⊞ t).obj = s.obj ⊞ t.obj := rfl

@[simp] theorem i_plus (s t : C.Slice) :
    (s ⊞ t).i = s.i ⊞ t.i := rfl

@[simp] theorem p_plus (s t : C.Slice) :
    (s ⊞ t).p = s.p ⊞ t.p := rfl


theorem whole_plus (X Y : C.Ob) : (X ⊞ Y).whole = X.whole ⊞ Y.whole := by
  apply Slice.ext <;> simp

namespace Valid

variable (hs : s.Valid) (ht : t.Valid)
include hs ht

theorem plus : (s ⊞ t).Valid :=
  ⟨hs.i.plus ht.i, hs.p.plus ht.p, hs.mono.plus ht.mono, hs.epi.plus ht.epi⟩

theorem pull_box (U V : C.Cut) :
    (s ⊞ t).pull (s.obj.box t.obj U V) =
      s.host.box t.host (s.pull U) (t.pull V) := by
  rw [pull,p_plus,hs.p.comap_plus_box ht.p,i_plus,hs.i.map_plus_box ht.i]
  rfl

theorem push_box (U V : C.Cut) :
    (s ⊞ t).push (s.host.box t.host U V) =
      s.obj.box t.obj (s.push U) (t.push V) := by
  rw [push,i_plus,hs.i.comap_plus_box ht.i,p_plus,hs.p.map_plus_box ht.p]
  rfl


theorem lo_plus : (s ⊞ t).lo = s.host.box t.host s.lo t.lo := by
  simpa only [Ob.box_bot_bot,pull_bot] using hs.pull_box ht ⊥ ⊥

theorem hi_plus : (s ⊞ t).hi = s.host.box t.host s.hi t.hi := by
  rw [hi,i_plus,Arr.im_plus,hs.i.tgt,ht.i.tgt]; rfl


theorem over_fst : Over (s ⊞ t) s (s.host.fst t.host) (s.obj.fst t.obj) := by
  refine ⟨hs.plus ht, hs, ⟨rfl,rfl⟩, ⟨rfl,rfl⟩, s.mid.fst t.mid, ⟨rfl,rfl⟩, ?_,?_⟩
  · rw [i_plus,Arr.fst_plus hs.i.tgt ht.i.tgt,hs.i.src,ht.i.src]
  · rw [p_plus,Arr.fst_plus hs.p.tgt ht.p.tgt,hs.p.src,ht.p.src]

theorem over_snd : Over (s ⊞ t) t (s.host.snd t.host) (s.obj.snd t.obj) := by
  refine ⟨hs.plus ht, ht, ⟨rfl,rfl⟩, ⟨rfl,rfl⟩, s.mid.snd t.mid, ⟨rfl,rfl⟩, ?_,?_⟩
  · rw [i_plus,Arr.snd_plus hs.i.tgt ht.i.tgt,hs.i.src,ht.i.src]
  · rw [p_plus,Arr.snd_plus hs.p.tgt ht.p.tgt,hs.p.src,ht.p.src]

theorem rel_zip {x' y' : C.El} (r : s.Rel x y) (r' : t.Rel x' y') :
    (s ⊞ t).Rel (s.host.zip t.host x x') (s.obj.zip t.obj y y') := by
  obtain ⟨z,_,rfl,rfl⟩ := r
  obtain ⟨z',_,rfl,rfl⟩ := r'
  exact ⟨s.mid.zip t.mid z z', Ob.zip_mem ..,
    hs.i.plus_zip ht.i _ _, hs.p.plus_zip ht.p _ _⟩

theorem rel_plus_iff : (s ⊞ t).Rel x y ↔
    ∃ a b c d, s.Rel a c ∧ t.Rel b d ∧ s.host.zip t.host a b = x ∧
      s.obj.zip t.obj c d = y := by
  constructor
  · intro r
    exact ⟨_,_,_,_,(hs.over_fst ht).rel r, (hs.over_snd ht).rel r,
      Ob.unzip ((hs.plus ht).host_mem r), Ob.unzip ((hs.plus ht).obj_mem r)⟩
  · rintro ⟨_,_,_,_,rs,rt,rfl,rfl⟩
    exact hs.rel_zip ht rs rt

theorem over_inl : Over s (s ⊞ t) (s.host.inl t.host) (s.obj.inl t.obj) := by
  refine hs.over (hs.plus ht) ⟨rfl,rfl⟩ ⟨rfl,rfl⟩ fun _ _ r => ?_
  simpa only [Ob.zip_zero_right] using hs.rel_zip ht r t.rel_zero

theorem over_inr : Over t (s ⊞ t) (s.host.inr t.host) (s.obj.inr t.obj) := by
  refine ht.over (hs.plus ht) ⟨rfl,rfl⟩ ⟨rfl,rfl⟩ fun _ _ r => ?_
  simpa only [Ob.zip_zero_left] using hs.rel_zip ht s.rel_zero r

end Valid

theorem Over.pair (l : Over s t f g) (r : Over s u f' g') :
    Over s (t ⊞ u) (f.pair f') (g.pair g') := by
  refine l.src.over (l.tgt.plus r.tgt) (l.arr.pair r.arr) (l.obj.pair r.obj) fun _ _ h => ?_
  rw [l.arr.pair_apply r.arr, l.obj.pair_apply r.obj]
  exact l.tgt.rel_zip r.tgt (l.rel h) (r.rel h)

theorem Over.copair (l : Over s u f g) (r : Over t u f' g') :
    Over (s ⊞ t) u (f.copair f') (g.copair g') := by
  rw [Arr.copair, Arr.copair, l.arr.src,r.arr.src,l.obj.src,r.obj.src]
  exact (l.comp (l.src.over_fst r.src)).add (r.comp (l.src.over_snd r.src))

theorem Over.plus (l : Over s t f g) (r : Over s' t' f' g') :
    Over (s ⊞ s') (t ⊞ t') (f ⊞ f') (g ⊞ g') := by
  rw [Arr.plus_eq_pair, Arr.plus_eq_pair g, l.arr.src,r.arr.src,l.obj.src,r.obj.src]
  exact (l.comp (l.src.over_fst r.src)).pair (r.comp (l.src.over_snd r.src))

theorem Span.plus (l : Span s t f) (r : Span s' t' f') :
    Span (s ⊞ s') (t ⊞ t') (f ⊞ f') :=
  (l.over.plus r.over).span

theorem Same.plus (l : Same s t) (r : Same s' t') : Same (s ⊞ s') (t ⊞ t') := by
  have h := l.over.plus r.over
  rw [Arr.id_plus_id, Arr.id_plus_id] at h
  apply h.same
  rw [l.src.hi_plus r.src, l.tgt.hi_plus r.tgt,l.host,r.host,l.hi,r.hi]

theorem SubFlat.plus (l : SubFlat s t u) (r : SubFlat s' t' u') :
    SubFlat (s ⊞ s') (t ⊞ t') (u ⊞ u') := by
  obtain ⟨g,g₁,g₂⟩ := l.witness
  obtain ⟨h,h₁,h₂⟩ := r.witness
  apply SubFlat.of_witness (g := g ⊞ h) (l.tot.plus r.tot) <;> rw [mid_plus,whole_plus]
  · exact g₁.plus h₁
  · exact g₂.plus h₂

theorem Flatten.plus (l : Flatten s t u) (r : Flatten s' t' u') :
    Flatten (s ⊞ s') (t ⊞ t') (u ⊞ u') := by
  apply (l.sub.plus r.sub).flat
  rw [l.tot.hi_plus r.tot, l.snd.hi_plus r.snd, ← l.mid, ← r.mid,
    l.fst.pull_box r.fst,l.host,r.host,l.hi,r.hi]

theorem Over.push_graph (h : Over s t f g) : (s ⊞ t).push f.graph = g.graph := by
  have v := h.src.plus h.tgt
  apply le_antisymm
  · intro z hz
    obtain ⟨x,hx,r⟩ := v.mem_push.mp hz
    have e := (h.arr.mem_graph.mp hx).2
    have l := h.rel ((h.src.over_fst h.tgt).rel r)
    rw [e] at l
    exact h.obj.mem_graph.mpr ⟨v.obj_mem r, h.tgt.unique l ((h.src.over_snd h.tgt).rel r)⟩
  · apply Cut.le_of_zip h.obj.graph_le_full
    intro x hx y hy hz
    obtain rfl := (h.obj.zip_mem_graph hy).mp hz
    obtain ⟨a,r⟩ := h.src.exists_rel hx
    exact v.mem_push.mpr ⟨_, h.arr.mem_graph_apply a, h.src.rel_zip h.tgt r (h.rel r)⟩

theorem Over.pull_graph (h : Over s t f g) :
    (s ⊞ t).pull g.graph = f.graph ⊓ (s ⊞ t).hi ⊔ (s ⊞ t).lo := by
  rw [← h.push_graph, (h.src.plus h.tgt).pull_push']

end OAI.NumberTheory.BSD.RADCOM.Sheet.Slice
