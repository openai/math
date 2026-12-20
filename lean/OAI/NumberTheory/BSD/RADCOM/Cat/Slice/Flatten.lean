module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Slice.Basic

/-! Composition of slices. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Slice
variable {C : Sheet} {X Y Z : C.Ob} {s t u : C.Slice} {f g : C.Arr}
  {U V : C.Cut} {x y : C.El}
variable {s' t' u' v : C.Slice} {k : C.Arr}

@[simp] theorem host_thenDo (s t : C.Slice) : (s.thenDo t).host = s.host := rfl
@[simp] theorem obj_thenDo (s t : C.Slice) : (s.thenDo t).obj = t.obj := rfl

namespace Flatten

variable (h : Flatten s t u)
include h

theorem pull (U : C.Cut) : u.pull U = s.pull (t.pull U) := by
  apply Cut.ext
  intro x
  simp only [h.tot.mem_pull, h.fst.mem_pull, h.snd.mem_pull, h.rel]
  constructor
  · rintro ⟨z, hz, y, r, r'⟩; exact ⟨y, ⟨z, hz, r'⟩, r⟩
  · rintro ⟨y, ⟨z,hz,r'⟩, r⟩; exact ⟨z, hz, y, r, r'⟩

theorem push (U : C.Cut) : u.push U = t.push (s.push U) := by
  apply Cut.ext
  intro z
  simp only [h.tot.mem_push, h.fst.mem_push, h.snd.mem_push, h.rel]
  constructor
  · rintro ⟨x,hx,y,r,r'⟩; exact ⟨y, ⟨x,hx,r⟩, r'⟩
  · rintro ⟨y,⟨x,hx,r⟩,r'⟩; exact ⟨x,hx,y,r,r'⟩

theorem lo : u.lo = s.pull t.lo := h.pull ⊥

theorem hi : u.hi = s.pull t.hi := by
  rw [← h.tot.pull_full, h.pull, h.obj, h.snd.pull_full]

theorem lo_le : s.lo ≤ u.lo := h.lo.symm ▸ s.lo_le_pull _

theorem hi_le : u.hi ≤ s.hi := h.hi.symm ▸ s.pull_le_hi _

theorem same (h' : Flatten s t u') : Same u u' := by
  refine ⟨h.tot,h'.tot,h.host.trans h'.host.symm,h.obj.trans h'.obj.symm,?_⟩
  funext x z
  exact propext ((h.rel _ _).trans (h'.rel _ _).symm)

theorem over (h' : Flatten s' t' u') (l : Over s s' f g) (r : Over t t' g k) :
    Over u u' f k := by
  refine h.tot.over h'.tot (by rw [h.host,h'.host]; exact l.arr)
    (by rw [h.obj,h'.obj]; exact r.obj) ?_
  intro x z
  rw [h.rel, h'.rel]
  rintro ⟨y, h₁, h₂⟩
  exact ⟨g y, l.rel h₁, r.rel h₂⟩

theorem over_right (h' : Flatten s' t' u') (l : Over s s' f g) (tot : Over u u' f k) :
    Over t t' g k := by
  refine h.snd.over h'.snd (by rw [← h.mid, ← h'.mid]; exact l.obj)
    (by rw [← h.obj, ← h'.obj]; exact tot.obj) ?_
  intro y z r
  obtain ⟨x, rx⟩ := h.fst.exists_rel (y := y) (by rw [h.mid]; exact h.snd.host_mem r)
  have rt := tot.rel ((h.rel _ _).mpr ⟨_, rx, r⟩)
  obtain ⟨_, ry, rz⟩ := (h'.rel _ _).mp rt
  exact h'.fst.unique ry (l.rel rx) ▸ rz

theorem replace (l : Same s s') (r : Same t t') (tot : Same u u') : Flatten s' t' u' := by
  exact ⟨l.tgt, r.tgt, tot.tgt, tot.host.symm.trans (h.host.trans l.host),
    l.obj.symm.trans (h.mid.trans r.host), tot.obj.symm.trans (h.obj.trans r.obj),
    fun x z => by rw [← tot.rel, h.rel, l.rel, r.rel]⟩
end Flatten

/-- The one-way inclusion of the relation of u in the composite s;t. -/
structure SubFlat (s t u : C.Slice) : Prop where
  fst : s.Valid
  snd : t.Valid
  tot : u.Valid
  host : u.host = s.host
  mid : s.obj = t.host
  obj : u.obj = t.obj
  rel {x z} : u.Rel x z → ∃ y, s.Rel x y ∧ t.Rel y z

theorem Flatten.sub (h : Flatten s t u) : SubFlat s t u :=
  ⟨h.fst, h.snd, h.tot, h.host, h.mid, h.obj, fun {_ _} => (h.rel _ _).mp⟩

namespace SubFlat

theorem hi (h : SubFlat s t u) : u.hi ≤ s.pull t.hi := by
  intro x hx
  obtain ⟨z, r⟩ := h.tot.mem_hi.mp hx
  obtain ⟨y, ry, rz⟩ := h.rel r
  exact h.fst.mem_pull.mpr ⟨y, rz.hi, ry⟩

theorem flat (h : SubFlat s t u) (hi : s.pull t.hi ≤ u.hi) : Flatten s t u := by
  refine ⟨h.fst,h.snd,h.tot,h.host,h.mid,h.obj, fun x z => ⟨h.rel, ?_⟩⟩
  rintro ⟨y, ry, rz⟩
  obtain ⟨z', r⟩ := h.tot.mem_hi.mp (hi (h.fst.mem_pull.mpr ⟨y, rz.hi, ry⟩))
  obtain ⟨_, ry', rz'⟩ := h.rel r
  cases h.fst.unique ry ry'
  exact h.snd.unique rz' rz ▸ r

theorem over (h : SubFlat s t u) (h' : Flatten s' t' u') (l : Over s s' f g)
    (r : Over t t' g k) : Over u u' f k := by
  refine h.tot.over h'.tot (by rw [h.host,h'.host]; exact l.arr)
    (by rw [h.obj,h'.obj]; exact r.obj) ?_
  intro _ _ hx
  obtain ⟨y, h₁, h₂⟩ := h.rel hx
  exact (h'.rel _ _).mpr ⟨g y, l.rel h₁, r.rel h₂⟩

theorem over_id (h : SubFlat s t u) (h' : Flatten s t u') :
    Over u u' u.host.id u.obj.id := by
  rw [h.host,h.obj]
  refine h.over h' h.fst.over_id ?_
  rw [h.mid]; exact h.snd.over_id

theorem of_witness (hu : u.Valid)
    (l : Over u.mid.whole s u.i g) (r : Over u.mid.whole t g u.p) :
    SubFlat s t u := by
  refine ⟨l.tgt, r.tgt, hu, hu.i.tgt.symm.trans l.arr.tgt,
    l.obj.tgt.symm.trans r.arr.tgt, hu.p.tgt.symm.trans r.obj.tgt, ?_⟩
  rintro _ _ ⟨x, hx, rfl, rfl⟩
  have rx := Ob.rel_whole_iff.mpr ⟨rfl,hx⟩
  exact ⟨g x, l.rel rx, r.rel rx⟩

theorem witness (h : SubFlat s t u) :
    ∃ g, Over u.mid.whole s u.i g ∧ Over u.mid.whole t g u.p := by
  have sp : Span u.mid.whole s u.i := by
    refine ⟨u.mid.valid_whole,h.fst,⟨h.tot.i.src,h.tot.i.tgt.trans h.host⟩,?_,?_⟩
    · simp
    · exact (Arr.map_le_im _ _).trans (h.hi.trans (s.pull_le_hi _))
  obtain ⟨g, l⟩ := sp.exists_over
  refine ⟨g,l,u.mid.valid_whole.over h.snd
    ⟨l.obj.src,l.obj.tgt.trans h.mid⟩ ⟨h.tot.p.src,h.tot.p.tgt.trans h.obj⟩ ?_⟩
  intro x y r
  have rx := l.rel r
  obtain ⟨rfl, _⟩ := Ob.rel_whole_iff.mp r
  obtain ⟨_,ry,rz⟩ := h.rel (h.tot.rel x)
  exact h.fst.unique ry rx ▸ rz

end SubFlat

theorem Valid.flatten [C.Reg] (hs : s.Valid) (ht : t.Valid) (mid : s.obj = t.host) :
    Flatten s t (s.thenDo t) := by
  apply flatten_thenDo_of_exists
  let X := s.host.sub (s.pull t.hi)
  let i := s.host.incl (s.pull t.hi)
  have ii : i :ₒ X ⟶ s.host := Ob.incl_on _ _
  have hi : i.im = s.pull t.hi := Ob.im_incl (hs.pull_le _)
  have l : Span X.whole s i := by
    refine ⟨X.valid_whole,hs,ii,by simp,?_⟩
    exact (i.map_le_im _).trans (hi.le.trans (s.pull_le_hi _))
  obtain ⟨g, l⟩ := l.exists_over
  have hg : g.im = t.hi := by
    rw [l.im, Ob.hi_whole, Arr.map_full ii.src, hi, hs.push_pull]
    rw [mid]; exact ht.hi_le
  have r : Span X.whole t g :=
    ⟨X.valid_whole, ht, ⟨l.obj.src,l.obj.tgt.trans mid⟩, by simp,
      (g.map_le_im _).trans hg.le⟩
  obtain ⟨p,r⟩ := r.exists_over
  let u : C.Slice := ⟨s.host,X,t.obj,i,p⟩
  have epi : p.Epi := by
    rw [r.epi_iff, Ob.hi_whole, Arr.map_full (show g.src = X from r.arr.src),hg]
    exact le_sup_left
  have hu : u.Valid := ⟨ii,r.obj,Ob.mono_incl _ _,epi⟩
  exact ⟨u, (SubFlat.of_witness hu l r).flat hi.ge⟩

theorem Over.thenDo [C.Reg] (l : Over s s' f g) (r : Over t t' g k) :
    Over (s.thenDo t) (s'.thenDo t') f k :=
  (l.src.flatten r.src (l.obj.src.symm.trans r.arr.src)).over
    (l.tgt.flatten r.tgt (l.obj.tgt.symm.trans r.arr.tgt)) l r

theorem Valid.whole_flatten (h : s.Valid) : Flatten s.host.whole s s := by
  refine ⟨Ob.valid_whole _, h, h, rfl,rfl,rfl, fun x z => ?_⟩
  simp only [Ob.rel_whole_iff]
  exact ⟨fun r => ⟨x, ⟨rfl,h.host_mem r⟩, r⟩, by rintro ⟨_,⟨rfl,_⟩,r⟩; exact r⟩

theorem Valid.flatten_whole (h : s.Valid) : Flatten s s.obj.whole s := by
  refine ⟨h, Ob.valid_whole _, h, rfl,rfl,rfl, fun x z => ?_⟩
  simp only [Ob.rel_whole_iff]
  exact ⟨fun r => ⟨z, r, rfl, h.obj_mem r⟩, by rintro ⟨_,r,rfl,_⟩; exact r⟩

theorem Flatten.assoc (l : Flatten s t s') (r : Flatten t u t') :
    Flatten s' u v ↔ Flatten s t' v := by
  constructor
  · intro h
    refine ⟨l.fst,r.tot,h.tot,h.host.trans l.host,l.mid.trans r.host.symm,
      h.obj.trans r.obj.symm, fun _ _ => ?_⟩
    simp only [h.rel,l.rel,r.rel]
    constructor
    · rintro ⟨z,⟨y,a,b⟩,c⟩; exact ⟨y,a,z,b,c⟩
    · rintro ⟨y,a,z,b,c⟩; exact ⟨z,⟨y,a,b⟩,c⟩
  · intro h
    refine ⟨l.tot,r.snd,h.tot,h.host.trans l.host.symm,l.obj.trans r.mid,
      h.obj.trans r.obj, fun _ _ => ?_⟩
    simp only [h.rel,l.rel,r.rel]
    constructor
    · rintro ⟨y,a,z,b,c⟩; exact ⟨z,⟨y,a,b⟩,c⟩
    · rintro ⟨z,⟨y,a,b⟩,c⟩; exact ⟨y,a,z,b,c⟩

/-- A nested interval factors as two slices. -/
theorem Valid.exists_flatten [C.Reg] (hs : s.Valid) (hu : u.Valid)
    (e : u.host = s.host) (lo : s.lo ≤ u.lo) (hi : u.hi ≤ s.hi) :
    ∃ t, Flatten s t u := by
  have sp : Span u.mid.whole s u.i :=
    ⟨Ob.valid_whole _, hs, ⟨hu.i.src,hu.i.tgt.trans e⟩, by simp,
      (u.i.map_le_im _).trans hi⟩
  obtain ⟨g,hg⟩ := sp.exists_over
  have kg : g.ker ≤ u.p.ker := by
    rw [hg.ker, Ob.push_whole, ← hu.comap_lo]
    exact inf_le_left.trans (u.i.comap_mono lo)
  let j := s.obj.incl g.im
  have jmono : j.Mono := Ob.mono_incl _ _
  have ji : j.im = g.im := Ob.im_incl (by rw [← hg.obj.tgt]; exact g.im_le_full)
  have jt : j.tgt = s.obj := Ob.tgt_incl _ _
  obtain ⟨b,hb,bg⟩ := (Arr.exists_comp_eq_iff jmono (hg.obj.tgt.trans jt.symm)).mpr ji.ge
  have bs : b.src = u.mid := hb.src.trans hg.obj.src
  have epi : b.Epi := by
    have he : j.map b.im = j.im := by rw [← Arr.im_comp, bg, ji]
    rw [Arr.Epi, hb.tgt, ← jmono.map_inj _ le_rfl]
    · exact he
    rw [← hb.tgt]; exact b.im_le_full
  have kb : b.ker ≤ u.p.ker := by
    rw [← jmono.ker_comp hb.tgt, bg]
    exact kg
  obtain ⟨p,hp,bp⟩ := (Arr.exists_eq_comp_iff epi (hu.p.src.trans bs.symm)).mpr kb
  have pe : p.Epi := Arr.Epi.of_comp (f := b) (by rw [bp]; exact hu.epi)
  let t : C.Slice := ⟨s.obj,j.src,u.obj,j,p⟩
  have ht : t.Valid :=
    ⟨⟨rfl,jt⟩,⟨hp.src.trans hb.tgt,hp.tgt.trans hu.p.tgt⟩,jmono,pe⟩
  have r : Over u.mid.whole t g u.p :=
    ⟨Ob.valid_whole _, ht, hg.obj, hu.p, b, ⟨bs,hb.tgt⟩,
      (Arr.comp_id (show g.src = u.mid from hg.obj.src)).trans bg.symm,
      (Arr.comp_id hu.p.src).trans bp.symm⟩
  refine ⟨t, (SubFlat.of_witness hu hg r).flat ?_⟩
  change s.pull j.im ≤ u.hi
  rw [ji, hg.pull_im]
  exact sup_le (u.i.map_le_im _) (lo.trans u.lo_le_hi)

end OAI.NumberTheory.BSD.RADCOM.Sheet.Slice
