module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Slice.Lattice
public import OAI.NumberTheory.BSD.RADCOM.Cat.Factor

/-! Morphisms of slices. -/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Slice
variable {C : Sheet} {X Y Z : C.Ob} {s t u : C.Slice} {f g : C.Arr}
  {U V : C.Cut} {x y : C.El}
variable {f' g' : C.Arr}

theorem Span.exists_mid (h : Span s t f) :
    ∃ a, (a :ₒ s.mid ⟶ t.mid) ∧ f ⊚ s.i = t.i ⊚ a := by
  have hi : (f ⊚ s.i).im ≤ t.i.im := by rw [Arr.im_comp]; exact h.hi
  have ht : (f ⊚ s.i).tgt = t.i.tgt := h.arr.tgt.trans h.tgt.i.tgt.symm
  obtain ⟨a, ha, e⟩ := (Arr.exists_comp_eq_iff h.tgt.mono ht).mpr hi
  rw [Arr.src_comp, h.src.i.src, h.tgt.i.src] at ha
  exact ⟨a, ha, e.symm⟩

theorem Span.exists_over (h : Span s t f) : ∃ g, Over s t f g := by
  obtain ⟨a, ha, e⟩ := h.exists_mid
  have hs : (t.p ⊚ a).src = s.p.src := ha.src.trans h.src.p.src.symm
  have hv : a.map s.p.ker ≤ t.p.ker := by
    rw [← h.tgt.mono.map_le_map_iff, ← Arr.map_comp, ← e, Arr.map_comp]
    · exact h.lo
    rw [h.tgt.i.src, ← ha.tgt]
    exact Arr.map_le_full _ _
  have hk : s.p.ker ≤ (t.p ⊚ a).ker := by
    rw [Arr.ker_comp (ha.tgt.trans h.tgt.p.src.symm), ← Arr.map_le_iff_le_comap]
    · exact hv
    rw [ha.src, ← h.src.p.src]
    exact s.p.ker_le_full
  obtain ⟨g, hg, r⟩ := (Arr.exists_eq_comp_iff h.src.epi hs).mpr hk
  rw [h.src.p.tgt, Arr.tgt_comp, h.tgt.p.tgt] at hg
  exact ⟨g, h.src, h.tgt, h.arr, hg, a, ha, e, r⟩

theorem Span.over (h : Span s t f) : Over s t f (s.act t f) :=
  (actChoice s t f).2 h.exists_over

namespace Over

theorem rel (h : Over s t f g) (r : s.Rel x y) : t.Rel (f x) (g y) := by
  obtain ⟨a, ha, e₁, e₂⟩ := h.sq
  obtain ⟨z, _, rfl, rfl⟩ := r
  exact ⟨a z, ha.apply_mem _, Arr.congr_apply e₁.symm z, Arr.congr_apply e₂.symm z⟩

theorem unique (h : Over s t f g) (h' : Over s t f g') : g = g' := by
  apply h.obj.ext h'.obj
  intro y hy
  obtain ⟨x, r⟩ := h.src.exists_rel hy
  exact h.tgt.unique (h.rel r) (h'.rel r)

end Over

private theorem span_of_rel (hs : s.Valid) (ht : t.Valid) (hf : f :ₒ s.host ⟶ t.host)
    (h : ∀ x y, s.Rel x y → t.Rel (f x) (g y)) : Span s t f := by
  refine ⟨hs, ht, hf, Arr.map_le_iff.mpr ?_, Arr.map_le_iff.mpr ?_⟩
  · intro x hx
    rw [ht.mem_lo, ← map_zero g.run]
    exact h _ _ (hs.mem_lo.mp hx)
  · intro x hx
    obtain ⟨_, r⟩ := hs.mem_hi.mp hx
    exact (h _ _ r).hi

theorem Over.span (h : Over s t f g) : Span s t f :=
  span_of_rel (g := g) h.src h.tgt h.arr fun _ _ => h.rel

theorem Over.act (h : Over s t f g) : s.act t f = g := h.span.over.unique h

theorem Valid.over (hs : s.Valid) (ht : t.Valid) (hf : f :ₒ s.host ⟶ t.host)
    (hg : g :ₒ s.obj ⟶ t.obj)
    (h : ∀ x y, s.Rel x y → t.Rel (f x) (g y)) : Over s t f g := by
  obtain ⟨g', h'⟩ := (span_of_rel hs ht hf h).exists_over
  suffices g = g' by rwa [this]
  apply hg.ext h'.obj
  intro y hy
  obtain ⟨x, r⟩ := hs.exists_rel hy
  exact ht.unique (h _ _ r) (h'.rel r)

theorem Valid.over_id (hs : s.Valid) : Over s s s.host.id s.obj.id :=
  hs.over hs ⟨rfl,rfl⟩ ⟨rfl,rfl⟩ fun x y r => by
    rwa [Ob.id_apply (hs.host_mem r), Ob.id_apply (hs.obj_mem r)]

theorem Valid.over_zero (hs : s.Valid) (ht : t.Valid) :
    Over s t (s.host.zero t.host) (s.obj.zero t.obj) :=
  hs.over ht ⟨rfl,rfl⟩ ⟨rfl,rfl⟩ fun _ _ _ => t.rel_zero

theorem Over.comp (h' : Over t u f' g') (h : Over s t f g) : Over s u (f' ⊚ f) (g' ⊚ g) :=
  h.src.over h'.tgt (h'.arr.comp h.arr) (h'.obj.comp h.obj) fun _ _ r => h'.rel (h.rel r)

theorem Over.neg (h : Over s t f g) : Over s t (-f) (-g) :=
  h.src.over h.tgt h.arr.neg h.obj.neg fun _ _ r => (h.rel r).neg

theorem Over.add (h : Over s t f g) (h' : Over s t f' g') : Over s t (f+f') (g+g') := by
  refine h.src.over h.tgt ⟨h.arr.src,h.arr.tgt⟩ ⟨h.obj.src,h.obj.tgt⟩ fun _ _ r => ?_
  rw [Arr.add_apply (h.arr.par h'.arr), Arr.add_apply (h.obj.par h'.obj)]
  exact (h.rel r).add (h'.rel r)

theorem Over.sub (h : Over s t f g) (h' : Over s t f' g') : Over s t (f-f') (g-g') :=
  h.add h'.neg

theorem over_whole (h : f :ₒ X ⟶ Y) : Over X.whole Y.whole f f := by
  refine X.valid_whole.over Y.valid_whole h h fun _ _ r => ?_
  rw [Ob.rel_whole_iff] at *
  exact ⟨by rw [r.1], h.apply_mem _⟩

theorem Valid.over_mid (h : s.Valid) : Over s.mid.whole s s.i s.p := by
  refine s.mid.valid_whole.over h h.i h.p fun _ _ r => ?_
  obtain ⟨rfl, _⟩ := Ob.rel_whole_iff.mp r
  exact h.rel _

namespace Over

variable (h : Over s t f g)
include h

theorem map_push (hu : U ≤ s.hi) : g.map (s.push U) = t.push (f.map U) := by
  apply Cut.ext
  intro y
  rw [Arr.mem_map, h.tgt.mem_push]
  constructor
  · rintro ⟨_, hx, rfl⟩
    obtain ⟨x, hx, r⟩ := h.src.mem_push.mp hx
    exact ⟨f x, f.mem_map_of_mem hx, h.rel r⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, r⟩
    obtain ⟨z, rz⟩ := h.src.mem_hi.mp (hu hx)
    exact ⟨z, h.src.mem_push.mpr ⟨x, hx, rz⟩, h.tgt.unique (h.rel rz) r⟩

theorem map_eq_push (U : C.Cut) : g.map U = t.push (f.map (s.pull U)) := by
  rw [← h.map_push (s.pull_le_hi _), h.src.push_pull', ← h.obj.src, Arr.map_inf_src]

theorem map_le_iff : g.map U ≤ V ↔ f.map (s.pull U) ≤ t.pull V := by
  rw [h.map_eq_push, h.tgt.push_le_iff ((f.map_mono (s.pull_le_hi U)).trans h.span.hi)]

theorem im : g.im = t.push (f.map s.hi) := by
  rw [Arr.im, h.map_eq_push, h.obj.src, h.src.pull_full]

theorem pull_map (U : C.Cut) : t.pull (g.map U) = f.map (s.pull U) ⊔ t.lo := by
  rw [h.map_eq_push, h.tgt.pull_push',
    inf_eq_left.mpr ((f.map_mono (s.pull_le_hi U)).trans h.span.hi)]

theorem pull_im : t.pull g.im = f.map s.hi ⊔ t.lo := by
  rw [h.im, h.tgt.pull_push', inf_eq_left.mpr h.span.hi]

theorem pull_comap (V : C.Cut) :
    s.pull (g.comap V) = f.comap (t.pull V) ⊓ s.hi := by
  apply Cut.ext
  intro x
  rw [h.src.mem_pull, Cut.mem_inf, Arr.mem_comap, h.arr.src]
  constructor
  · rintro ⟨y, ⟨_, hy⟩, r⟩
    exact ⟨⟨h.src.host_mem r, (h.tgt.mem_pull_iff (h.rel r)).mpr hy⟩, r.hi⟩
  · rintro ⟨⟨_, hx⟩, hi⟩
    obtain ⟨y, r⟩ := h.src.mem_hi.mp hi
    have hy : y ∈ g.src.full := by rw [h.obj.src]; exact h.src.obj_mem r
    exact ⟨y, ⟨hy, (h.tgt.mem_pull_iff (h.rel r)).mp hx⟩, r⟩

theorem comap_eq_push (V : C.Cut) : g.comap V = s.push (f.comap (t.pull V)) := by
  have hu : g.comap V ≤ s.obj.full := by rw [← h.obj.src]; exact g.comap_le_full V
  rw [← h.src.push_pull hu, h.pull_comap, h.src.push_inf_hi]

theorem pull_ker : s.pull g.ker = f.comap t.lo ⊓ s.hi := h.pull_comap ⊥

theorem ker : g.ker = s.push (f.comap t.lo) := h.comap_eq_push ⊥

theorem mono_iff : g.Mono ↔ f.comap t.lo ⊓ s.hi ≤ s.lo := by
  have hu : g.ker ≤ s.obj.full := by rw [← h.obj.src]; exact g.ker_le_full
  rw [Arr.Mono, ← le_bot_iff, ← h.src.pull_le_pull_iff hu, h.pull_ker, pull_bot]

theorem epi_iff : g.Epi ↔ t.hi ≤ f.map s.hi ⊔ t.lo := by
  rw [Arr.Epi, le_antisymm_iff, and_iff_right g.im_le_full, h.obj.tgt,
    ← h.tgt.pull_le_pull_iff le_rfl, h.pull_im, h.tgt.pull_full]

theorem zero_iff : g = s.obj.zero t.obj ↔ f.map s.hi ≤ t.lo := by
  rw [Arr.eq_zero_iff_im h.obj, h.im, h.tgt.push_eq_bot_iff h.span.hi]

theorem iso (m : f.Mono) (lo : f.map s.lo = t.lo) (hi : f.map s.hi = t.hi) :
    g.Iso := by
  constructor
  · rw [h.mono_iff, ← lo, m.comap_map]
    · exact inf_le_left
    rw [h.arr.src]; exact h.src.lo_le
  · rw [h.epi_iff, hi]
    exact le_sup_left

end Over

theorem Valid.span_id (hs : s.Valid) (ht : t.Valid) (e : s.host = t.host)
    (lo : s.lo ≤ t.lo) (hi : s.hi ≤ t.hi) : Span s t s.host.id := by
  refine ⟨hs, ht, ⟨rfl,e⟩, ?_, ?_⟩
  · rwa [Ob.map_id, inf_eq_left.mpr hs.lo_le]
  · rwa [Ob.map_id, inf_eq_left.mpr hs.hi_le]

namespace Over

variable (h : Over s t X.id g)
include h

theorem host_src : X = s.host := h.arr.src

theorem host_tgt : X = t.host := h.arr.tgt

theorem lo : s.lo ≤ t.lo := by
  have e := h.span.lo
  rwa [h.host_src, Ob.map_id, inf_eq_left.mpr h.src.lo_le] at e

theorem hi : s.hi ≤ t.hi := by
  have e := h.span.hi
  rwa [h.host_src, Ob.map_id, inf_eq_left.mpr h.src.hi_le] at e

theorem pull_map_id (U : C.Cut) : t.pull (g.map U) = s.pull U ⊔ t.lo := by
  rw [h.pull_map, h.host_src, Ob.map_id, inf_eq_left.mpr (h.src.pull_le _)]

theorem pull_comap_id (U : C.Cut) : s.pull (g.comap U) = t.pull U ⊓ s.hi := by
  rw [h.pull_comap, h.host_tgt, Ob.comap_id, inf_eq_left.mpr (h.tgt.pull_le _)]

theorem map_eq_push_id (U : C.Cut) : g.map U = t.push (s.pull U) := by
  rw [h.map_eq_push, h.host_src, Ob.map_id, inf_eq_left.mpr (h.src.pull_le _)]

theorem comap_eq_push_id (U : C.Cut) : g.comap U = s.push (t.pull U) := by
  rw [h.comap_eq_push, h.host_tgt, Ob.comap_id, inf_eq_left.mpr (h.tgt.pull_le _)]

theorem im_id : g.im = t.push s.hi := by
  rw [h.im, h.host_src, Ob.map_id, inf_eq_left.mpr h.src.hi_le]

theorem ker_id : g.ker = s.push t.lo := h.comap_eq_push_id ⊥

theorem mono_id_iff : g.Mono ↔ t.lo ⊓ s.hi ≤ s.lo := by
  rw [h.mono_iff, h.host_tgt, Ob.comap_id, inf_eq_left.mpr h.tgt.lo_le]

theorem epi_id_iff : g.Epi ↔ t.hi ≤ s.hi ⊔ t.lo := by
  rw [h.epi_iff, h.host_src, Ob.map_id, inf_eq_left.mpr h.src.hi_le]

theorem mono_id (lo : s.lo = t.lo) : g.Mono :=
  h.mono_id_iff.mpr (inf_le_left.trans lo.ge)

theorem epi_id (hi : s.hi = t.hi) : g.Epi :=
  h.epi_id_iff.mpr (hi.ge.trans le_sup_left)

theorem iso_id (lo : s.lo = t.lo) (hi : s.hi = t.hi) : g.Iso :=
  ⟨h.mono_id lo, h.epi_id hi⟩

theorem exact (k : Over t u Y.id g') (mid : s.hi = u.lo) : Exact g g' := by
  refine ⟨h.obj.tgt.trans k.obj.src.symm, ?_⟩
  rw [h.im_id, k.ker_id, mid]

theorem shortExact (k : Over t u Y.id g') (lo : s.lo = t.lo) (mid : s.hi = u.lo)
    (hi : t.hi = u.hi) : ShortExact g g' :=
  ⟨h.exact k mid, h.mono_id lo, k.epi_id hi⟩

theorem id_comp (h' : Over u s f g') : Over u t f (g ⊚ g') := by
  have e := h.comp h'
  rwa [Arr.id_comp (h'.arr.tgt.trans h.host_src.symm)] at e

end Over

theorem Over.comp_id (h : Over t u f g) (h' : Over s t X.id g') :
    Over s u f (g ⊚ g') := by
  have e := h.comp h'
  rwa [Arr.comp_id (h.arr.src.trans h'.host_tgt.symm)] at e

theorem Valid.exists_over_iso (hs : s.Valid) (ht : t.Valid) (e : s.host = t.host)
    (lo : s.lo = t.lo) (hi : s.hi = t.hi) : ∃ g, Over s t s.host.id g ∧ g.Iso := by
  obtain ⟨g, hg⟩ := (hs.span_id ht e lo.le hi.le).exists_over
  exact ⟨g, hg, hg.iso_id lo hi⟩

theorem Valid.over_slice [C.Ab] (hs : s.Valid) :
    ∃ g, Over s (s.host.slice s.lo s.hi) s.host.id g ∧ g.Iso :=
  hs.exists_over_iso (Ob.valid_slice _ _ _) rfl
    (Ob.lo_slice s.lo_le_hi hs.hi_le).symm (Ob.hi_slice hs.hi_le).symm

theorem Span.comp (h' : Span t u f') (h : Span s t f) : Span s u (f' ⊚ f) :=
  (h'.over.comp h.over).span

theorem Span.act_comp (h' : Span t u f') (h : Span s t f) :
    s.act u (f' ⊚ f) = t.act u f' ⊚ s.act t f :=
  (h'.over.comp h.over).act

/-! ### Same -/

theorem Valid.same (h : s.Valid) : Same s s := ⟨h,h,rfl,rfl,rfl⟩

namespace Same

@[symm] theorem symm (h : Same s t) : Same t s :=
  ⟨h.tgt,h.src,h.host.symm,h.obj.symm,h.rel.symm⟩

theorem trans (h : Same s t) (k : Same t u) : Same s u :=
  ⟨h.src,k.tgt,h.host.trans k.host,h.obj.trans k.obj,h.rel.trans k.rel⟩

theorem pull (h : Same s t) (U : C.Cut) : s.pull U = t.pull U := by
  exact Cut.ext fun x => by rw [h.src.mem_pull, h.tgt.mem_pull, h.rel]

theorem push (h : Same s t) (U : C.Cut) : s.push U = t.push U := by
  exact Cut.ext fun x => by rw [h.src.mem_push, h.tgt.mem_push, h.rel]

theorem lo (h : Same s t) : s.lo = t.lo := h.pull ⊥

theorem hi (h : Same s t) : s.hi = t.hi := by
  rw [← h.src.pull_full, ← h.tgt.pull_full, h.pull, h.obj]

theorem over (h : Same s t) : Over s t s.host.id s.obj.id := by
  refine h.src.over h.tgt ⟨rfl,h.host⟩ ⟨rfl,h.obj⟩ fun x y r => ?_
  rwa [Ob.id_apply (h.src.host_mem r), Ob.id_apply (h.src.obj_mem r), ← h.rel]
end Same

theorem Over.replace_src (h : Over s t f g) (k : Same s u) : Over u t f g := by
  have e := h.comp_id k.symm.over
  rwa [Arr.comp_id (h.obj.src.trans k.obj)] at e

theorem Over.replace_tgt (h : Over s t f g) (k : Same t u) : Over s u f g := by
  have e := k.over.id_comp h
  rwa [Arr.id_comp h.obj.tgt] at e

theorem Over.same (h : Over s t X.id Y.id) (hi : s.hi = t.hi) : Same s t := by
  have yo : Y = s.obj := h.obj.src
  refine ⟨h.src, h.tgt, h.host_src.symm.trans h.host_tgt,
    h.obj.src.symm.trans h.obj.tgt, ?_⟩
  have fwd {x y} (r : s.Rel x y) : t.Rel x y := by
    have e := h.rel r
    rwa [h.host_src, yo, Ob.id_apply (h.src.host_mem r), Ob.id_apply (h.src.obj_mem r)] at e
  funext x y
  apply propext
  refine ⟨fwd, fun r => ?_⟩
  obtain ⟨z, rz⟩ := h.src.mem_hi.mp (hi.ge r.hi)
  exact (h.tgt.unique (fwd rz) r) ▸ rz

theorem Over.inv (h : Over s t f g) (hf : f.Iso) (hg : g.Iso)
    (hi : f.map s.hi = t.hi) : Over t s f.inv g.inv := by
  refine h.tgt.over h.src (by simp [h.arr.src,h.arr.tgt])
    (by simp [h.obj.src,h.obj.tgt]) ?_
  intro x y r
  obtain ⟨x, hx, rfl⟩ := Arr.mem_map.mp (hi.ge r.hi)
  obtain ⟨z, rz⟩ := h.src.mem_hi.mp hx
  have hx : x ∈ f.src.full := by rw [h.arr.src]; exact h.src.host_mem rz
  have hz : z ∈ g.src.full := by rw [h.obj.src]; exact h.src.obj_mem rz
  rwa [hf.inv_apply_apply hx, h.tgt.unique r (h.rel rz), hg.inv_apply_apply hz]

theorem Over.inv_id (h : Over s t X.id g) (hg : g.Iso)
    (hi : s.hi = t.hi) : Over t s X.id g.inv := by
  have e : X.id.inv = X.id :=
    X.iso_id.inv_eq_of_left rfl (Arr.comp_id rfl)
  rw [← e]
  apply h.inv X.iso_id hg
  rwa [Ob.map_id, h.host_src, inf_eq_left.mpr h.src.hi_le]

end OAI.NumberTheory.BSD.RADCOM.Sheet.Slice
