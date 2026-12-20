module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Endpt.Align
public import OAI.NumberTheory.BSD.RADCOM.Cat.UP.Slice

/-!
# Operations on aligned intervals

Direct sums, a graph test, flattening, and change of host or label.
-/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Endpt
open OAI.NumberTheory.HeckeWeil.AR Filter
open scoped Topology

variable {ι : Type*} {U : Ultrafilter ι}
variable {C : ι → Sheet} [∀ i, (C i).Length]
variable {s t u v : ∀ i, (C i).Slice}
variable {A B : ∀ i, (C i).Cut}
variable {f g : ∀ i, (C i).Arr}

/-! ## Direct sums -/

theorem Close.box {A' B' : ∀ i, (C i).Cut} (h : Close U A A') (k : Close U B B')
    (X Y : ∀ i, (C i).Ob) :
    Close U (fun i => (X i).box (Y i) (A i) (B i))
      (fun i => (X i).box (Y i) (A' i) (B' i)) :=
  (h.map (fun i => (X i).inl (Y i))).sup (k.map (fun i => (X i).inr (Y i)))

theorem Near.plus (h : Near U s t) (k : Near U u v) :
    Near U (fun i => s i ⊞ u i) (fun i => t i ⊞ v i) where
  src := (h.src.and k.src).mono fun _ e => e.1.plus e.2
  tgt := (h.tgt.and k.tgt).mono fun _ e => e.1.plus e.2
  host := (h.host.and k.host).mono fun _ e => congrArg₂ _ e.1 e.2
  lo := by
    apply (h.lo_close.box k.lo_close (fun i => (s i).host) (fun i => (u i).host)).cong
    · exact (h.src.and k.src).mono fun _ e => (e.1.lo_plus e.2).symm
    · filter_upwards [h.host,k.host,h.tgt,k.tgt] with i a b c d
      rw [c.lo_plus d, a, b]
  hi := by
    apply (h.hi_close.box k.hi_close (fun i => (s i).host) (fun i => (u i).host)).cong
    · exact (h.src.and k.src).mono fun _ e => (e.1.hi_plus e.2).symm
    · filter_upwards [h.host,k.host,h.tgt,k.tgt] with i a b c d
      rw [c.hi_plus d, a, b]

variable {j : ∀ i, (C i).Arr}

theorem _root_.OAI.NumberTheory.BSD.RADCOM.Sheet.Slice.Over.map_lo {D : Sheet} {s t : D.Slice} {f g : D.Arr}
    (h : s.Over t f g) (m : g.Mono) (hi : f.map s.hi = t.hi) :
    f.map s.lo = t.lo := by
  rw [Slice.lo, ← m.ker, h.pull_ker, inf_comm, Arr.map_inf_comap, hi,
    inf_eq_right.mpr t.lo_le_hi]

theorem Near.image (h : Near U s t)
    (a : ∀ᶠ i in (U : Filter ι), (s i).Over (u i) (j i) (f i))
    (b : ∀ᶠ i in (U : Filter ι), (t i).Over (v i) (j i) (g i))
    (mf : ∀ᶠ i in (U : Filter ι), (f i).Mono)
    (mg : ∀ᶠ i in (U : Filter ι), (g i).Mono)
    (hi : ∀ᶠ i in (U : Filter ι), (j i).map (s i).hi = (u i).hi)
    (hi' : ∀ᶠ i in (U : Filter ι), (j i).map (t i).hi = (v i).hi) :
    Near U u v where
  src := a.mono fun _ o => o.tgt
  tgt := b.mono fun _ o => o.tgt
  host := (a.and b).mono fun _ e => e.1.arr.tgt.symm.trans e.2.arr.tgt
  lo := (h.lo_close.map j).cong
    ((a.and (mf.and hi)).mono fun _ e => e.1.map_lo e.2.1 e.2.2)
    ((b.and (mg.and hi')).mono fun _ e => e.1.map_lo e.2.1 e.2.2)
  hi := (h.hi_close.map j).cong hi hi'

variable [Small.{1} ι] [UPTheory]
variable {D : Sheet} {F : (UP U C).Map D}
variable {l m n p : F.UPLink}
variable {a b : D.Arr}

theorem Compat.plus (h : Compat l s) (k : Compat m t) :
    Compat (l.plus m) (fun i => s i ⊞ t i) where
  valid := (h.valid.and k.valid).mono fun _ e => e.1.plus e.2
  eq := (h.eq.and k.eq).mono fun _ e => congrArg₂ _ e.1 e.2

theorem Under.plus (h : Under l s m t) (k : Under n u p v) :
    Under (l.plus n) (fun i => s i ⊞ u i) (m.plus p) (fun i => t i ⊞ v i) := by
  have arr := h.arr.plus k.arr
  rw [Arr.id_plus_id] at arr
  refine .of_over (h.src.plus k.src) (h.tgt.plus k.tgt) (h.near.plus k.near) ?_ arr
  filter_upwards [h.lane.over, k.lane.over] with i a b
  simpa only [Arr.id_plus_id, Slice.host_plus] using a.plus b

namespace Align

theorem plus (h : Align l s m t) (k : Align n u p v) :
    Align (l.plus n) (fun i => s i ⊞ u i) (m.plus p) (fun i => t i ⊞ v i) := by
  obtain ⟨_, _, a, b⟩ := h
  obtain ⟨_, _, c, d⟩ := k
  exact ⟨_, _, a.plus c, b.plus d⟩

variable [∀ i, (C i).Ab]

/-! ## Transport through comparisons -/

theorem of_epi (h : Align l s n u) (d : Near U t v)
    (o : ∀ᶠ i in (U : Filter ι), (s i).Over (t i) (j i) (f i))
    (r : ∀ᶠ i in (U : Filter ι), (u i).Over (v i) (j i) (g i))
    (hf : l.Arr m f a) (hg : n.Arr p g a) (epi : a.Epi) :
    Align m t p v := by
  have c : Compat m t := ⟨d.src,
    (o.and hf.host).mono fun _ e => e.2.tgt.symm.trans e.1.obj.tgt⟩
  obtain ⟨_, _, k⟩ := d.exists_align c
  exact k.links (.refl _) (.of_epi (h.arr k o r hf) hg epi)

theorem of_mono (h : Align m t p v) (d : Near U s u)
    (o : ∀ᶠ i in (U : Filter ι), (s i).Over (t i) (j i) (f i))
    (r : ∀ᶠ i in (U : Filter ι), (u i).Over (v i) (j i) (g i))
    (hf : l.Arr m f a) (hg : n.Arr p g a) (mono : a.Mono) :
    Align l s n u := by
  have c : Compat l s := ⟨d.src,
    (o.and hf.host).mono fun _ e => e.2.src.symm.trans e.1.obj.src⟩
  obtain ⟨_, _, k⟩ := d.exists_align c
  exact k.links (.refl _) (.of_mono (k.arr h o r hf) hg mono)

theorem image (h : Align l s m t)
    (o : ∀ᶠ i in (U : Filter ι), (s i).Over (u i) (j i) (f i))
    (r : ∀ᶠ i in (U : Filter ι), (t i).Over (v i) (j i) (g i))
    (mf : ∀ᶠ i in (U : Filter ι), (f i).Iso)
    (mg : ∀ᶠ i in (U : Filter ι), (g i).Iso)
    (hi : ∀ᶠ i in (U : Filter ι), (j i).map (s i).hi = (u i).hi)
    (hi' : ∀ᶠ i in (U : Filter ι), (j i).map (t i).hi = (v i).hi)
    (hf : l.Arr n f a) (hg : m.Arr p g a) :
    Align n u p v :=
  h.of_epi (h.near.image o r (mf.mono fun _ i => i.mono) (mg.mono fun _ i => i.mono)
    hi hi') o r hf hg (hf.iso mf).epi

theorem relink (h : Align l s m t)
    (hl : l.Arr n (fun i => (l.src i).id) a)
    (hm : m.Arr p (fun i => (m.src i).id) a) :
    Align n s p t := by
  refine h.of_epi (j := fun i => (s i).host.id) h.near ?_ ?_ hl hm
    (hl.iso (.of_forall fun _ => Ob.iso_id _)).epi
  · filter_upwards [h.src.eq, h.near.src] with i e vi
    rw [e]
    exact vi.over_id
  · filter_upwards [h.tgt.eq, h.near.host, h.near.tgt] with i e d vi
    rw [e, d]
    exact vi.over_id

theorem post {y : D.Ob} (h : Align l s m t)
    (hl : a :ₒ l.tgt ⟶ y) (hm : a :ₒ m.tgt ⟶ y) (i : a.Iso) :
    Align (l.post hl i) s (m.post hm i) t :=
  h.relink (l.arr_post hl i) (m.arr_post hm i)

theorem postHost (h : Align l s m t)
    (src : ∀ᶠ i in (U : Filter ι), (j i).src = (s i).host)
    (mono : ∀ᶠ i in (U : Filter ι), (j i).Mono) :
    Align l (fun i => (s i).postHost (j i)) m (fun i => (t i).postHost (j i)) := by
  refine h.image (j := j) (g := fun i => (m.src i).id) ?_ ?_ (.of_forall fun _ => Ob.iso_id _)
    (.of_forall fun _ => Ob.iso_id _)
    (.of_forall fun _ => (Slice.hi_postHost ..).symm)
    (.of_forall fun _ => (Slice.hi_postHost ..).symm) (.id l) (by
      rw [h.eq]; exact .id m)
  · filter_upwards [h.src.eq,h.near.src,src,mono] with i e v s m
    rw [e]
    exact v.over_postHost s m
  · filter_upwards [h.tgt.eq,h.near.tgt,h.near.host,src,mono] with i e v d s m
    rw [e]
    exact v.over_postHost (s.trans d) m

/-! ## Graph test -/

variable [F.PP] [D.Length] [D.Ranked] [F.LengthPreserving]

theorem of_graph (h : Align m t p v)
    (cl : Compat l s) (cn : Compat n u)
    (d : Near U s u) (e : l.tgt = n.tgt)
    (on : a :ₒ l.tgt ⟶ m.tgt) (mono : a.Mono)
    (ha : (l.plus m).Cut A a.graph)
    (hb : (n.plus p).Cut B a.graph)
    (close : Close U (fun i => (s i ⊞ t i).pull (A i)) (fun i => (u i ⊞ v i).pull (B i))) :
    Align l s n u := by
  obtain ⟨q, sq, k⟩ := d.exists_align cl
  have eq : ∀ᶠ i in (U : Filter ι), n.src i = q.src i := by rw [sq]; exact cn.eq
  have hb' := hb.map_cmp (m := q.plus p) (eq.mono fun _ he => congrArg₂ _ he rfl)
  have he := (k.plus h).cut_eq ha hb' close
  rw [Map.UPLink.cmp_plus eq (.of_forall fun _ => rfl), Map.UPLink.cmp_self] at he
  have te := h.eq
  have se := k.eq
  refine k.links (.refl _) (Map.UPLink.Same.of_cmp eq ?_).symm
  apply mono.cancel (by wt) (by wt)
  rw [← (Arr.map_graph_le_iff (by wt) (by wt)).mp he.ge]
  rwₒ [Arr.id_comp, Arr.comp_id]

theorem of_graph_push (h : Align m t p v)
    (cl : Compat l s) (cn : Compat n u)
    (d : Near U s u) (e : l.tgt = n.tgt)
    (on : a :ₒ l.tgt ⟶ m.tgt) (mono : a.Mono)
    (ha : (l.plus m).Cut (fun i => (s i ⊞ t i).push (A i)) a.graph)
    (hb : (n.plus p).Cut (fun i => (u i ⊞ v i).push (B i)) a.graph)
    (close : Close U A B) :
    Align l s n u :=
  h.of_graph cl cn d e on mono ha hb ((d.plus h.near).clamp close)

omit [∀ i, (C i).Ab] in
theorem diagonal (h : Align l s m t) :
    (l.plus m).Cut (fun i => (s i ⊞ t i).push (s i).host.id.graph) l.tgt.id.graph := by
  refine ((refl h.src).plus h).push ?_ (Close.refl ..)
  refine (Map.UPLink.Arr.id_of l h.src.eq).graph.congr ?_
  exact h.near.src.mono fun _ vi => vi.over_id.push_graph.symm

theorem of_diagonal (cl : Compat l s) (cm : Compat m t)
    (d : Near U s t) (e : l.tgt = m.tgt)
    (a : (l.plus m).Cut (fun i => (s i ⊞ t i).push (s i).host.id.graph) l.tgt.id.graph) :
    Align l s m t :=
  (refl cm).of_graph_push cl cm d e ⟨rfl, e⟩ (by wt) a
    (by rw [e]; exact (refl cm).diagonal)
    (Close.of_eq (d.host.mono fun _ hi => by rw [hi]))

/-! ## Slicing further -/

theorem flatten {s' t' : ∀ i, (C i).Slice} {z : D.Slice}
    (h : Align l s m t)
    (hs : ∀ᶠ i in (U : Filter ι), (s i).Flatten (u i) (s' i))
    (ht : ∀ᶠ i in (U : Filter ι), (t i).Flatten (v i) (t' i))
    (a : l.Slices n u z) (b : m.Slices p v z) :
    Align n s' p t' := by
  have cn : Compat n s' := ⟨hs.mono fun _ f => f.tot,
    (a.src_obj.and hs).mono fun _ e => e.1.trans e.2.obj.symm⟩
  have cp : Compat p t' := ⟨ht.mono fun _ f => f.tot,
    (b.src_obj.and ht).mono fun _ e => e.1.trans e.2.obj.symm⟩
  refine of_diagonal cn cp ?_ (a.tgt_obj.trans b.tgt_obj.symm) ?_
  · refine ⟨cn.valid, cp.valid, ?_, ?_, ?_⟩
    · filter_upwards [hs,h.near.host,ht] with i f e g
      exact f.host.trans (e.trans g.host.symm)
    · exact (h.close a.lo b.lo).cong (hs.mono fun _ f => f.lo.symm) (ht.mono fun _ g => g.lo.symm)
    · exact (h.close a.hi b.hi).cong (hs.mono fun _ f => f.hi.symm) (ht.mono fun _ g => g.hi.symm)
  · have d := (a.plus b).push h.diagonal
    rw [a.tgt_host, a.tgt.over_id.push_graph, ← a.tgt_obj] at d
    apply d.congr
    filter_upwards [hs,ht] with i f g
    rw [(f.plus g).push, f.host]

theorem of_slices {z : D.Slice} (a : l.Slices m s z) (b : l.Slices n t z) :
    Align m s n t := by
  have cl : Compat l (fun i => (l.src i).whole) :=
    ⟨.of_forall fun _ => by wt, .of_forall fun _ => rfl⟩
  refine (refl cl).flatten ?_ ?_ a b
  · filter_upwards [a.src_host, a.src] with i e v
    rw [e]
    exact v.whole_flatten
  · filter_upwards [b.src_host, b.src] with i e v
    rw [e]
    exact v.whole_flatten

theorem slices [F.Total] {z : D.Slice}
    (h : Align m s n t) (a : l.Slices m s z) :
    l.Slices n t z := by
  have src := (a.src_host.and h.near.host).mono fun _ e => e.1.trans e.2
  obtain ⟨z', g⟩ := l.exists_slices n h.tgt.valid src h.tgt.eq
  have lo : z.lo = z'.lo := dist_eq_zero.mp (tendsto_nhds_unique (a.lo.dist g.lo) h.near.lo)
  have hi : z.hi = z'.hi := dist_eq_zero.mp (tendsto_nhds_unique (a.hi.dist g.hi) h.near.hi)
  obtain ⟨p, _, b⟩ := l.exists_slices_of h.tgt.valid a.tgt src a.tgt_host
    (by rw [lo]; exact g.lo) (by rw [hi]; exact g.hi)
  exact b.links (.refl l) ((of_slices a b).unique h)

end Align
end OAI.NumberTheory.BSD.RADCOM.Sheet.Endpt
