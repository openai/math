module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Endpt.Lane
public import OAI.NumberTheory.BSD.RADCOM.Cat.UP.LinkArr

/-!
# Alignment of nearby endpoints

Canonical communication along lanes and zigzags thereof.
Functoriality on induced arrows and on cuts.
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
variable [Small.{1} ι] [UPTheory]
variable {D : Sheet} {F : (UP U C).Map D}
variable {l m n p : F.UPLink}
variable {a b : D.Arr} {x y : D.Cut}

theorem Compat.fits (h : Compat l s) : UP.Fits U (fun i => (s i).obj) :=
  l.fits.congr h.eq

theorem Compat.link (h : Compat l s) (e : l.Same m) : Compat m s :=
  ⟨h.valid, (e.src.and h.eq).mono fun _ hi => hi.1.symm.trans hi.2⟩

theorem Compat.same (h : Compat l s) (e : ∀ᶠ i in (U : Filter ι), (s i).Same (t i)) :
    Compat l t :=
  ⟨e.mono fun _ ei => ei.tgt, (h.eq.and e).mono fun _ hi => hi.1.trans hi.2.obj⟩

theorem Compat.on (h : Compat l s) (k : Compat m t)
    (q : ∀ᶠ i in (U : Filter ι), f i :ₒ (s i).obj ⟶ (t i).obj) :
    ∀ᶠ i in (U : Filter ι), f i :ₒ l.src i ⟶ m.src i := by
  filter_upwards [q,h.eq,k.eq] with i qi hi ki
  rwa [hi, ki]

theorem Lane.arr_self (d : Lane U s t) (h : Compat l s) (k : Compat m t) :
    l.Arr m (via s t) (l.arr m (via s t)) :=
  l.arr_self m (h.on k d.on)

theorem Lane.exists_right (d : Lane U s t) (h : Compat l s) :
    ∃ m : F.UPLink, m.src = (fun i => (t i).obj) ∧ Under l s m t := by
  obtain ⟨m, a, b, c⟩ := l.exists_up_step (d.near.fits h.fits)
    ((d.on.and h.eq).mono fun _ hi => ⟨hi.1.src.trans hi.2.symm, hi.1.tgt⟩)
    (d.iso h.fits) ⟨rfl,rfl⟩ (Ob.iso_id l.tgt)
  exact ⟨m, a, h, ⟨d.near.tgt, .of_forall (congrFun a)⟩, d, b.symm, c⟩

theorem Lane.exists_left (d : Lane U s t) (k : Compat m t) :
    ∃ l : F.UPLink, l.src = (fun i => (s i).obj) ∧ Under l s m t := by
  have hs := d.near.symm.fits k.fits
  obtain ⟨l, a, b, c⟩ := m.exists_back hs
    ((d.on.and k.eq).mono fun _ hi => ⟨hi.1.src, hi.1.tgt.trans hi.2.symm⟩)
    (d.iso hs) ⟨rfl,rfl⟩ (Ob.iso_id m.tgt)
  exact ⟨l, a, ⟨d.near.src, .of_forall (congrFun a)⟩, k, d, b, by rwa [b]⟩

namespace Under

theorem near (h : Under l s m t) : Near U s t := h.lane.near

theorem arr' (h : Under l s m t) : l.Arr m (via s t) m.tgt.id := by
  rw [← h.eq]
  exact h.arr

theorem of_over (cl : Compat l s) (cm : Compat m t) (d : Near U s t)
    (q : ∀ᶠ i in (U : Filter ι), (s i).Over (t i) (s i).host.id (f i))
    (a : l.Arr m f l.tgt.id) : Under l s m t :=
  ⟨cl, cm, ⟨d, q.mono fun _ o => o.lo, q.mono fun _ o => o.hi⟩, a.tgt,
    a.congr (q.mono fun _ o => o.act.symm)⟩

theorem same (h : Compat l s) (e : ∀ᶠ i in (U : Filter ι), (s i).Same (t i)) :
    Under l s l t :=
  .of_over h (h.same e) (.same e) (e.mono fun _ ei => ei.over) (.id_of l h.eq)

theorem refl (h : Compat l s) : Under l s l s :=
  same h (h.valid.mono fun _ hi => hi.same)

theorem trans (h : Under l s m t) (k : Under m t n u) : Under l s n u := by
  refine ⟨h.src, k.tgt, h.lane.trans k.lane, h.eq.trans k.eq, ?_⟩
  have a := (k.arr.comp h.arr).congr (h.lane.via_comp k.lane)
  rwa [← h.eq, Arr.comp_id (by wt)] at a

theorem align (h : Under l s m t) : Align l s m t := ⟨l, s, refl h.src, h⟩

theorem links (h : Under l s m t) (e : l.Same n) (d : m.Same p) : Under n s p t := by
  have a := h.arr.same e d
  rw [e.tgt] at a
  exact ⟨h.src.link e, h.tgt.link d, h.lane, a.tgt, a⟩

theorem unique_right (h : Under l s m t) (k : Under l s n t) : m.Same n :=
  .of_epi h.arr k.arr (by wt)

theorem unique_left (h : Under l s m t) (k : Under n s m t) : l.Same n :=
  .of_mono h.arr' k.arr' (by wt)

theorem cancel_left (h : Under l s m t) (k : Under l s n u) (d : Lane U t u) :
    Under m t n u := by
  obtain ⟨p, _, j⟩ := d.exists_right h.tgt
  exact j.links (.refl _) ((h.trans j).unique_right k)

theorem cancel_right (h : Under l s n u) (k : Under m t n u) (d : Lane U s t) :
    Under l s m t := by
  obtain ⟨p, _, j⟩ := d.exists_left k.src
  exact j.links ((j.trans k).unique_left h) (.refl _)

end Under

namespace Align
section
variable (h : Align l s m t)
include h

theorem symm : Align m t l s := by
  obtain ⟨_, _, a, b⟩ := h
  exact ⟨_, _, b, a⟩

theorem src : Compat l s := by
  obtain ⟨_, _, a, _⟩ := h
  exact a.tgt

theorem tgt : Compat m t := h.symm.src

theorem near : Near U s t := by
  obtain ⟨_, _, a, b⟩ := h
  exact a.near.symm.trans b.near

theorem eq : l.tgt = m.tgt := by
  obtain ⟨_, _, a, b⟩ := h
  exact a.eq.symm.trans b.eq

theorem under (d : Lane U s t) : Under l s m t := by
  obtain ⟨_, _, a, b⟩ := h
  exact a.cancel_left b d

theorem links (e : l.Same n) (d : m.Same p) : Align n s p t := by
  obtain ⟨_, _, a, b⟩ := h
  exact ⟨_, _, a.links (.refl _) e, b.links (.refl _) d⟩

theorem replace (e : ∀ᶠ i in (U : Filter ι), (s i).Same (u i))
    (d : ∀ᶠ i in (U : Filter ι), (t i).Same (v i)) :
    Align l u m v := by
  obtain ⟨_, _, a, b⟩ := h
  exact ⟨_, _, a.trans (.same a.tgt e), b.trans (.same b.tgt d)⟩

end

theorem refl (h : Compat l s) : Align l s l s := (Under.refl h).align

theorem same (h : Compat l s) (e : ∀ᶠ i in (U : Filter ι), (s i).Same (t i)) :
    Align l s l t :=
  (Under.same h e).align

theorem same_link (h : Align l s m s) : l.Same m :=
  (Under.refl h.src).unique_right (h.under (.refl h.src.valid))

variable [∀ i, (C i).Ab]

theorem trans (h : Align l s m t) (k : Align m t n u) : Align l s n u := by
  obtain ⟨_, _, a, b⟩ := h
  obtain ⟨_, _, c, d⟩ := k
  have r := b.near.trans c.near.symm
  obtain ⟨p, _, j⟩ := r.meet_left.exists_left b.src
  exact ⟨_, _, j.trans a, ((j.trans b).cancel_right c r.meet_right).trans d⟩

theorem unique (h : Align l s m t) (k : Align l s n t) : m.Same n :=
  (h.symm.trans k).same_link

theorem lower (h : Align l s m t) (d : Lane U u s) (e : Lane U u t) :
    ∃ n : F.UPLink, n.src = (fun i => (u i).obj) ∧ Under n u l s ∧ Under n u m t := by
  obtain ⟨n, sn, a⟩ := d.exists_left h.src
  exact ⟨n, sn, a, (a.align.trans h).under e⟩

end Align

theorem Near.exists_align [∀ i, (C i).Ab] (h : Near U s t) (cl : Compat l s) :
    ∃ m : F.UPLink, m.src = (fun i => (t i).obj) ∧ Align l s m t := by
  obtain ⟨_, _, a⟩ := h.meet_left.exists_left cl
  obtain ⟨_, e, b⟩ := h.meet_right.exists_right a.src
  exact ⟨_, e, _, _, a, b⟩

/-! ## Commuting arrows -/

variable {j : ∀ i, (C i).Arr}

theorem Under.comm (h : Under l s m t) (k : Under n u p v)
    (o : ∀ᶠ i in (U : Filter ι), (s i).Over (u i) (j i) (f i))
    (r : ∀ᶠ i in (U : Filter ι), (t i).Over (v i) (j i) (g i))
    (ha : l.Arr n f a) (hb : m.Arr p g b) :
    a = b := by
  have e := (k.arr.comp ha).unique_of (hb.comp h.arr') (by
    filter_upwards [h.lane.over, k.lane.over, o, r] with i hi ki oi ri
    exact (ki.id_comp oi).unique (ri.comp_id hi))
  rwa [Arr.id_comp ha.tgt, Arr.comp_id hb.src] at e

theorem Align.comm [∀ i, (C i).Ab] (h : Align l s m t) (k : Align n u p v)
    (o : ∀ᶠ i in (U : Filter ι), (s i).Over (u i) (j i) (f i))
    (r : ∀ᶠ i in (U : Filter ι), (t i).Over (v i) (j i) (g i))
    (ha : l.Arr n f a) (hb : m.Arr p g b) :
    a = b := by
  obtain ⟨q, _, hs, ht⟩ := h.lower h.near.meet_left h.near.meet_right
  obtain ⟨q', _, ku, kv⟩ := k.lower k.near.meet_left k.near.meet_right
  have w := (h.near.meet_span k.near (o.mono fun _ oi => oi.span)
    (r.mono fun _ ri => ri.span)).mono fun _ wi => wi.over
  have d := q.arr_self q' (hs.src.on ku.src (w.mono fun _ wi => wi.obj))
  exact (hs.comm ku w o d ha).symm.trans (ht.comm kv w r d hb)

theorem Align.arr [∀ i, (C i).Ab] (h : Align l s m t) (k : Align n u p v)
    (o : ∀ᶠ i in (U : Filter ι), (s i).Over (u i) (j i) (f i))
    (r : ∀ᶠ i in (U : Filter ι), (t i).Over (v i) (j i) (g i))
    (ha : l.Arr n f a) :
    m.Arr p g a := by
  have hb := m.arr_self p (h.tgt.on k.tgt (r.mono fun _ ri => ri.obj))
  rwa [h.comm k o r ha hb]

/-! ## Cut transfer -/

variable [F.PP]

theorem Under.move (h : Under l s m t) (ha : l.Cut A x) :
    m.Cut (fun i => (t i).push ((s i).pull (A i))) x := by
  have b := h.arr.map ha
  rw [Ob.map_id, inf_eq_left.mpr ha.le_full] at b
  exact b.congr (h.lane.over.mono fun _ o => o.map_eq_push_id _)

theorem Under.move_back (h : Under l s m t) (hb : m.Cut B y) :
    l.Cut (fun i => (s i).push ((t i).pull (B i))) y := by
  have a := h.arr'.comap hb
  rw [Ob.comap_id, inf_eq_left.mpr hb.le_full] at a
  exact a.congr (h.lane.over.mono fun _ o => o.comap_eq_push_id _)

theorem Compat.inside (h : Compat l s) (ha : l.Cut A x) :
    ∀ᶠ i in (U : Filter ι), A i ≤ (s i).obj.full := by
  filter_upwards [ha.host, h.eq] with i hi e
  rwa [← e]

theorem Compat.cut (h : Compat l s)
    (e : ∀ᶠ i in (U : Filter ι), A i ≤ (s i).obj.full) :
    l.Cut A (l.cut A) := by
  apply l.cut_self
  filter_upwards [e,h.eq] with i hi he
  rwa [he]

variable [D.Length] [F.LengthPreserving]

theorem Compat.gap_pull (h : Compat l s) (ha : l.Cut A x) (hb : l.Cut B y) :
    Tendsto (fun i => gap ((s i).pull (A i)) ((s i).pull (B i))) U (𝓝 (gap x y)) := by
  refine (ha.gap hb).congr' ?_
  filter_upwards [h.valid, h.inside ha] with i hi e
  exact (hi.gap_pull e _).symm

namespace Align

theorem gap_pull (h : Align l s m t) (ha : l.Cut A x) (hb : m.Cut B y) :
    Tendsto (fun i => gap ((s i).pull (A i)) ((t i).pull (B i))) U (𝓝 (gap x y)) := by
  obtain ⟨_, _, j, k⟩ := h
  exact (j.near.symm.move A).symm.tendsto_gap (k.near.symm.move B).symm
    (j.src.gap_pull (j.move_back ha) (k.move_back hb))

theorem dist_pull (h : Align l s m t) (ha : l.Cut A x) (hb : m.Cut B y) :
    Tendsto (fun i => dist ((s i).pull (A i)) ((t i).pull (B i))) U (𝓝 (dist x y)) :=
  (h.gap_pull ha hb).add (h.symm.gap_pull hb ha)

theorem close (h : Align l s m t) (ha : l.Cut A x) (hb : m.Cut B x) :
    Close U (fun i => (s i).pull (A i)) (fun i => (t i).pull (B i)) := by
  have a := h.dist_pull ha hb
  rwa [dist_self] at a

variable [D.Ranked]

theorem cut_eq (h : Align l s m t) (ha : l.Cut A x) (hb : m.Cut B y)
    (e : Close U (fun i => (s i).pull (A i)) (fun i => (t i).pull (B i))) :
    x = y :=
  dist_eq_zero.mp (tendsto_nhds_unique (h.dist_pull ha hb) e)

theorem cut_le (h : Align l s m t) (ha : l.Cut A x) (hb : m.Cut B y)
    (e : Tendsto (fun i => gap ((s i).pull (A i)) ((t i).pull (B i))) U (𝓝 0)) :
    x ≤ y :=
  gap_eq_zero.mp (tendsto_nhds_unique (h.gap_pull ha hb) e)

theorem cut (h : Align l s m t) (ha : l.Cut A x)
    (hb : ∀ᶠ i in (U : Filter ι), B i ≤ (t i).obj.full)
    (e : Close U (fun i => (s i).pull (A i)) (fun i => (t i).pull (B i))) :
    m.Cut B x := by
  have c := h.tgt.cut hb
  rwa [h.cut_eq ha c e]

theorem move (h : Align l s m t) (ha : l.Cut A x) :
    m.Cut (fun i => (t i).push ((s i).pull (A i))) x :=
  h.cut ha (h.tgt.valid.mono fun _ vi => vi.push_le _) (h.near.move _)

theorem push (h : Align l s m t) (ha : l.Cut (fun i => (s i).push (A i)) x)
    (e : Close U A B) :
    m.Cut (fun i => (t i).push (B i)) x :=
  h.cut ha (h.tgt.valid.mono fun _ vi => vi.push_le _) (h.near.clamp e)

end Align

theorem Compat.rk (h : Compat l s) :
    Tendsto (fun i => (s i).obj.rk) U (𝓝 l.tgt.rk) :=
  l.rk.congr' (h.eq.mono fun _ e => congrArg _ e)

/-- If the lower endpoints agree, needn't estimate the upper. -/
theorem Under.of_over_lo
    (q : ∀ᶠ i in (U : Filter ι), (s i).Over (t i) (s i).host.id (f i))
    (e : ∀ᶠ i in (U : Filter ι), (s i).lo = (t i).lo)
    (a : l.Arr m f l.tgt.id) :
    Under l s m t := by
  have h : Compat l s :=
    ⟨q.mono fun _ o => o.src, (a.host.and q).mono fun _ g => g.1.src.symm.trans g.2.obj.src⟩
  have k : Compat m t :=
    ⟨q.mono fun _ o => o.tgt, (a.host.and q).mono fun _ g => g.1.tgt.symm.trans g.2.obj.tgt⟩
  refine .of_over h k ⟨h.valid, k.valid, q.mono (fun _ o => o.host_tgt), Close.of_eq e, ?_⟩ q a
  have eq : l.tgt = m.tgt := a.tgt
  have d := k.rk.sub h.rk
  rw [eq, sub_self] at d
  refine d.congr' ?_
  filter_upwards [q,e] with i o ei
  rw [o.src.rk_obj, o.tgt.rk_obj, ei, sub_sub_sub_cancel_right,
    Cut.dist_eq, d1_of_le o.hi]

end OAI.NumberTheory.BSD.RADCOM.Sheet.Endpt
