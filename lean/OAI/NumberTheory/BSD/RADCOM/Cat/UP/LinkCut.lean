module
public import OAI.NumberTheory.BSD.RADCOM.Cat.UP.LinkOps
public import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Map
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Reflection

/-!
# Cuts across ultraproduct links
-/

@[expose] public section
noncomputable section
open Filter OAI.NumberTheory.HeckeWeil.AR
open scoped Topology
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Map.UPLink

variable {ι : Type*} {U : Ultrafilter ι}
variable {C : ι → Sheet} [∀ i, (C i).Length]
variable {X Y Z : ∀ i, (C i).Ob}
variable {A B : ∀ i, (C i).Cut}
variable {f g : ∀ i, (C i).Arr}
variable [Small.{1} ι] [UPTheory]

open Sheet.UP
variable {D : Sheet} {F : (UP U C).Map D} {l m n : F.UPLink}
variable {a b : D.Arr} {u v : D.Cut}

/-! ## Arrow basics (for use in the cut API) -/

theorem arr_def (l m : F.UPLink) (f) :
    l.arr m f = l.toLink.arr m.toLink (UP.arr U f) := rfl

@[simp, wt] theorem src_arr (l m : F.UPLink) (f) :
    (l.arr m f).src = l.tgt := Link.src_arr l.toLink m.toLink (UP.arr U f)
@[simp, wt] theorem tgt_arr (l m : F.UPLink) (f) :
    (l.arr m f).tgt = m.tgt := Link.tgt_arr l.toLink m.toLink (UP.arr U f)

theorem arr_congr (l m : F.UPLink) (e : ∀ᶠ i in (U : Filter ι), f i = g i) :
    l.arr m f = l.arr m g := by rw [arr_def, arr_def, UP.arr_congr e]

theorem Arr.congr (h : l.Arr m f a)
    (e : ∀ᶠ i in (U : Filter ι), f i = g i) :
    l.Arr m g a where
  host := (h.host.and e).mono fun _ hi => hi.2 ▸ hi.1
  eq := (l.arr_congr m e).symm.trans h.eq

theorem Arr.fits (h : l.Arr m f a) : FitsArr U f :=
  .of_on l.fits m.fits h.host

theorem Arr.up_on (h : l.Arr m f a) :
    UP.arr U f :ₒ l.toLink.src ⟶ m.toLink.src :=
  UP.arr_on h.host

theorem Arr.transport (h : l.Arr m f a) :
    l.toLink.arr m.toLink (UP.arr U f) = a :=
  h.eq

theorem Arr.on (h : l.Arr m f a) :
    a :ₒ l.tgt ⟶ m.tgt := by rw [← h.eq]; wt

theorem Arr.src (h : l.Arr m f a) : a.src = l.tgt := h.on.src
theorem Arr.tgt (h : l.Arr m f a) : a.tgt = m.tgt := h.on.tgt

theorem Arr.unique (h : l.Arr m f a) (k : l.Arr m f b) : a = b :=
  h.eq.symm.trans k.eq

theorem arr_self (l m : F.UPLink)
    (h : ∀ᶠ i in (U : Filter ι), f i :ₒ l.src i ⟶ m.src i) :
    l.Arr m f (l.arr m f) := ⟨h, rfl⟩

variable [F.PP]

/-! ## Basic cut API -/

theorem cut_congr (l : F.UPLink) (e : ∀ᶠ i in (U : Filter ι), A i = B i) :
    l.cut A = l.cut B := by
  unfold cut
  exact congrArg _ (UP.cut_congr (e.mono fun i hi => by rw [hi]))

@[wt] theorem cut_le_full (l : F.UPLink) (A) : l.cut A ≤ l.tgt.full :=
  Link.cut_le_full l.toLink _

theorem cut_eq_of_fits (l : F.UPLink) (ha : FitsCut U A) :
    l.cut A = l.toLink.cut (UP.cut U A) := by
  rw [cut, UP.cut_inf ha l.fits.full, UP.cut_full l.fits]
  exact l.toLink.cut_inf_src _

theorem cut_eq (l : F.UPLink) (ha : ∀ᶠ i in (U : Filter ι), A i ≤ (l.src i).full) :
    l.cut A = l.toLink.cut (UP.cut U A) :=
  cut_eq_of_fits l (l.fits.cut ha)

theorem Cut.fits (h : l.Cut A u) : FitsCut U A :=
  l.fits.cut h.host

theorem Cut.transport (h : l.Cut A u) :
    l.toLink.cut (UP.cut U A) = u :=
  (cut_eq l h.host).symm.trans h.eq

theorem cut_of (l : F.UPLink) (ha : ∀ᶠ i in (U : Filter ι), A i ≤ (l.src i).full)
    (e : l.toLink.cut (UP.cut U A) = u) :
    l.Cut A u :=
  ⟨ha, (cut_eq l ha).trans e⟩

theorem cut_self (l : F.UPLink) (ha : ∀ᶠ i in (U : Filter ι), A i ≤ (l.src i).full) :
    l.Cut A (l.cut A) := ⟨ha, rfl⟩

theorem Cut.unique (h : l.Cut A u) (k : l.Cut A v) : u = v :=
  h.eq.symm.trans k.eq

theorem Cut.le_full (h : l.Cut A u) : u ≤ l.tgt.full :=
  h.eq ▸ cut_le_full ..

theorem Cut.up_le (h : l.Cut A u) : UP.cut U A ≤ l.toLink.src.full :=
  UP.cut_le l.fits h.host

theorem Cut.congr (h : l.Cut A u) (e : ∀ᶠ i in (U : Filter ι), A i = B i) :
    l.Cut B u where
  host := (h.host.and e).mono fun _ hi => hi.2 ▸ hi.1
  eq := (l.cut_congr e).symm.trans h.eq

theorem cut_restrict (l : F.UPLink) (A : ∀ i, (C i).Cut) :
    l.Cut (fun i => A i ⊓ (l.src i).full) (l.cut A) :=
  l.cut_of (.of_forall fun _ => inf_le_right) rfl

theorem cut_mono (l : F.UPLink) (h : ∀ᶠ i in (U : Filter ι), A i ≤ B i) :
    l.cut A ≤ l.cut B :=
  l.toLink.cut_mono (UP.cut_mono (l.cut_restrict B).fits
    (h.mono fun _ hi => inf_le_inf hi le_rfl))

theorem Cut.mono (h : l.Cut A u) (k : l.Cut B v)
    (e : ∀ᶠ i in (U : Filter ι), A i ≤ B i) :
    u ≤ v := by rw [← h.eq, ← k.eq]; exact l.cut_mono e

/-! ## Lattice and PP operations -/

theorem Cut.bot (l : F.UPLink) : l.Cut (fun _ => ⊥) ⊥ :=
  l.cut_of (.of_forall fun _ => bot_le) (by rw [UP.cut_bot, Link.cut_bot])

@[simp] theorem cut_bot (l : F.UPLink) : l.cut (fun _ => ⊥) = ⊥ :=
  (Cut.bot l).eq

theorem Cut.full (l : F.UPLink) : l.Cut (fun i => (l.src i).full) l.tgt.full :=
  l.cut_of (.of_forall fun _ => le_rfl) (by
    rw [UP.cut_full l.fits]
    exact l.toLink.cut_full)

@[simp] theorem cut_full (l : F.UPLink) :
    l.cut (fun i => (l.src i).full) = l.tgt.full :=
  (Cut.full l).eq

theorem Cut.inf (h : l.Cut A u) (k : l.Cut B v) :
    l.Cut (fun i => A i ⊓ B i) (u ⊓ v) := by
  apply l.cut_of
  · exact h.host.mono fun _ hi => inf_le_left.trans hi
  · rw [UP.cut_inf h.fits k.fits, Link.cut_inf, h.transport, k.transport]

theorem cut_inf (l : F.UPLink) (A B : ∀ i, (C i).Cut) :
    l.cut (fun i => A i ⊓ B i) = l.cut A ⊓ l.cut B :=
  (l.cut_restrict _).unique (((l.cut_restrict A).inf (l.cut_restrict B)).congr
    (.of_forall fun _ => by rw [inf_inf_inf_comm, inf_idem]))

theorem Cut.sup (h : l.Cut A u) (k : l.Cut B v) :
    l.Cut (fun i => A i ⊔ B i) (u ⊔ v) := by
  apply l.cut_of
  · exact (h.host.and k.host).mono fun _ hi => sup_le hi.1 hi.2
  · rw [UP.cut_sup h.fits k.fits, Link.cut_sup, h.transport, k.transport]

theorem cut_sup (l : F.UPLink) (A B : ∀ i, (C i).Cut) :
    l.cut (fun i => A i ⊔ B i) = l.cut A ⊔ l.cut B :=
  (l.cut_restrict _).unique (((l.cut_restrict A).sup (l.cut_restrict B)).congr
    (.of_forall fun _ => (Sheet.Cut.sup_inf_full_distrib ..).symm))

theorem Arr.map (p : l.Arr m f a) (h : l.Cut A u) :
    m.Cut (fun i => (f i).map (A i)) (a.map u) := by
  apply m.cut_of
  · exact p.host.mono fun i hi => by rw [← hi.tgt]; exact Sheet.Arr.map_le_full ..
  · rw [UP.cut_map p.fits h.fits, Link.cut_map l.toLink m.toLink _ p.up_on,
      p.transport, h.transport]

theorem Arr.cut_map (p : l.Arr m f a) (A : ∀ i, (C i).Cut) :
    m.cut (fun i => (f i).map (A i)) = a.map (l.cut A) :=
  ((p.map (l.cut_restrict A)).congr (p.host.mono fun i hi => by
    rw [← hi.src, Sheet.Arr.map_inf_src])).eq

theorem Arr.im (p : l.Arr m f a) :
    m.Cut (fun i => (f i).im) a.im := by
  apply m.cut_of
  · exact p.host.mono fun i hi => by rw [← hi.tgt]; exact Sheet.Arr.im_le_full _
  · rw [UP.cut_im p.fits, Link.cut_im l.toLink m.toLink p.up_on, p.transport]

theorem Arr.comap (p : l.Arr m f a) (h : m.Cut A u) :
    l.Cut (fun i => (f i).comap (A i)) (a.comap u) := by
  apply l.cut_of
  · exact p.host.mono fun i hi => by rw [← hi.src]; exact Sheet.Arr.comap_le_full ..
  · rw [UP.cut_comap p.fits h.fits, Link.cut_comap l.toLink m.toLink _ p.up_on,
      p.transport, h.transport]

theorem Arr.cut_comap (p : l.Arr m f a) (A : ∀ i, (C i).Cut) :
    l.cut (fun i => (f i).comap (A i)) = a.comap (m.cut A) :=
  ((p.comap (m.cut_restrict A)).congr (p.host.mono fun i hi => by
    rw [← hi.tgt, Sheet.Arr.comap_inf_tgt])).eq

theorem Arr.ker (p : l.Arr m f a) :
    l.Cut (fun i => (f i).ker) a.ker := by
  apply l.cut_of
  · exact p.host.mono fun i hi => by rw [← hi.src]; exact Sheet.Arr.ker_le_full _
  · rw [UP.cut_ker p.fits, Link.cut_ker l.toLink m.toLink p.up_on, p.transport]

theorem Cut.box (h : l.Cut A u) (k : m.Cut B v) :
    (l.plus m).Cut (fun i => (l.src i).box (m.src i) (A i) (B i))
      (l.tgt.box m.tgt u v) := by
  apply cut_of
  · exact .of_forall fun _ => Ob.box_le_full ..
  · rw [toLink_plus, UP.cut_box l.fits m.fits h.fits k.fits,
      Link.cut_box _ _ _ _ (src_toLink _).symm (src_toLink _).symm, h.transport, k.transport,
      tgt_toLink, tgt_toLink]

theorem cut_box (l m : F.UPLink) (A B : ∀ i, (C i).Cut) :
    (l.plus m).cut (fun i => (l.src i).box (m.src i) (A i) (B i)) =
      l.tgt.box m.tgt (l.cut A) (m.cut B) := by
  have h := (l.cut_restrict A).box (m.cut_restrict B)
  simp only [Ob.box_inf_full_left, Ob.box_inf_full_right] at h
  exact h.eq

theorem Arr.graph (p : l.Arr m f a) :
    (l.plus m).Cut (fun i => (f i).graph) a.graph := by
  apply cut_of
  · exact p.host.mono fun _ hi => hi.graph_le_full
  · rw [toLink_plus, UP.cut_graph p.fits, Link.cut_graph _ _ p.up_on, p.transport]

/-! ## Lifting cuts -/

theorem cut_surj_all [F.CutSurj] (l : F.UPLink) (hu : u ≤ l.tgt.full) :
    ∃ A, (∀ i, A i ≤ (l.src i).full) ∧ l.Cut A u := by
  obtain ⟨q, hq, e⟩ := l.toLink.cut_surj hu
  obtain ⟨A, h, rfl⟩ := cut_lift_on l.fits hq
  exact ⟨A, h, l.cut_of (.of_forall h) e⟩

theorem cut_surj [F.CutSurj] (l : F.UPLink) (hu : u ≤ l.tgt.full) :
    ∃ A, l.Cut A u := by
  obtain ⟨A, _, h⟩ := l.cut_surj_all hu
  exact ⟨A, h⟩

/-! ## Length -/

variable [D.Length] [F.LengthPreserving]

theorem Cut.len (h : l.Cut A u) :
    Tendsto (fun i => len (A i)) U (𝓝 (len u)) := by
  rw [← h.transport, Link.len_cut _ h.up_le]
  exact cut_len h.fits

theorem rk (l : F.UPLink) : Tendsto (fun i => (l.src i).rk) U (𝓝 l.tgt.rk) :=
  (Cut.full l).len

theorem Arr.len (p : l.Arr m f a) :
    Tendsto (fun i => len (f i)) U (𝓝 (len a)) :=
  p.im.len

theorem Cut.gap (h : l.Cut A u) (k : l.Cut B v) :
    Tendsto (fun i => gap (A i) (B i)) U (𝓝 (gap u v)) :=
  h.len.sub (h.inf k).len

theorem Cut.dist (h : l.Cut A u) (k : l.Cut B v) :
    Tendsto (fun i => dist (A i) (B i)) U (𝓝 (dist u v)) :=
  (h.gap k).add (k.gap h)

end OAI.NumberTheory.BSD.RADCOM.Sheet.Map.UPLink
