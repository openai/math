module
public import OAI.NumberTheory.BSD.RADCOM.Cat.UP.LinkCut

/-!
# Arrow operations on ultraproduct links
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
variable {D : Sheet} {F : (UP U C).Map D} {l m n p : F.UPLink}
variable {a b : D.Arr} {u v : D.Cut}

theorem arr_of (l m : F.UPLink) (h : ∀ᶠ i in (U : Filter _), f i :ₒ l.src i ⟶ m.src i)
    (e : l.toLink.arr m.toLink (UP.arr U f) = a) : l.Arr m f a :=
  ⟨h,e⟩

theorem Arr.square (h : l.Arr m f a) :
    a ⊚ l.iso = m.iso ⊚ F.arr (UP.arr U f) := by
  rw [← h.transport]
  exact Link.arr_iso _ _ h.up_on.src

theorem arr_of_square (h : ∀ᶠ i in (U : Filter _), f i :ₒ l.src i ⟶ m.src i)
    (s : a.src = l.tgt)
    (e : a ⊚ l.iso = m.iso ⊚ F.arr (UP.arr U f)) :
    l.Arr m f a :=
  arr_of _ _ h (Link.arr_eq _ _ (UP.arr_on h).src s e)

namespace Arr

theorem id (l : F.UPLink) :
    l.Arr l (fun i => (l.src i).id) l.tgt.id := by
  refine arr_of _ _ (.of_forall fun _ => by wt) ?_
  rw [UP.arr_id l.fits]
  exact Link.arr_id _

theorem zero (l m : F.UPLink) :
    l.Arr m (fun i => (l.src i).zero (m.src i)) (l.tgt.zero m.tgt) := by
  refine arr_of _ _ (.of_forall fun _ => by wt) ?_
  rw [UP.arr_zero l.fits m.fits]
  exact Link.arr_zero _ _

theorem add (h : l.Arr m f a) (k : l.Arr m g b) :
    l.Arr m (fun i => f i + g i) (a + b) := by
  apply arr_of
  · filter_upwards [h.host,k.host] with i hi ki
    wt
  · rw [UP.arr_add h.fits k.fits,
      Link.arr_add l.toLink m.toLink h.up_on k.up_on,
      h.transport, k.transport]

theorem sub (h : l.Arr m f a) (k : l.Arr m g b) :
    l.Arr m (fun i => f i - g i) (a - b) := by
  apply arr_of
  · filter_upwards [h.host,k.host] with i hi ki
    wt
  · rw [UP.arr_sub h.fits k.fits,
      Link.arr_sub l.toLink m.toLink h.up_on k.up_on,
      h.transport, k.transport]

theorem comp (h : m.Arr n f a) (k : l.Arr m g b) :
    l.Arr n (fun i => f i ⊚ g i) (a ⊚ b) := by
  apply arr_of
  · filter_upwards [h.host,k.host] with i hi ki
    wt
  · rw [UP.arr_comp h.fits k.fits,
      Link.arr_comp l.toLink m.toLink n.toLink k.up_on h.up_on,
      h.transport, k.transport]

theorem pair (h : l.Arr m f a) (k : l.Arr n g b) :
    l.Arr (m.plus n) (fun i => (f i).pair (g i)) (a.pair b) := by
  apply arr_of
  · filter_upwards [h.host,k.host] with i hi ki
    simp only [src_plus]
    wt
  · rw [UP.arr_pair h.fits k.fits, toLink_plus,
      Link.arr_pair l.toLink m.toLink n.toLink h.up_on k.up_on,
      h.transport, k.transport]

theorem copair (h : l.Arr n f a) (k : m.Arr n g b) :
    (l.plus m).Arr n (fun i => (f i).copair (g i)) (a.copair b) := by
  apply arr_of
  · filter_upwards [h.host,k.host] with i hi ki
    simp only [src_plus]
    wt
  · rw [UP.arr_copair h.fits k.fits, toLink_plus,
      Link.arr_copair l.toLink m.toLink n.toLink h.up_on k.up_on,
      h.transport, k.transport]

theorem plus (h : l.Arr n f a) (k : m.Arr p g b) :
    (l.plus m).Arr (n.plus p) (fun i => f i ⊞ g i) (a ⊞ b) := by
  apply arr_of
  · filter_upwards [h.host,k.host] with i hi ki
    simp only [src_plus]
    wt
  · rw [UP.arr_plus h.fits k.fits, toLink_plus, toLink_plus,
      Link.arr_plus l.toLink m.toLink n.toLink p.toLink h.up_on k.up_on,
      h.transport, k.transport]

theorem neg (h : l.Arr m f a) : l.Arr m (fun i => -f i) (-a) := by
  apply arr_of
  · exact h.host.mono fun i hi => by wt
  · rw [UP.arr_neg h.fits, Link.arr_neg _ _ h.up_on, h.transport]

theorem fst (l m : F.UPLink) :
    (l.plus m).Arr l (fun i => (l.src i).fst (m.src i)) (l.tgt.fst m.tgt) := by
  refine arr_of _ _ (.of_forall fun _ => by simp only [src_plus]; wt) ?_
  rw [UP.arr_fst l.fits m.fits, toLink_plus]
  exact Link.arr_fst _ _

theorem snd (l m : F.UPLink) :
    (l.plus m).Arr m (fun i => (l.src i).snd (m.src i)) (l.tgt.snd m.tgt) := by
  refine arr_of _ _ (.of_forall fun _ => by simp only [src_plus]; wt) ?_
  rw [UP.arr_snd l.fits m.fits, toLink_plus]
  exact Link.arr_snd _ _

theorem inl (l m : F.UPLink) :
    l.Arr (l.plus m) (fun i => (l.src i).inl (m.src i)) (l.tgt.inl m.tgt) := by
  refine arr_of _ _ (.of_forall fun _ => by simp only [src_plus]; wt) ?_
  rw [UP.arr_inl l.fits m.fits, toLink_plus]
  exact Link.arr_inl _ _

theorem inr (l m : F.UPLink) :
    m.Arr (l.plus m) (fun i => (l.src i).inr (m.src i)) (l.tgt.inr m.tgt) := by
  refine arr_of _ _ (.of_forall fun _ => by simp only [src_plus]; wt) ?_
  rw [UP.arr_inr l.fits m.fits, toLink_plus]
  exact Link.arr_inr _ _

theorem iso (h : l.Arr m f a) (e : ∀ᶠ i in (U : Filter _), (f i).Iso) :
    a.Iso := h.transport ▸ Link.iso_arr _ _ h.up_on (UP.arr_iso h.fits e)

variable [F.MidExact]

theorem mono (h : l.Arr m f a) (e : ∀ᶠ i in (U : Filter _), (f i).Mono) :
    a.Mono := h.transport ▸ Link.mono_arr _ _ h.up_on (UP.arr_mono h.fits e)

theorem epi (h : l.Arr m f a) (e : ∀ᶠ i in (U : Filter _), (f i).Epi) :
    a.Epi := h.transport ▸ Link.epi_arr _ _ h.up_on (UP.arr_epi h.fits e)

theorem exact_of (h : l.Arr m f a) (k : m.Arr n g b)
    (e : ∀ᶠ i in (U : Filter _), Exact (f i) (g i)) :
    Exact a b := by
  rw [← h.transport, ← k.transport]
  exact Link.exact_arr _ _ _ h.up_on k.up_on (UP.arr_exact h.fits k.fits e)

end Arr

/-! ## Comparing links -/

def cmp (l m : F.UPLink) : D.Arr := l.toLink.cmp m.toLink

@[simp, wt] theorem src_cmp (l m : F.UPLink) : (l.cmp m).src = l.tgt :=
  Link.src_cmp ..
@[simp, wt] theorem tgt_cmp (l m : F.UPLink) : (l.cmp m).tgt = m.tgt :=
  Link.tgt_cmp ..

@[simp] theorem cmp_self (l : F.UPLink) : l.cmp l = l.tgt.id :=
  Link.cmp_self _

theorem src_ae_iff :
    (∀ᶠ i in (U : Filter _), l.src i = m.src i) ↔ l.toLink.src = m.toLink.src :=
  ⟨ob_congr, ob_reflect l.fits m.fits⟩

theorem arr_cmp (h : ∀ᶠ i in (U : Filter _), l.src i = m.src i) :
    l.Arr m (fun i => (l.src i).id) (l.cmp m) := by
  refine arr_of _ _ (h.mono fun i hi => by wt) ?_
  rw [UP.arr_id l.fits]
  exact Link.arr_id_cmp _ _ rfl

theorem iso_cmp (h : ∀ᶠ i in (U : Filter _), l.src i = m.src i) :
    (l.cmp m).Iso := Link.iso_cmp _ _ (src_ae_iff.mp h)

theorem eq_of_cmp (h : l.src = m.src) (e : l.cmp m = l.tgt.id) :
    l = m :=
  ext_link h (Link.eq_of_cmp (by simp only [src_toLink,h]) e)

theorem toLink_eq
    (h : ∀ᶠ i in (U : Filter _), l.src i = m.src i)
    (e : l.iso = m.iso) :
    l.toLink = m.toLink :=
  Link.ext (src_ae_iff.mp h) e

/-- Equality of links by comparing arrows to a common target. -/
theorem eq_of_mono (h : l.src = m.src) (i : l.Arr n f a) (j : m.Arr n f a)
    (ma : a.Mono) : l = m := by
  refine ext h (ma.cancel ?_ ?_ (i.square.trans j.square.symm))
  · exact (tgt_iso l).trans i.src.symm
  · exact (tgt_iso m).trans j.src.symm

theorem Arr.cmp (i : l.Arr m f a) (j : n.Arr p f b) :
    b ⊚ l.cmp n = m.cmp p ⊚ a := by
  rw [← i.transport, ← j.transport, UPLink.cmp, UPLink.cmp,
    Link.arr_cmp _ _ _ (i.up_on.src.symm.trans j.up_on.src),
    Link.cmp_arr _ _ _ i.up_on.tgt]

section
open Sheet.Arr Ob

theorem eq_of_epi (h : l.src = m.src) (i : n.Arr l f a) (j : n.Arr m f a)
    (ea : a.Epi) : l = m := by
  apply eq_of_cmp h
  have t := i.tgt
  refine ea.cancel (by wt) (by wt) ?_
  have s := i.src
  rwₒ [← i.cmp j, cmp_self, id_comp, comp_id]

theorem Cut.cmp [F.PP] (i : l.Cut A u) (j : m.Cut A v)
    (h : ∀ᶠ t in (U : Filter _), l.src t = m.src t) :
    (l.cmp m).map u = v :=
  ((arr_cmp h).map i).unique (j.congr (i.host.mono fun _ ht => by rw [Ob.map_id, inf_eq_left.mpr ht]))

theorem cmp_iso (h : ∀ᶠ i in (U : Filter _), l.src i = m.src i) :
    l.cmp m ⊚ l.iso = m.iso := Link.cmp_iso _ _ (src_ae_iff.mp h)

theorem cmp_cmp (h : ∀ᶠ i in (U : Filter _), l.src i = m.src i) (n : F.UPLink) :
    m.cmp n ⊚ l.cmp m = l.cmp n := Link.cmp_cmp _ _ _ (src_ae_iff.mp h)

theorem inv_cmp (h : ∀ᶠ i in (U : Filter _), l.src i = m.src i) :
    (l.cmp m).inv = m.cmp l := Link.inv_cmp _ _ (src_ae_iff.mp h)

theorem cmp_plus
    (h : ∀ᶠ i in (U : Filter _), l.src i = n.src i)
    (k : ∀ᶠ i in (U : Filter _), m.src i = p.src i) :
    (l.plus m).cmp (n.plus p) = l.cmp n ⊞ m.cmp p := by
  rw [cmp, toLink_plus, toLink_plus]
  exact Link.cmp_plus _ _ _ _ (src_ae_iff.mp h) (src_ae_iff.mp k)

theorem eq_zero (h : l.src = fun _ => 0) (k : l.tgt = 0) : l = 0 := by
  apply ext_link h
  rw [toLink_zero]
  exact Link.eq_zero (by simp [h]) k

theorem eq_plus (h : n.src = fun i => l.src i ⊞ m.src i)
    (fst : n.Arr l (fun i => (l.src i).fst (m.src i)) (l.tgt.fst m.tgt))
    (snd : n.Arr m (fun i => (l.src i).snd (m.src i)) (l.tgt.snd m.tgt)) :
    n = l.plus m := by
  apply ext_link h
  rw [toLink_plus]
  apply Link.eq_plus
  · rw [src_toLink, h, UP.ob_plus l.fits m.fits]; rfl
  · rw [src_toLink, src_toLink, ← UP.arr_fst l.fits m.fits]
    exact fst.transport
  · rw [src_toLink, src_toLink, ← UP.arr_snd l.fits m.fits]
    exact snd.transport

theorem Arr.inv (h : l.Arr m f a) (e : ∀ᶠ i in (U : Filter _), (f i).Iso) :
    m.Arr l (fun i => (f i).inv) a.inv := by
  have t := arr_self m l (f := fun i => (f i).inv) (h.host.mono fun _ hi => by wt)
  refine ⟨t.host, (h.iso e).epi.cancel (h.tgt.trans (by wt)) (by wt) ?_⟩
  rw [(h.iso e).inv_comp, h.src]
  exact (t.comp h).unique ((Arr.id l).congr ((e.and h.host).mono fun i hi => by
    rw [hi.1.inv_comp, hi.2.src]))

/-- Relink along isomorphisms on both sides. -/
theorem exists_step (l : F.UPLink) {x : D.Ob}
    (hf : ∀ᶠ i in (U : Filter _), f i :ₒ l.src i ⟶ X i)
    (ha : a :ₒ l.tgt ⟶ x)
    (ef : ∀ᶠ i in (U : Filter _), (f i).Iso) (ea : a.Iso) :
    ∃ m : F.UPLink, m.src = X ∧ m.tgt = x ∧ l.Arr m f a := by
  have hx := l.fits.of_le (Y := X) (by
    filter_upwards [hf,ef] with i h e
    rw [← h.tgt, ← h.src]
    exact e.rk_eq.ge)
  have onF : UP.arr U f :ₒ l.toLink.src ⟶ UP.ob U X := UP.arr_on hf
  have isoF := UP.arr_iso (.of_on l.fits hx hf) ef
  refine ⟨ofLink (l.toLink.step (UP.arr U f) a) hx
    ((l.toLink.src_step onF.src ha.src isoF ea).trans onF.tgt).symm, rfl,
    (l.toLink.tgt_step onF.src ha.src isoF ea).trans ha.tgt,
    arr_of _ _ hf ?_⟩
  rw [toLink_ofLink]
  exact l.toLink.arr_step onF.src ha.src isoF ea

end

/-! ## Tensor -/

section
variable [∀ i, (C i).Reg]
variable [∀ i, (C i).Tensor] [∀ i, (C i).Rectangle] [∀ i, (C i).ProductLength]
variable [D.Tensor]
variable [F.Sym]

theorem Arr.mul (h : l.Arr n f a) (k : m.Arr p g b) :
    (l * m).Arr (n * p) (fun i => f i * g i) (a * b) := by
  refine arr_of _ _ ((h.host.and k.host).mono fun _ t => t.1.mul t.2) ?_
  rw [UP.arr_mul h.fits k.fits, toLink_mul, toLink_mul,
    Link.arr_mul _ _ _ _ h.up_on k.up_on, h.transport, k.transport]

theorem Arr.one : (1 : F.UPLink).Arr 1 (fun _ => 1) 1 := by
  refine arr_of _ _ (.of_forall fun _ => Sheet.Arr.one_on) ?_
  rw [UP.arr_one, toLink_one, Link.arr_one]

theorem Arr.swap (l m : F.UPLink) :
    (l * m).Arr (m * l) (fun i => (l.src i).swap (m.src i)) (l.tgt.swap m.tgt) := by
  refine arr_of _ _ (.of_forall fun _ => Ob.swap_on ..) ?_
  rw [UP.arr_swap l.fits m.fits, toLink_mul, toLink_mul]
  exact Link.arr_swap ..

theorem cmp_mul
    (h : ∀ᶠ i in (U : Filter _), l.src i = n.src i)
    (k : ∀ᶠ i in (U : Filter _), m.src i = p.src i) :
    (l * m).cmp (n * p) = l.cmp n * m.cmp p := by
  rw [cmp, toLink_mul, toLink_mul]
  exact Link.cmp_mul _ _ _ _ (src_ae_iff.mp h) (src_ae_iff.mp k)

end

/-! ## Further change-of-link lemmas -/

namespace Arr

theorem unique_of (h : l.Arr m f a) (k : l.Arr m g b)
    (e : ∀ᶠ i in (U : Filter ι), f i = g i) : a = b :=
  (h.congr e).unique k

theorem id_of (l : F.UPLink) (e : ∀ᶠ i in (U : Filter ι), l.src i = X i) :
    l.Arr l (fun i => (X i).id) l.tgt.id :=
  (id l).congr (e.mono fun _ hi => congrArg _ hi)

theorem shortExact [F.ExactOn] (h : l.Arr m f a) (k : m.Arr n g b)
    (q : ∀ᶠ i in (U : Filter ι), ShortExact (f i) (g i)) : ShortExact a b := by
  rw [← h.transport, ← k.transport]
  exact Link.shortExact_arr _ _ _ h.up_on k.up_on (UP.arr_shortExact h.fits k.fits q)

end Arr

section
variable (l m n p : F.UPLink) (e : ∀ᶠ i in (U : Filter ι), l.src i = m.src i)

theorem arr_id_cmp : l.arr m (fun i => (l.src i).id) = l.cmp m := by
  rw [arr_def, UP.arr_id l.fits]
  exact Link.arr_id_cmp _ _ rfl

include e
theorem Arr.id_cmp : l.Arr m (fun i => (l.src i).id) (l.cmp m) where
  host := e.mono fun _ hi => ⟨rfl, hi⟩
  eq := l.arr_id_cmp m

end

theorem Arr.cmp_left (h : l.Arr m f a) (e : ∀ᶠ i in (U : Filter ι), n.src i = l.src i) :
    n.Arr m f (a ⊚ n.cmp l) :=
  (h.comp (.id_cmp n l e)).congr (by
    filter_upwards [e, h.host] with i ei hi
    rw [ei, ← hi.src]
    simp)

theorem Arr.cmp_right (h : l.Arr m f a) (e : ∀ᶠ i in (U : Filter ι), m.src i = n.src i) :
    l.Arr n f (m.cmp n ⊚ a) :=
  ((Arr.id_cmp m n e).comp h).congr (by
    filter_upwards [h.host] with i hi
    rw [← hi.tgt]
    simp)

theorem Cut.map_cmp [F.PP] (h : l.Cut A u) (e : ∀ᶠ i in (U : Filter ι), l.src i = m.src i) :
    m.Cut A ((l.cmp m).map u) :=
  ((Arr.id_cmp l m e).map h).congr
    (h.host.mono fun _ hi => by rw [Ob.map_id, inf_eq_left.mpr hi])

/-- Equivalence up to AE equality. -/
def Same (l m : F.UPLink) : Prop := l.toLink = m.toLink

namespace Same

theorem refl (l : F.UPLink) : Same l l := rfl

theorem symm (h : l.Same m) : m.Same l := Eq.symm h

theorem trans (h : l.Same m) (k : m.Same n) : l.Same n := Eq.trans h k

theorem toLink (h : l.Same m) : l.toLink = m.toLink := h

theorem src (h : l.Same m) : ∀ᶠ i in (U : Filter ι), l.src i = m.src i :=
  UP.ob_reflect l.fits m.fits (congrArg Link.src h.toLink)

theorem tgt (h : l.Same m) : l.tgt = m.tgt := congrArg Link.tgt h.toLink

theorem iso (h : l.Same m) : l.iso = m.iso := congrArg Link.iso h.toLink

theorem cmp (h : l.Same m) : l.cmp m = l.tgt.id := by
  unfold UPLink.cmp
  rw [← h.toLink]
  exact Link.cmp_self _

theorem ext (e : ∀ᶠ i in (U : Filter ι), l.src i = m.src i) (h : l.iso = m.iso) :
    l.Same m := Link.ext (UP.ob_congr e) h

theorem of_cmp (e : ∀ᶠ i in (U : Filter ι), l.src i = m.src i)
    (h : l.cmp m = l.tgt.id) : l.Same m :=
  Link.eq_of_cmp (UP.ob_congr e) h

theorem of_id (h : l.Arr m (fun i => (l.src i).id) l.tgt.id) : l.Same m :=
  of_cmp (h.host.mono fun _ hi => hi.tgt) (by rw [← arr_id_cmp, h.eq])

theorem of_mono (h : l.Arr n f a) (k : m.Arr n f a) (b : a.Mono) :
    l.Same m :=
  Link.ext_mono (h.up_on.src.symm.trans k.up_on.src)
    (h.transport.trans k.transport.symm) (k.transport.symm ▸ b)

theorem of_epi (h : n.Arr l f a) (k : n.Arr m f a) (b : a.Epi) :
    l.Same m :=
  Link.ext_epi (h.up_on.tgt.symm.trans k.up_on.tgt) k.up_on.tgt
    (h.transport.trans k.transport.symm) (k.transport.symm ▸ b)

theorem eq (h : l.Same m) (e : l.src = m.src) : l = m :=
  ext_link e h.toLink

theorem arr (h : l.Same m) (k : n.Same p) : l.arr n = m.arr p := by
  funext f
  rw [arr_def, arr_def, h.toLink, k.toLink]

theorem plus (h : l.Same m) (k : n.Same p) : (l.plus n).Same (m.plus p) := by
  unfold Same
  rw [toLink_plus, toLink_plus, h.toLink, k.toLink]

theorem cut [F.PP] (h : l.Same m) : l.cut = m.cut := by
  funext A
  unfold UPLink.cut
  rw [h.toLink]
  exact congrArg _ (UP.cut_congr (h.src.mono fun i ei => by rw [ei]))

variable [∀ i, (C i).Tensor] [∀ i, (C i).Rectangle] [∀ i, (C i).ProductLength]
variable [∀ i, (C i).Reg] [D.Tensor] [F.Sym]

theorem mul (h : l.Same m) (k : n.Same p) : (l*n).Same (m*p) := by
  unfold Same
  rw [toLink_mul, toLink_mul, h.toLink, k.toLink]

end Same

theorem Arr.same (h : l.Arr n f a) (e : l.Same m) (d : n.Same p) :
    m.Arr p f a where
  host := by
    filter_upwards [h.host, e.src, d.src] with i hi ei di
    rwa [← ei, ← di]
  eq := by rw [← e.arr d]; exact h.eq

theorem Cut.same [F.PP] (h : l.Cut A u) (e : l.Same m) : m.Cut A u where
  host := by
    filter_upwards [h.host, e.src] with i hi ei
    rwa [← ei]
  eq := by rw [← e.cut]; exact h.eq

/-! ## Change source or target -/

section
variable (l : F.UPLink) (e : ∀ᶠ i in (U : Filter ι), l.src i = X i)

def replaceSrc : F.UPLink :=
  ofLink l.toLink (l.fits.congr e) (UP.ob_congr e).symm

@[wt, simp] theorem src_replaceSrc : (l.replaceSrc e).src = X := rfl
@[wt, simp] theorem tgt_replaceSrc : (l.replaceSrc e).tgt = l.tgt := rfl
@[simp] theorem iso_replaceSrc : (l.replaceSrc e).iso = l.iso := rfl
@[simp] theorem toLink_replaceSrc : (l.replaceSrc e).toLink = l.toLink :=
  toLink_ofLink ..

theorem same_replaceSrc : l.Same (l.replaceSrc e) :=
  (l.toLink_replaceSrc e).symm

end

section
variable (l : F.UPLink) {y : D.Ob} (h : a :ₒ l.tgt ⟶ y) (j : a.Iso)

def post : F.UPLink :=
  { l with
    tgt := y
    iso := a ⊚ l.iso
    iso_on := h.comp l.iso_on
    isIso := j.comp l.isIso (l.tgt_iso.trans h.src.symm) }

@[simp, wt] theorem src_post : (l.post h j).src = l.src := rfl
@[simp, wt] theorem tgt_post : (l.post h j).tgt = y := rfl
@[simp] theorem iso_post : (l.post h j).iso = a ⊚ l.iso := rfl

@[simp] theorem cmp_post : l.cmp (l.post h j) = a := by
  have : l.cmp (l.post h j) ⊚ l.iso = a ⊚ l.iso :=
    cmp_iso (l := l) (m := l.post h j) (.of_forall fun _ => rfl)
  exact l.isIso.epi.cancel (by wt) (by wt) this

theorem arr_post : l.Arr (l.post h j) (fun i => (l.src i).id) a := by
  have t := Arr.id_cmp l (l.post h j) (.of_forall fun _ => rfl)
  rwa [l.cmp_post] at t

end

theorem Cut.post [F.PP] {y : D.Ob} (g : l.Cut A u)
    (h : a :ₒ l.tgt ⟶ y) (j : a.Iso) :
    (l.post h j).Cut A (a.map u) := by
  have t := g.map_cmp (m := l.post h j) (.of_forall fun _ => rfl)
  rwa [l.cmp_post] at t

theorem Arr.post {y : D.Ob} (k : l.Arr m g b)
    (h : a :ₒ m.tgt ⟶ y) (j : a.Iso) :
    l.Arr (m.post h j) g (a ⊚ b) := by
  have t := k.cmp_right (n := m.post h j) (.of_forall fun _ => rfl)
  rwa [m.cmp_post] at t

theorem Arr.pre {y : D.Ob} (k : l.Arr m g b)
    (h : a :ₒ l.tgt ⟶ y) (j : a.Iso) :
    (l.post h j).Arr m g (b ⊚ a.inv) := by
  have t := k.cmp_left (n := l.post h j) (.of_forall fun _ => rfl)
  rwa [← inv_cmp (l := l) (m := l.post h j) (.of_forall fun _ => rfl), l.cmp_post] at t

theorem exists_up_step (l : F.UPLink) {y : D.Ob} (hy : Fits U Y)
    (hf : ∀ᶠ i in (U : Filter ι), f i :ₒ l.src i ⟶ Y i)
    (hi : (UP.arr U f).Iso) (ha : a :ₒ l.tgt ⟶ y) (hj : a.Iso) :
    ∃ m : F.UPLink, m.src = Y ∧ m.tgt = y ∧ l.Arr m f a := by
  have q := UP.arr_on hf
  let s := l.toLink.step (UP.arr U f) a
  have hs : s.src = UP.ob U Y :=
    (l.toLink.src_step q.src ha.src hi hj).trans q.tgt
  refine ⟨ofLink s hy hs.symm, rfl, (l.toLink.tgt_step q.src ha.src hi hj).trans ha.tgt,
    hf, ?_⟩
  rw [arr_def, toLink_ofLink]
  exact l.toLink.arr_step q.src ha.src hi hj

theorem exists_back (l : F.UPLink) {y : D.Ob} (hy : Fits U Y)
    (hf : ∀ᶠ i in (U : Filter ι), f i :ₒ Y i ⟶ l.src i)
    (hi : (UP.arr U f).Iso) (ha : a :ₒ y ⟶ l.tgt) (hj : a.Iso) :
    ∃ m : F.UPLink, m.src = Y ∧ m.tgt = y ∧ m.Arr l f a := by
  have q := UP.arr_on hf
  let s := l.toLink.step (UP.arr U f).inv a.inv
  have hs : (UP.arr U f).inv.src = l.toLink.src := by wt
  have ht : a.inv.src = l.toLink.tgt := by wt
  have e : s.src = UP.ob U Y :=
    (l.toLink.src_step hs ht hi.inv hj.inv).trans (by wt)
  refine ⟨ofLink s hy e.symm, rfl, (l.toLink.tgt_step hs ht hi.inv hj.inv).trans (by wt),
    hf, ?_⟩
  rw [arr_def, toLink_ofLink, ← hi.inv_inv, Link.arr_inv _ _ ⟨hs, by wt⟩ hi.inv]
  exact (congrArg Sheet.Arr.inv (l.toLink.arr_step hs ht hi.inv hj.inv)).trans hj.inv_inv

end OAI.NumberTheory.BSD.RADCOM.Sheet.Map.UPLink
