module
public import OAI.NumberTheory.BSD.RADCOM.Cat.UP.Join
public import OAI.NumberTheory.BSD.RADCOM.Cat.UP.LinkArr
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.LinkComp

/-!
# Compatibility through two ultraproduct levels
-/

@[expose] public section
noncomputable section
open Filter OAI.NumberTheory.HeckeWeil.AR
open scoped Topology
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.UP.Glue

variable {ι : Type*} {κ : ι → Type*} {Ω : Type*}
variable {U : Ultrafilter ι} {V : ∀ i, Ultrafilter (κ i)} {z : ∀ i, κ i → Ω}
variable {C : Ω → Sheet} [∀ w, (C w).Length]
variable {X Y : ∀ w, (C w).Ob}
variable {A : ∀ w, (C w).Cut}
variable {f g : ∀ w, (C w).Arr}
variable [UPTheory] [∀ i, Small.{1} (κ i)] [Small.{1} ι] [Small.{1} Ω]
variable [∀ w, (C w).Reg]
local notation "W" => fubiniOn U V z
variable {D : ι → Sheet} [∀ i, (D i).Length]
variable {E : Sheet} (G : (UP U D).Map E)
variable (F : ∀ i, (UP (V i) (fun j => C (z i j))).Map (D i))
variable [∀ i, (F i).Total] [∀ i, (F i).PP] [∀ i, (F i).LengthPreserving]
variable {G F}
variable {l l' : ∀ i, (F i).UPLink} {m m' : G.UPLink} {n n' : (join z C G F).UPLink}
local notation "Src" X:arg " ⇝ " l:arg =>
  ∀ᶠ i in (U : Filter _), ∀ᶠ j in (V i : Filter _), X (z i j) = Map.UPLink.src (l i) j
local notation "H" => Map.comp (map U F) (fubini U V z C)
section
omit [Small.{1} ι] [Small.{1} Ω] [∀ w, (C w).Reg] [∀ i, (F i).Total]

omit [∀ i, (D i).Length] [∀ i, (F i).PP] [∀ i, (F i).LengthPreserving] in
theorem fits_src_iff (s : Src X ⇝ l) :
    Fits W X ↔ Fits U (fun i => (l i).toLink.src) := by
  rw [show Fits W X ↔ Fits U (fun i => ob (V i) (fun j => X (z i j))) from
    ⟨Fits.outer, fits_fubini (s.mono fun i hi => (l i).fits.congr (hi.mono fun _ => Eq.symm))⟩]
  exact ⟨fun h => h.congr (s.mono fun _ => ob_congr),
    fun h => h.congr (s.mono fun _ hi => (ob_congr hi).symm)⟩

theorem fits_iff (s : Src X ⇝ l) : Fits W X ↔ Fits U (fun i => (l i).tgt) :=
  (fits_src_iff s).trans (fits_link_iff (fun i => (l i).toLink)).symm

end

omit [Small.{1} ι] [Small.{1} Ω] [∀ w, (C w).Reg] in
theorem fits_iso (s : Src X ⇝ l) (hx : Fits W X) :
    FitsArr U (fun i => (l i).iso) :=
  UP.fits_iso (fun i => (l i).toLink) ((fits_src_iff s).mp hx)

/-- The combined inner links across flat-to-iterated map and ultraproduct of maps. -/
def innerLink (s : Src X ⇝ l) (hx : Fits W X) : (H).Link where
  src := ob W X
  tgt := ob U (fun i => (l i).tgt)
  dom := Map.dom_all ..
  iso := arr U (fun i => (l i).iso)
  iso_on := by
    rw [Map.comp_ob, fubini_ob hx, map_ob F hx.outer]
    exact arr_on (s.mono fun i hi => by rw [ob_congr hi]; exact (l i).iso_on)
  isIso := arr_iso (fits_iso s hx) (.of_forall fun i => (l i).isIso)

theorem seq (h : Glue z C l m n) :
    (innerLink h.src n.fits).Seq m.toLink n.toLink :=
  Map.Link.seq_of (ob_congr h.mid) rfl h.iso

theorem of_seq (s : Src X ⇝ l) (hx : Fits W X)
    (t : (innerLink s hx).Seq m.toLink n.toLink) : Glue z C l m n where
  mid := ob_reflect ((fits_iff s).mp hx) m.fits t.mid
  src := by
    filter_upwards [fubiniOn.eventually.mp (ob_reflect n.fits hx t.src),s] with i e k
    exact (e.and k).mono fun _ h => h.1.trans h.2
  tgt := t.tgt
  iso := t.iso

open Map.UPLink (ofLink toLink_ofLink)

theorem exists_flat (s : Src X ⇝ l)
    (d : ∀ᶠ i in (U : Filter _), (l i).tgt = m.src i) :
    ∃ n, Glue z C l m n ∧ n.src = X := by
  have hx := (fits_iff s).mpr (m.fits.congr (d.mono fun _ => Eq.symm))
  have r : (innerLink s hx).tgt = m.toLink.src := ob_congr d
  have h := Map.Link.seq r
  refine ⟨ofLink _ hx h.src.symm, of_seq s hx ?_, rfl⟩
  rwa [toLink_ofLink]

theorem exists_outer {Z : ∀ i, (D i).Ob} (s : Src n.src ⇝ l)
    (d : ∀ᶠ i in (U : Filter _), (l i).tgt = Z i) :
    ∃ m, Glue z C l m n ∧ m.src = Z := by
  have hz := ((fits_iff s).mp n.fits).congr d
  have h := Map.Link.seq_factor (show n.toLink.src = (innerLink s n.fits).src from rfl)
  refine ⟨ofLink _ hz ((ob_congr d).symm.trans h.mid), of_seq s n.fits ?_, rfl⟩
  rwa [toLink_ofLink]

theorem exists_flat_any (hz : fubiniOn.Inj z)
    (d : ∀ᶠ i in (U : Filter _), (l i).tgt = m.src i) :
    ∃ n, Glue z C l m n := by
  obtain ⟨X,eq⟩ := hz.extend (X := fun w => (C w).Ob) (fun i => (l i).src)
  obtain ⟨n,h,_⟩ := exists_flat (X := X)
    (.of_forall fun i => .of_forall (eq i)) d
  exact ⟨n,h⟩

theorem unique_flat (h : Glue z C l m n) (k : Glue z C l m n') : n.Same n' := by
  apply Map.UPLink.Same.ext
  · rw [fubiniOn.eventually]
    filter_upwards [h.src,k.src] with i a b
    filter_upwards [a,b] with j e r using e.trans r.symm
  · rw [h.iso,k.iso]

theorem unique_outer (h : Glue z C l m n) (k : Glue z C l m' n) : m.Same m' :=
  h.seq.uniq_right k.seq

theorem same (h : Glue z C l m n)
    (p : ∀ᶠ i in (U : Filter _), (l i).Same (l' i))
    (q : m.Same m') (r : n.Same n') :
    Glue z C l' m' n' where
  mid := by
    filter_upwards [h.mid,p,q.src] with i a b c
    rw [← b.tgt,a,c]
  src := by
    filter_upwards [h.src,p,fubiniOn.eventually.mp r.src] with i a b c
    filter_upwards [a,b.src,c] with j x y t
    rw [← t,x,y]
  tgt := r.tgt.symm.trans (h.tgt.trans q.tgt)
  iso := by rw [← r.iso,h.iso,q.iso,arr_congr (p.mono fun _ => Map.UPLink.Same.iso)]

theorem congr (h : Glue z C l m n)
    (p : ∀ᶠ i in (U : Filter _), l i = l' i) :
    Glue z C l' m n :=
  h.same (p.mono fun _ hi => hi ▸ .refl _) (.refl _) (.refl _)

theorem iso_innerLink (s : Src X ⇝ l) (hx : Fits W X) :
    (innerLink s hx).iso = arr U (fun i => (l i).iso) := rfl

variable {a : ∀ i, (D i).Arr} {B : ∀ i, (D i).Cut}

theorem arr_iff (h : Glue z C l m n) (k : Glue z C l' m' n')
    (r : ∀ᶠ i in (U : Filter _), (l i).Arr (l' i) (fun j => f (z i j)) (a i))
    {b : E.Arr} :
    m.Arr m' a b ↔ n.Arr n' f b := by
  have s : ∀ᶠ w in (W : Filter _), f w :ₒ n.src w ⟶ n'.src w := by
    rw [fubiniOn.eventually]
    filter_upwards [h.src,k.src,r] with i e d p
    filter_upwards [e,d,p.host] with j x y z
    rwa [x,y]
  have t : ∀ᶠ i in (U : Filter _), a i :ₒ m.src i ⟶ m'.src i := by
    filter_upwards [h.mid,k.mid,r] with i e d p
    rw [← e,← d]
    exact p.on
  have hf := FitsArr.of_on n.fits n'.fits s
  have ha := FitsArr.of_on m.fits m'.fits t
  have e : (innerLink h.src n.fits).arr (innerLink k.src n'.fits) (arr W f) = arr U a := by
    apply Map.Link.arr_eq _ _ (arr_on s).src ((arr_on t).src.trans h.seq.mid.symm)
    rw [Map.comp_arr,fubini_arr hf,map_arr F hf.outer,iso_innerLink,iso_innerLink,
      ← arr_comp ha (fits_iso h.src n.fits),
      ← arr_comp (fits_iso k.src n'.fits) (hf.outer.arr F)]
    exact arr_congr (r.mono fun _ hi => hi.square)
  have d := h.seq.arr k.seq (arr_on s)
  rw [e] at d
  exact ⟨fun p => ⟨s,d.trans p.eq⟩,fun p => ⟨t,d.symm.trans p.eq⟩⟩

theorem cut_iff [G.PP] (h : Glue z C l m n)
    (r : ∀ᶠ i in (U : Filter _), (l i).Cut (fun j => A (z i j)) (B i))
    {c : E.Cut} :
    m.Cut B c ↔ n.Cut A c := by
  have s : ∀ᶠ w in (W : Filter _), A w ≤ (n.src w).full := by
    rw [fubiniOn.eventually]
    filter_upwards [h.src,r] with i e p
    filter_upwards [e,p.host] with j x t
    rwa [x]
  have t : ∀ᶠ i in (U : Filter _), B i ≤ (m.src i).full := by
    filter_upwards [h.mid,r] with i e p
    rw [← e]
    exact p.le_full
  have a := n.cut_self s
  have e : (innerLink h.src n.fits).cut (cut W A) = cut U B := by
    rw [Map.Link.cut_eq (innerLink h.src n.fits) a.up_le,Map.comp_cut,fubini_cut a.fits,map_cut F a.fits.outer,
      iso_innerLink, ← cut_map (fits_iso h.src n.fits) (a.fits.outer.cut F)]
    exact cut_congr (r.mono fun _ p => (Map.Link.cut_eq _ p.up_le).symm.trans p.transport)
  have d := h.seq.cut (cut W A)
  rw [e] at d
  exact ⟨fun p => n.cut_of s (d.trans p.transport),fun p => m.cut_of t (d.symm.trans p.transport)⟩

theorem cut [G.PP] (h : Glue z C l m n) (A : ∀ w, (C w).Cut) :
    n.cut A = m.cut (fun i => (l i).cut (fun j => A (z i j))) := by
  apply (n.cut_restrict A).unique
  refine (h.cut_iff ?_).mp (m.cut_self ?_)
  · filter_upwards [h.src] with i e
    exact ((l i).cut_restrict (fun j => A (z i j))).congr
      (e.mono fun j hx => by rw [hx])
  · filter_upwards [h.mid] with i e
    rw [← e]
    exact ((l i).cut_restrict _).le_full

theorem zero : Glue z C (fun _ => 0 : ∀ i, (F i).UPLink) (0 : G.UPLink) 0 := by
  obtain ⟨n,h,p⟩ := exists_flat (l := fun i => (0 : (F i).UPLink)) (m := (0 : G.UPLink))
    (X := fun _ => 0) (.of_forall fun _ => .of_forall fun _ => rfl) (.of_forall fun _ => rfl)
  rwa [Map.UPLink.eq_zero p h.tgt] at h

open Map.UPLink

theorem plus (h : Glue z C l m n) (k : Glue z C l' m' n') :
    Glue z C (fun i => (l i).plus (l' i)) (m.plus m') (n.plus n') := by
  have d := (h.mid.and k.mid)
  have s := (h.src.and k.src)
  obtain ⟨p,t,e⟩ := exists_flat (l := fun i => (l i).plus (l' i)) (m := m.plus m')
    (X := (n.plus n').src)
    (s.mono fun i r => (r.1.and r.2).mono fun _ q => congrArg₂ _ q.1 q.2)
    (d.mono fun _ q => congrArg₂ _ q.1 q.2)
  suffices p = n.plus n' from this ▸ t
  apply eq_plus e
  · rw [h.tgt,k.tgt]
    refine (t.arr_iff h ?_).mp (Arr.fst m m')
    filter_upwards [d,s] with i q r
    rw [← q.1,← q.2]
    exact (Arr.fst ..).congr ((r.1.and r.2).mono fun _ b => by rw [b.1,b.2])
  · rw [h.tgt,k.tgt]
    refine (t.arr_iff k ?_).mp (Arr.snd m m')
    filter_upwards [d,s] with i q r
    rw [← q.1,← q.2]
    exact (Arr.snd ..).congr ((r.1.and r.2).mono fun _ b => by rw [b.1,b.2])

end OAI.NumberTheory.BSD.RADCOM.Sheet.UP.Glue
