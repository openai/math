module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.CapsulePrice
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Critical
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pole.Flexible
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Zigzag
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.SlotExact
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Guards.Separate

/-!
# Critical activation and guarded detection
-/

/-!
## Activating two critical leaves

Start with an interval, add two distinct new leaves at criticality,
i.e., their spoke masses equal the axis widths. Subtracting both
new twists (fiber in both directions), we have two width-zero leaves
with seam only to one root: the inertia overlap that forces the whole
complex to vanish. Hence one-cut fibers match in cohomology. The square
on H¹ is bicartesian at sufficient depth by long exact sequences.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

public section

namespace BSD.P3.Raw.Cabin

open _root_.CategoryTheory CategoryTheory Limits SharedCat P2 P4
open Folio

variable {C : Context} {b : Cabin C} {D : Sheet C} (M : FAb)
  {a : Spokes} {w : Offsets} {o : Ceiling}
  {i j k : ℝ}

structure RayRow (b : Cabin C) (k i : ℝ) (d : b.T) (t : ℝ) : Prop where
  width : d.width (b.axis i) = t
  seam : ∀ l, l ≠ b.axis k → d.seam (b.axis i) l = 0

namespace RayRow

lemma sub {d e t u} (x : b.RayRow k i d t) (y : b.RayRow k i e u) :
    b.RayRow k i (d-e) (t-u) :=
  ⟨by simp [x.width,y.width], fun l n => by simp [x.seam l n,y.seam l n]⟩

lemma clear {d e t} (x : b.RayRow k i d t) (y : b.RayRow k i e 0) :
    b.RayRow k i (d-e) t := by
  simpa using x.sub y

lemma sum_zero {s : Finset ℝ} {g : ℝ → b.T}
    (h : ∀ j ∈ s, b.RayRow k i (g j) 0) :
    b.RayRow k i (∑ j ∈ s, g j) 0 := by
  constructor
  · simp
    exact Finset.sum_eq_zero fun j m => (h j m).width
  · intro l n
    simp
    exact Finset.sum_eq_zero fun j m => (h j m).seam l n

lemma here (ne : b.axis i ≠ b.axis a.root) :
    b.RayRow a.root i (b.seam a i) (a.spoke i).mass := by
  rw [seam_val]
  refine ⟨by rw [Twist.width_pair ne,ite_eq_left rfl]; rfl,fun l n => ?_⟩
  simp [SeamTuple.pair_apply,ne,n]

lemma away (ne : b.axis i ≠ b.axis a.root) (nj : b.axis i ≠ b.axis j) :
    b.RayRow k i (b.seam a j) 0 := by
  rw [seam_val]
  constructor <;> simp [SeamTuple.pair_apply,ne,nj]

lemma passive (h : b.PairOK D a w) (mi : i ∈ b.range) (n : i ∉ a.face) :
    b.RayRow k i (b.pair D a w o).d (D.width i) ∧
      ∀ q ∈ (b.pair D a w o).ps, b.RayRow k i q.val 0 := by
  have ne j (m : j ∈ a.face) : b.axis i ≠ b.axis j :=
    fun e => n (b.axis_inj mi (h.face m) e ▸ m)
  have nr := ne _ a.root_mem
  constructor
  · apply clear (d := b.top D a o) _ (sum_zero (fun j m =>
      away (a := ground a w) nr (ne j (mem_blades.mp m).1)))
    exact ⟨by simp [top,rect,rise_apply,nr,b.k_axis mi,Pole.mass_eq_width]; rfl,
      by simp⟩
  intro q m
  obtain ⟨l,ml,rfl⟩ := (b.mem_spokes _).mp m
  exact away nr (ne l ml.1)

lemma corners {ps} (rows : ∀ q ∈ ps, b.RayRow k i q.val 0)
    {d} (x : b.RayRow k i d 0) :
    Corners ps d (fun u => b.RayRow k i u 0) := by
  induction ps generalizing d with
  | nil => simpa
  | cons q _ ih =>
    simp only [List.mem_cons,forall_eq_or_imp] at rows
    exact (Corners.cons _).mpr ⟨ih rows.2 x,ih rows.2 (x.clear rows.1)⟩

lemma twins {d} (ij : b.axis i ≠ b.axis j) (ik : b.axis i ≠ b.axis k)
    (jk : b.axis j ≠ b.axis k)
    (x : b.RayRow k i d 0) (y : b.RayRow k j d 0) :
    ((RΓ (b.X M)).obj d).Acyclic := by
  apply (b.frame M).toInertia.critical_zero (b.frame M).cr
    (U := {b.axis i,b.axis j}) (V := {b.axis k})
  · simp [ik.symm,jk.symm]
  · rw [Set.ncard_pair ij,Set.ncard_singleton]; decide
  · simp [x.width,y.width]
  · rintro _ (rfl|m) l n
    · simp [x.seam l n]
    · obtain rfl := Set.mem_singleton_iff.mp m
      simp [y.seam l n]

end RayRow

lemma twins_acyclic (h : b.PairOK D a w) {s : Spokes} (hs : b.Covers D s)
    (hi : s.Leaf i) (hj : s.Leaf j) (ne : i ≠ j) (ni : i ∉ a.face) (nj : j ∉ a.face)
    (mi : (s.spoke i).mass = D.width i) (mj : (s.spoke j).mass = D.width j) :
    (cardComplex (b.X M) (((b.pair D a w o).minus (b.seam s j)).minus (b.seam s i))).Acyclic := by
  have ri := hs.face hi.1
  have rj := hs.face hj.1
  have rk := hs.face s.root_mem
  have ij : b.axis i ≠ b.axis j := mt (b.axis_inj ri rj) ne
  have ik : b.axis i ≠ b.axis s.root := mt (b.axis_inj ri rk) hi.2
  have jk : b.axis j ≠ b.axis s.root := mt (b.axis_inj rj rk) hj.2
  obtain ⟨x,xs⟩ := RayRow.passive (k := s.root) (o := o) h ri ni
  obtain ⟨y,ys⟩ := RayRow.passive (k := s.root) (o := o) h rj nj
  have x := (x.clear (.away ik ij)).sub (.here ik)
  have y := (y.sub (.here jk)).clear (.away jk ij.symm)
  rw [mi, sub_self] at x
  rw [mj, sub_self] at y
  apply ((h.regular M o).slot_rel.app _).acyclic.mp
  refine KSlot.acyclicCorners ?_
  exact fun qs e => RayRow.twins M ij ik jk
    (RayRow.corners xs x qs e) (RayRow.corners ys y qs e)

variable {f : ℝ}

lemma critical_impl {i j : ℝ}
    {l r s : Spokes} {wl wr ws : Offsets}
    (h : b.PairOK D a w) (hl : b.PairOK D l wl) (hr : b.PairOK D r wr)
    (hs : b.PairOK D s ws)
    (e : Attach i a w l wl) (g : Attach j a w r wr)
    (k : Attach j l wl s ws) (p : Attach i r wr s ws)
    (mi : (s.spoke i).mass = D.width i) (mj : (s.spoke j).mass = D.width j)
    (hf : Safe D f s ws) (lo : Wide.deg o ≤ -f) :
    let tl := hres (b.X M) (e.pair_le h hl o)
    let tr := hres (b.X M) (g.pair_le h hr o)
    let bl := hres (b.X M) (k.pair_le hl hs o)
    let br := hres (b.X M) (p.pair_le hr hs o)
    IsPullback tl tr bl br ∧ IsPushout tl tr bl br := by
  have u := e.cut hl o
  rw [seam_congr _ k.root (k.spoke i e.leaf).symm] at u
  have v := p.cut hs o
  have z := (g.cut hr o).minus (b.seam s i)
  rw [seam_congr _ p.root (p.spoke j g.leaf).symm] at z
  have q : QuasiIso (cardMap (b.X M) z.right) := by
    apply (z.card_les _ (hr.regular M o)).quasiIso_g_iff.mpr
    exact twins_acyclic M h hs.toCovers p.leaf k.leaf
      (ne_of_mem_of_not_mem e.leaf.1 k.fresh) e.fresh g.fresh mi mj
  have d := u.card_ladder _ v (hl.regular M o) (hs.regular M o)
    z.right (g.pair_le h hr o) (k.pair_le hl hs o)
  exact LES.Ladder.pull_push d 1 (fun n => inferInstanceAs
    (IsIso (HomologicalComplex.homologyMap (cardMap (b.X M) z.right) n)))
    (hs.low_zero M hf lo) (h.higher M o (by decide))

end BSD.P3.Raw.Cabin

end

/-!
## Guarded detection

Suppose one spoke is subdivided in two; compare the two
horizontal shortening sequences. Their fibers have the
same cuts, and the vertical comparison between fibers is
multiplication. Its cone is thus an additional cut on those
fibers: a guard kills the cone in cohomology even if the additional
cut is not regular. Vanishing in H¹ on both pieces gives a class
from this cone (using low depth on the common overlap);
hence the parent class vanishes on spending the guard.
-/

@[expose] public noncomputable section

open _root_.CategoryTheory CategoryTheory Limits Subobject _root_.HomologicalComplex HomologicalComplex

namespace BSD.P2.Folio

open SharedCat
attribute [local instance] Abelian.hasFiniteBiproducts

variable {I C T : Type*} [LinearOrder I] [Finite I] [Category* C] [Abelian C]
  [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]

lemma rise_hres (X : Sh I T C) {ps : List (Cut T)} {d e : T}
    (h : (mk ps d) ≤ mk ps e) (f : d ⟶ e) :
    hres X h = homologyMap ((RΓ (QSlot X ps)).map f) 1 :=
  congrArg (firstCo I C).map ((sends X h).fwd_eq ((QSlot X ps).map f)
    ((QSlot.π X ps).naturality f).symm)

lemma kernel_guard (X : Sh I T C) {x y z : Folio T} {p g : Cut T}
    (xy : x ≤ y) (xz : x ≤ z) (ps : x.ps = y.ps) (qs : x.ps = z.ps)
    (d : x.d + p.val = y.d) (fee : x.d + g.val = z.d)
    (kill : IsGuard (RΓ (QSlot X x.ps)) [p] g) :
    kernelSubobject (hres X xy) ≤ kernelSubobject (hres X xz) := by
  obtain ⟨qs₀,dx⟩ := x
  obtain ⟨_,dy⟩ := y
  obtain ⟨_,dz⟩ := z
  dsimp only at ps qs d fee kill
  obtain rfl := ps
  obtain rfl := qs
  obtain rfl : dx = dy - p.val := eq_sub_of_add_eq d
  obtain rfl : dz = (dy + g.val) - p.val := fee.symm.trans (by abel)
  let f := homOfLE (le_add_of_nonneg_right (a := dy) g.property)
  let R := RΓ (QSlot X qs₀)
  have h := LES.Ladder.comm₃ (Slot.map_ladder p R f) 0
  have n : homologyMap (((slot [p]).obj R).map f) 0 = 0 :=
    kill.map_eq_zero le_rfl f 0
  have e := (Slot.les p R dy).exact₁ 0
  rw [rise_hres X xy (Slot.up p dy),rise_hres X xz (Slot.below p f)]
  refine le_trans (e.sc.exact_iff_image_eq_kernel.mp e.exact).ge
    (image_le_kernel_iff.mpr ?_)
  rw [n, zero_comp] at h
  exact h.symm

end BSD.P2.Folio

namespace BSD.P3.Raw.Cabin
open SharedCat P2 P4
open Folio

variable {C : Context} {b : Cabin C} {D : Sheet C} {i : ℝ}
  {a l r j : Spokes}

abbrev excess (a l : Spokes) (i : ℝ) : Spokes :=
  residual a (after 0 i l)

abbrev pocket (b : Cabin C) (D) (a l : Spokes) (i : ℝ) (o) :=
  b.pair D a (after 0 i l) o

namespace Snip
variable (e : Snip i a l) (h : b.Covers D a) (hl : b.Covers D l)
include e h hl

lemma backOK : b.PairOK D a (after 0 i l) :=
  e.afterOK h.pair_zero hl

lemma pocket_edge (o) :
    (b.pocket D a l i o).BandEdge (b.upper D a o) (b.upper D l o) := by
  simpa only [pair_zero] using e.tail h.pair_zero hl.pair_zero o

lemma excess_seam :
    ((excess a l i).spoke i).seam = (a.spoke i).seam - (l.spoke i).seam := by
  rw [(e.backOK h hl).residual_seam e.leaf,after_self]

lemma excess_val :
    (b.seam (excess a l i) i).val = (b.seam a i).val - (b.seam l i).val := by
  rw [(e.backOK h hl).residual_val e.leaf,e.lower_after_self]

omit h hl in
lemma pocket_d (b : Cabin C) (D o) :
    (b.pocket D a l i o).d = b.top D a o - (b.seam l i).val := by
  simp [pocket,pair,e.sumLow_after]

end Snip

section Guard
variable (M : FAb) (h : b.Covers D a) (hl : b.Covers D l) (hr : b.Covers D r)
  (al : Snip i a l) (ar : Snip i a r) {g : Cut Pole}
  (guard : Guards (.ofSeam ((a.spoke i).profile - (l.spoke i).profile))
    (.ofSeam ((a.spoke i).profile - (r.spoke i).profile)) g.val)
include h hl hr al ar guard

lemma split_rule :
    FrameRule (b.seam (excess a l i) i) (b.seam (excess a r i) i) (b.stamp a g) := by
  let x := (excess a l i).spoke i
  let y := (excess a r i).spoke i
  have gv : Guards (.ofSeam x.seam.toProfile) (.ofSeam y.seam.toProfile) g.val := by
    rw [al.excess_seam h hl,ar.excess_seam h hr]
    exact guard
  have ne : b.axis i ≠ b.axis a.root :=
    mt (b.axis_inj (h.face al.leaf.1) (h.face a.root_mem)) al.leaf.2
  exact .costEdges (s := ⟨_,x.seam_nonneg⟩) (t := ⟨_,y.seam_nonneg⟩) ne
    x.compact y.compact
    ((Seam.apart_def ..).mpr fun z => or_iff_not_imp_left.mpr fun e => by_contra fun v =>
      gv.no_overlap z (lt_of_le_of_ne (x.seam_nonneg z) (Ne.symm e))
        (lt_of_le_of_ne (y.seam_nonneg z) (Ne.symm v)))
    ((Seam.costEdges_pole ..).mpr gv)

lemma split_kill (o) :
    IsGuard (RΓ (QSlot (b.X M) (b.pocket D a l i o).ps))
      [b.seam (excess a r i) i] (b.stamp a g) := by
  have rule := split_rule h hl hr al ar guard
  have sh := b.isSheaf M
  apply IsGuard.of_slot_rel _ (((al.backOK h hl).regular M o).slot_rel_append _)
  apply sh.guard_slot ((b.frame M).regular_pair sh rule) ((b.frame M).guard rule)
  apply (List.Perm.swap ..).subperm.trans
  exact ((List.singleton_sublist.mpr (b.seam_mem (excess a l i) al.leaf)).cons_cons _).subperm

end Guard

section Compare

variable (h : b.Covers D a) (hl : b.Covers D l) (hr : b.Covers D r) (hj : b.Covers D j)
  (al : Snip i a l) (ar : Snip i a r) (lj : Snip i l j) (rj : Snip i r j)
  (bal : ∀ g t, a.wind i g t + j.wind i g t = l.wind i g t + r.wind i g t)

include al ar lj rj bal

omit ar lj in
lemma excess_eq :
    (excess a l i).spoke i = (excess r j i).spoke i := by
  funext g
  refine Stars.Window.ext (funext fun t => ?_)
  change remainder (a.wind i g) (after 0 i l i g) t =
    remainder (r.wind i g) (after 0 i j i g) t
  rw [after_self,after_self,remainder_apply (al.le g),remainder_apply (rj.le g)]
  exact sub_eq_sub_iff_add_eq_add.mpr ((bal g t).trans (add_comm ..))

omit lj in
lemma pocket_ps (b : Cabin C) (D o) :
    (b.pocket D a l i o).ps = (b.pocket D r j i o).ps := by
  change (blades a).toList.map _ = (blades r).toList.map _
  rw [← (ar.narrow 0).blades_eq]
  apply List.map_congr_left
  intro k mk
  obtain rfl | ne := eq_or_ne k i
  · exact b.seam_congr ar.root (excess_eq al rj bal)
  exact b.seam_res_congr ar.root
    (ar.away k (mem_blades.mp (Finset.mem_toList.mp mk)) ne).symm
    ((after_away _ ne _).trans (after_away _ ne _).symm)

include hl hj

lemma pocket_shift (o) :
    (b.pocket D a l i o).d + (b.seam (excess a r i) i).val = (b.pocket D r j i o).d := by
  have e : b.seam (excess a r i) i = b.seam (excess l j i) i :=
    b.seam_congr al.root (excess_eq ar lj (fun g t => (bal g t).trans (add_comm ..)))
  have t : b.top D a o = b.top D r o := by simp [top,rise_apply,ar.root]
  rw [e,lj.excess_val hl hj, al.pocket_d,rj.pocket_d,t]
  abel

end Compare

variable (M : FAb) {o : Ceiling}

lemma detect_impl {i : ℝ} {l r j : Spokes}
    (h : b.Covers D a) (hl : b.Covers D l) (hr : b.Covers D r) (hj : b.Covers D j)
    (al : Snip i a l) (ar : Snip i a r) (lj : Snip i l j) (rj : Snip i r j)
    (bal : ∀ g t, a.wind i g t + j.wind i g t = l.wind i g t + r.wind i g t)
    (lo : (D.wide j M).Low o) {o'} (oo : o ≤ o')
    (guard : Guards (.ofSeam ((a.spoke i).profile - (l.spoke i).profile))
      (.ofSeam ((a.spoke i).profile - (r.spoke i).profile)) (Pole.uniform (o'-o))) :
    kernelSubobject (hres (b.X M) (al.upper_le h hl o)) ⊓
      kernelSubobject (hres (b.X M) (ar.upper_le h hr o)) ≤
        kernelSubobject (hres (b.X M) (b.upper_mono D a oo)) := by

  have u := al.pocket_edge h hl o
  have v := rj.pocket_edge hr hj o
  have q := (u.card_les (b.X M) (hl.fits.regular _)).exact₂ 1
  have eq : imageSubobject (hres (b.X M) u.left) = kernelSubobject (hres (b.X M) u.right) :=
    q.sc.exact_iff_image_eq_kernel.mp q.exact
  have z := hj.upper_dark M lo
  have m : Mono (hres (b.X M) v.left) :=
    (v.card_les _ (hj.fits.regular _)).mono_f 1 z
  have ps := pocket_ps al ar rj bal b D o
  have d := pocket_shift hl hj al ar lj rj bal o
  have xy : b.pocket D a l i o ≤ b.pocket D r j i o :=
    le_of_subset (d ▸ le_add_of_nonneg_right (b.seam _ _).property) (by simp [ps])
  have xz : b.pocket D a l i o ≤ b.pocket D a l i o' := b.pair_mono _ _ _ oo
  rw [← eq,← push_pull,push_le_iff_le_pull,← kernel_comp,hres_comp,
    ← hres_comp _ xy v.left,kernel_comp,kernel_eq_bot_iff.mpr m,pull_bot]
  rw [← kernel_comp,hres_comp,← hres_comp _ xz (al.pocket_edge h hl o').left,kernel_comp]
  let g : Cut Pole := ⟨Pole.uniform (o'-o),by simpa using Pole.uniform_le.mpr (sub_nonneg.mpr oo)⟩
  have fee : (b.pocket D a l i o).d + (b.stamp a g).val = (b.pocket D a l i o').d := by
    change _ + b.rise a (o'-o) = _
    rw [pocket,pocket,← pair_d_add,add_sub_cancel]
  refine (kernel_guard _ xy xz ps rfl d fee (split_kill M h hl hr al ar guard o)).trans ?_
  rw [← pull_bot]
  exact pull_mono _ bot_le

end BSD.P3.Raw.Cabin

end
end OAI.NumberTheory.BirchSwinnertonDyer
